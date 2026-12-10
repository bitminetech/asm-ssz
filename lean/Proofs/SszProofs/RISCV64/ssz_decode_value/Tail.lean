import SszProofs.RISCV64.ssz_decode_value.Done

/-! Label 280 (0x1cbe..0x1cca): a refusal restores the cursor from the words saved at entry.

`Frm` survives every store to a cursor word (`Frm.curStore`): the frame is stack, the
cursor is writable, and the two are apart. After the two stores every cursor byte is the
entry byte (`restored`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg)

local notation "ofN" => BitVec.ofNat 64

theorem near_eq {p q : Addr} (h : (p - q).toNat < 8) : p = q + ofN (p - q).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem far {X : Addr → Prop} {q p : Addr} (h : ∀ i < 8, X (q + ofN i)) (hp : ¬X p) : 8 ≤ (p - q).toNat := by
  by_contra hc
  apply hp; rw [near_eq (by omega : (p - q).toNat < 8)]; exact h _ (by omega)

/-- A store whose 8 bytes all have property `X` keeps every byte without it. -/
theorem read8_away {X : Addr → Prop} (mem : Memory) {q v p : Addr} (h : ∀ i < 8, X (q + ofN i)) (hp : ¬X p) :
    (mem.write64 q v).read8 p = mem.read8 p :=
  Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (far h hp)

theorem read64_away {X : Addr → Prop} (mem : Memory) {q v a : Addr} (h : ∀ i < 8, X (q + ofN i))
    (ha : ∀ i < 8, ¬X (a + ofN i)) : (mem.write64 q v).read64 a = mem.read64 a :=
  Ssz.RISCV64.Bytes.read64_eq _ _ _ fun i hi => read8_away mem h (ha i hi)

/-- A store of a word read from `m0` at the same address puts back the bytes of `m0`. -/
theorem read8_restore (mem m0 : Memory) (q p : Addr) (hp : (p - q).toNat < 8) :
    (mem.write64 q (m0.read64 q)).read8 p = m0.read8 p := by
  rw [Ssz.RISCV64.Bytes.read8_write64, if_pos hp, Ssz.RISCV64.Bytes.read64_byte _ _ _ hp, ← near_eq hp]

section
variable {C : Call} (g : Good C)
include g

theorem Good.slotTopStack {k i : Nat} (hk : k < 11) (hi : i < 8) : Machine.stack C.B C.e (slot (sp0 C) k + ofN i) := by
  unfold Machine.stack slot
  have hf := g.frameB; unfold frameBytes at hf
  have e : C.e.cpu.reg 2 - (sp0 C - ofN (96 - 8 * k) + ofN i) = ofN (96 - 8 * k - i) := by
    apply BitVec.eq_of_toNat_eq
    have := (C.e.cpu.reg 2).isLt
    unfold sp0
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, toNat_ofN_small (by omega)]
  omega

theorem Good.notW_stack {p : Addr} (h : Machine.stack C.B C.e p) : ¬writable C.m C.a p :=
  (g.adm.stackApart p h).2.2

/-- `Frm` survives a store to a cursor word. -/
theorem Frm.curStore {mem : Memory} (F : Frm C mem) {k : Nat} (hk : k + 8 ≤ 16) (v : Addr) :
    Frm C (mem.write64 (cur C + ofN k) v) := by
  have hX : ∀ i < 8, writable C.m C.a (cur C + ofN k + ofN i) := fun i hi => g.curW hk hi
  have slotKeep : ∀ {j : Nat}, j + 8 ≤ 192 → (mem.write64 (cur C + ofN k) v).read64 (sp1 C + ofN j) =
      mem.read64 (sp1 C + ofN j) := fun hj =>
    read64_away mem hX fun i hi => g.notW_stack (g.slotStack hj hi)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hw : writable C.m C.a p
    · exact Or.inr hw
    · rw [read8_away mem hX hw] at hp; exact F.chg p hp
  · intro j hj
    rw [read64_away mem hX fun i hi => g.notW_stack (g.slotTopStack hj hi)]
    exact F.saved j hj
  · rw [slotKeep (by decide)]; exact F.pos0
  · rw [slotKeep (by decide)]; exact F.next0
  · rw [slotKeep (by decide)]; exact F.p0
  · rw [slotKeep (by decide)]; exact F.form0

/-- After the first store of label 280. -/
def Rst8 (C : Call) (mem : Memory) : Prop :=
  Frm C mem ∧ ∀ p, Within C.a.cursor 8 p → mem.read8 p = C.m p

/-- After label 280: the frame, and every cursor byte as at entry. -/
def Rst (C : Call) (mem : Memory) : Prop :=
  Frm C mem ∧ ∀ p, Within C.a.cursor 16 p → mem.read8 p = C.m p

theorem rst8 {mem : Memory} (F : Frm C mem) :
    Rst8 C (mem.write64 (cur C + 0x0) (C.e.cpu.mem.read64 (cur C))) := by
  have e0 : cur C + 0x0 = cur C := BitVec.add_zero _
  rw [e0]
  refine ⟨by have := F.curStore g (k := 0) (by decide) (C.e.cpu.mem.read64 (cur C)); rwa [BitVec.add_zero] at this, ?_⟩
  intro p hp
  have hf := g.curFit
  unfold Within at hp
  have hd : (p - cur C).toNat < 8 := by
    unfold cur
    rw [BitVec.toNat_sub, toNat_ofN_small (by omega)]
    omega
  rw [read8_restore _ _ _ _ hd, g.adm.memory]

theorem rst16 {mem : Memory} (F : Rst8 C mem) :
    Rst C (mem.write64 (cur C + 0x8) (C.e.cpu.mem.read64 (cur C + 0x8))) := by
  refine ⟨F.1.curStore g (k := 8) (by decide) _, ?_⟩
  intro p hp
  have hf := g.curFit
  have hp' := hp
  unfold Within at hp'
  have e8 : (cur C + 0x8 : Addr) = ofN (C.a.cursor + 8) := by unfold cur; rw [BitVec.ofNat_add]; rfl
  by_cases hhi : C.a.cursor + 8 ≤ p.toNat
  · have hd : (p - (cur C + 0x8)).toNat < 8 := by
      rw [e8, BitVec.toNat_sub, toNat_ofN_small (by omega)]
      omega
    rw [read8_restore _ _ _ _ hd, g.adm.memory]
  · have hd : 8 ≤ (p - (cur C + 0x8)).toNat := by
      rw [e8, BitVec.toNat_sub, toNat_ofN_small (by omega)]
      have := p.isLt
      omega
    rw [Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ hd]
    exact F.2 p ⟨hp'.1, by omega⟩

end

/-- The view after label 280. -/
def viewEnd (C : Call) (c : Nat) : Regs := MerkleRec.regsOf (keep C ++ [(10, ofN c)])

theorem upd_keep {R : Regs} {d : Reg} {w : Addr} (h : R d = none) :
    ∀ x v, R x = some v → Function.update R d (some w) x = some v := by
  intro x v hx
  by_cases e : x = d
  · subst e; rw [h] at hx; exact absurd hx (by simp)
  · rw [Function.update_of_ne e]; exact hx

section
variable {C : Call} (g : Good C)
include g

/-- **Label 280**: 0x1cbe → 0x1cca, 4 instructions. -/
theorem tail280 (c : Nat) : RunC C 0x1cbe (viewErr C c) (Frm C) 0x1cca (viewEnd C c) (Rst C) 4 := by
  have hs := span_ge
  have k2 : viewErr C c 2 = some (sp1 C) := rfl
  have k19 : viewErr C c 19 = some (cur C) := rfl
  have k5 : viewErr C c 5 = none := rfl
  have hp0 : ∀ mem, Frm C mem → mem.read64 (sp1 C + 0x20) = C.e.cpu.mem.read64 (cur C) := fun mem F => F.pos0
  have S1 := Ssz.RISCV64.ssz_encode_value.E.ld (base := C.e.base) (m0 := C.e.cpu.mem) (M := Frm C) at_77e
    (by omega) (by decide) (by decide) k2 (g.slotAl (k := 32) (by decide) (by decide))
    (g.slotR (k := 32) (by decide)) hp0
  have v5 : Function.update (viewErr C c) 5 (some (C.e.cpu.mem.read64 (cur C))) 5 =
      some (C.e.cpu.mem.read64 (cur C)) := Function.update_self _ _ _
  have v19 : Function.update (viewErr C c) 5 (some (C.e.cpu.mem.read64 (cur C))) 19 = some (cur C) := by
    rw [Function.update_of_ne (by decide)]; exact k19
  have S2 := Ssz.RISCV64.ssz_encode_value.E.sd (base := C.e.base) (m0 := C.e.cpu.mem) (M' := Rst8 C) at_780
    (by omega) (by decide) v19 v5 (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide) |> fun _ => g.curWr (k := 0) (by decide))
    (fun mem F => rst8 g F)
  have v2 : Function.update (viewErr C c) 5 (some (C.e.cpu.mem.read64 (cur C))) 2 = some (sp1 C) := by
    rw [Function.update_of_ne (by decide)]; exact k2
  have hp1 : ∀ mem, Rst8 C mem → mem.read64 (sp1 C + 0x28) = C.e.cpu.mem.read64 (cur C + 0x8) := fun mem F => F.1.next0
  have S3 := Ssz.RISCV64.ssz_encode_value.E.ld (base := C.e.base) (m0 := C.e.cpu.mem) (M := Rst8 C) at_784
    (by omega) (by decide) (by decide) v2 (g.slotAl (k := 40) (by decide) (by decide))
    (g.slotR (k := 40) (by decide)) hp1
  have w5 : Function.update (Function.update (viewErr C c) 5 (some (C.e.cpu.mem.read64 (cur C)))) 5
      (some (C.e.cpu.mem.read64 (cur C + 0x8))) 5 = some (C.e.cpu.mem.read64 (cur C + 0x8)) := Function.update_self _ _ _
  have w19 : Function.update (Function.update (viewErr C c) 5 (some (C.e.cpu.mem.read64 (cur C)))) 5
      (some (C.e.cpu.mem.read64 (cur C + 0x8))) 19 = some (cur C) := by
    rw [Function.update_of_ne (by decide)]; exact v19
  have S4 := Ssz.RISCV64.ssz_encode_value.E.sd (base := C.e.base) (m0 := C.e.cpu.mem) (M' := Rst C) at_786
    (by omega) (by decide) w19 w5 (g.curAl (k := 8) (by decide) (by decide)) (g.curWr (k := 8) (by decide))
    (fun mem F => rst16 g F)
  have R := ((S1.trans S2).trans S3).trans S4
  refine RunC.ofRun (R.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)) ?_ (le_refl _)
  · intro x v hx
    have hx5 : x ≠ 5 := by
      rintro rfl
      have : viewEnd C c 5 = none := rfl
      rw [this] at hx; exact absurd hx (by simp)
    rw [Function.update_of_ne hx5, Function.update_of_ne hx5]; exact hx
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Footprint.ok_fetch _ _
    · exact g.qSlot (k := 32) (by decide) .double (by decide) false
    · exact Footprint.ok_fetch _ _
    · exact g.qCur (k := 0) (by decide) true
    · exact Footprint.ok_fetch _ _
    · exact g.qSlot (k := 40) (by decide) .double (by decide) false
    · exact Footprint.ok_fetch _ _
    · exact g.qCur (k := 8) (by decide) true

end

end Ssz.RISCV64.ssz_decode_value
