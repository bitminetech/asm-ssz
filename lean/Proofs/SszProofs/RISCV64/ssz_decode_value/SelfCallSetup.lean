import SszProofs.RISCV64.ssz_decode_value.SelfCallDefs

/-! The call memory of a self call (`ChildSetup`) from the state at the `jal`, and the frame
bytes (`MerkleRec.Frame`, the 192 bytes below the entry `sp`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Contract.L0 (sharedReads)
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Proofs.Reference.CallSite.DecodeChild (ChildSetup childArgs TopCall)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

theorem argRegs4' {t : CPU} {x0 x1 x2 x3 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) :
    ∀ i (h : i < [x0, x1, x2, x3].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem fit4 {x0 x1 x2 x3 : Nat} (h0 : x0 < 2 ^ 64) (h1 : x1 < 2 ^ 64) (h2 : x2 < 2 ^ 64) (h3 : x3 < 2 ^ 64) :
    ∀ x ∈ [x0, x1, x2, x3], x < 2 ^ 64 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

section
variable {C : Call} (g : Good C)
include g

theorem Good.memEq (p : Addr) : C.e.cpu.mem.read8 p = C.m p := g.adm.memory p

/-- An encoding byte is read only. -/
theorem Good.encRO {p : Addr} (h : Within (pos C.m C.a) (endAddr C.m C.a - pos C.m C.a) p) : RO C p := by
  refine ⟨Or.inr (Or.inr (Or.inr h)), notW_of (C := C) (p := p) ?_ fun hw hv => ?_⟩
  · intro hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hce, _⟩ := g.ent
    rcases hce with hz | hce
    · unfold Within at h; omega
    · unfold Within at h hc; unfold Apart at hce; omega
  · have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
    obtain ⟨_, hap, _⟩ := (writeRegion_iff C.m C.a).mp hwr hw
    obtain ⟨_, _, h3, _⟩ := hap p hv
    exact h3 h

/-- An address in the 192 bytes below the entry `sp`. -/
theorem Good.top {p : Addr} (h1 : (sp0 C).toNat - 192 ≤ p.toNat) (h2 : p.toNat < (sp0 C).toNat) :
    0 < (sp0 C - p).toNat ∧ (sp0 C - p).toNat ≤ 192 := by
  rw [BitVec.toNat_sub]
  have := p.isLt
  have : (2 ^ 64 - p.toNat + (sp0 C).toNat) % 2 ^ 64 = (sp0 C).toNat - p.toNat := by
    rw [show 2 ^ 64 - p.toNat + (sp0 C).toNat = (sp0 C).toNat - p.toNat + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [this]; omega

theorem Good.topFrame {p : Addr} (h1 : (sp0 C).toNat - 192 ≤ p.toNat) (h2 : p.toNat < (sp0 C).toNat) :
    MerkleRec.Frame C.e 192 p := g.top h1 h2

theorem Good.topStack {p : Addr} (h1 : (sp0 C).toNat - 192 ≤ p.toNat) (h2 : p.toNat < (sp0 C).toNat) :
    Machine.stack C.B C.e p := by
  obtain ⟨a, b⟩ := g.top h1 h2
  have := g.frameB; unfold frameBytes at this
  exact ⟨a, by unfold sp0 at b; omega⟩

theorem Good.frameIn {j : Nat} (hj : j < 192) : MerkleRec.Frame C.e 192 (sp1 C + ofN j) := by
  have h1 := g.sp1_toNat; have h2 := g.spBig
  apply g.topFrame <;> rw [toNat_add_small _ (by omega)] <;> omega

theorem Good.frameTop {k i : Nat} (hk : k < 11) (hi : i < 8) :
    MerkleRec.Frame C.e 192 (FrameMacros.slot (sp0 C) k + ofN i) := by
  have h2 := g.spBig
  have e : (FrameMacros.slot (sp0 C) k + ofN i).toNat = (sp0 C).toNat - (96 - 8 * k) + i := by
    unfold FrameMacros.slot
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  apply g.topFrame <;> rw [e] <;> omega

/-- A cursor byte is no stack byte. -/
theorem Good.curNot {x : Nat} (h1 : C.a.cursor ≤ x) (h2 : x < C.a.cursor + 16) :
    ¬Machine.stack C.B C.e (ofN x) := by
  have hf := g.curFit
  apply g.notW_stack.mt
  intro hw; apply hw
  left; unfold Within; rw [toNat_ofN_small (by omega)]; omega

/-- The child slot at `sp1` is apart from the cursor. -/
theorem Good.curSl : Apart C.a.cursor 16 (sp1 C).toNat 32 := by
  have h1 := g.sp1_toNat; have h2 := g.spBig; have hf := g.curFit
  unfold Apart
  by_contra hc
  have hx : ∃ x, C.a.cursor ≤ x ∧ x < C.a.cursor + 16 ∧ (sp1 C).toNat ≤ x ∧ x < (sp1 C).toNat + 32 :=
    ⟨max C.a.cursor (sp1 C).toNat, by omega, by omega, by omega, by omega⟩
  obtain ⟨x, a1, a2, a3, a4⟩ := hx
  apply g.curNot a1 a2
  apply g.topStack <;> rw [toNat_ofN_small (by omega)] <;> omega

theorem Good.bcF : C.B - 192 + 192 ≤ C.B := by
  have := g.frameB; unfold frameBytes at this; omega

theorem Good.bcBound : C.B - 192 ≤ bound := by
  have := g.hb; omega

theorem Good.slotFrame {sl : Nat} (hsl : (sp1 C).toNat = sl) {p : Addr} (h : Within sl 32 p) :
    MerkleRec.Frame C.e 192 p := by
  have h1 := g.sp1_toNat; have h2 := g.spBig
  unfold Within at h
  exact g.topFrame (by omega) (by omega)

/-- The call memory of a child call with slot `(t, sc)` at `sp1` from walk state `st'`. -/
theorem Good.childSetup {mem : Memory} {t : SlotRef} {sc : Nat} {st' : DState} {P : Memory → Prop}
    (H : CallM C t sc st' P mem) (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64)
    (hcur : st'.pos < 2 ^ 64 ∧ st'.next < 2 ^ 64) :
    ChildSetup C.m (fun p => mem.read8 p) C.a (sp1 C).toNat t sc st' := by
  obtain ⟨F, cu, w0, w8, w16, w24, -⟩ := H
  obtain ⟨tp, tb, tf, tsc⟩ := ht
  have h1 := g.sp1_toNat; have h2 := g.spBig; have h3 := g.spAl
  have u (k : Nat) : u64At (fun p => mem.read8 p) ((sp1 C).toNat + k) = (mem.read64 (sp1 C + ofN k)).toNat := by
    rw [ContractBridge.u64At_read64 _ mem (fun _ => rfl), BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have u0 : u64At (fun p => mem.read8 p) (sp1 C).toNat = (mem.read64 (sp1 C + ofN 0)).toNat := by
    rw [ContractBridge.u64At_read64 _ mem (fun _ => rfl), BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show sp1 C + ofN 0 = sp1 C from BitVec.add_zero _]
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_, g.curSl, fun hw p hv hs => ?_, ?_, ?_⟩
  · show mem.read8 p = C.m p
    rw [g.roKeep F (g.sharedRO hp), g.memEq]
  · show mem.read8 p = C.m p
    rw [g.roKeep F (g.encRO hp), g.memEq]
  · show SlotRef.mk _ _ _ = t
    unfold slotP slotB slotForm
    rw [u0, u 8, u 16, w0, w8, w16, toNat_ofN_small tp, toNat_ofN_small tb, toNat_ofN_small tf]
  · unfold slotScope
    rw [u 24, w24, toNat_ofN_small tsc]
  · omega
  · unfold Fits; omega
  · have hst := g.topStack (p := p) (by unfold Within at hs; omega) (by unfold Within at hs; omega)
    exact g.notW_stack hst (Or.inr ⟨hw, hv⟩)
  · refine ⟨hcur.1, ?_⟩
    rw [ContractBridge.u64At_read64 _ mem (fun _ => rfl)]
    show (mem.read64 (cur C)).toNat = _
    rw [cu.pos, toNat_ofN_small hcur.1]
  · refine ⟨hcur.2, ?_⟩
    rw [ContractBridge.u64At_read64 _ mem (fun _ => rfl), BitVec.ofNat_add]
    show (mem.read64 (cur C + ofN 8)).toNat = _
    rw [cu.next, toNat_ofN_small hcur.2]

/-- `Frm` after a call: the changes are allowed, the frame bytes are kept. -/
theorem Good.frmKeep {mem mem' : Memory} (F : Frm C mem) (chg : MerkleRec.Chg C.B C.e (writable C.m C.a) C.m mem')
    (keep : ∀ p, MerkleRec.Frame C.e 192 p → mem'.read8 p = mem.read8 p) : Frm C mem' := by
  have k64 : ∀ j, j + 8 ≤ 192 → mem'.read64 (sp1 C + ofN j) = mem.read64 (sp1 C + ofN j) := by
    intro j hj
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (g.frameIn (by omega))
  refine ⟨chg, fun k hk => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← F.saved k hk]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ fun i hi => keep _ (g.frameTop hk hi)
  · rw [k64 32 (by decide)]; exact F.pos0
  · rw [k64 40 (by decide)]; exact F.next0
  · rw [k64 48 (by decide)]; exact F.p0
  · rw [k64 56 (by decide)]; exact F.form0

end

end Ssz.RISCV64.ssz_decode_value
