import SszProofs.RISCV64.ssz_decode_value.Setup

/-! Label 288 (0x1c62..0x1cca): an accepted call. A nested value in write mode gets its size
at its start (`sd (next − p), 0(p)`); then a0 := 0 and the jump to LEAVE (`tail288`).

The size store needs (`SizeOk`): the value start `p` a multiple of 8 (the contract entry
does not state it: finding A1 in the handoff note), and the 8 bytes at `p` in the value
region below the final `cursor.next` (reference request R1). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The walk state after label 288 (`decFinish`). -/
def finOf (C : Call) (st : DState) : DState :=
  if (slotRef C.m C.a).form = formNested then
    st.store ((slotRef C.m C.a).p, u64Bytes (st.next - (slotRef C.m C.a).p))
  else st

theorem finOf_eq (C : Call) (st : DState) : decFinish (slotRef C.m C.a) (.ok st) = .ok (finOf C st) :=
  Ssz.Proofs.Reference.DecodeWalk.finish_ok _ _

/-- A byte of the value region. Irreducible: `whnf` of `valueRegion` evaluates the slot's
form from memory (`readLE`), which times out; `vr_iff` unfolds it. -/
@[irreducible] def VR (C : Call) (q : Addr) : Prop := valueRegion C.m C.a q

theorem vr_iff (C : Call) (q : Addr) : VR C q ↔ valueRegion C.m C.a q := by unfold VR; exact Iff.rfl

/-- What the size store needs, in write mode for a nested value. -/
def SizeOk (C : Call) (st : DState) : Prop :=
  (slotRef C.m C.a).form = formNested → writes C.m C.a = true →
    (slotRef C.m C.a).p % 8 = 0 ∧ (slotRef C.m C.a).p + 8 ≤ st.next ∧ st.next < 2 ^ 64 ∧
      ∀ k < 8, VR C (ofN ((slotRef C.m C.a).p + k))

/-! ## Bytes -/

theorem u64Bytes_get (v k : Nat) (hk : k < 8) : ((u64Bytes v)[k]!).toBitVec = BitVec.ofNat 8 (v / 256 ^ k) := by
  simp [u64Bytes, hk]
  rfl

theorem extract_ofN (n k : Nat) (hn : n < 2 ^ 64) :
    (ofN n).extractLsb' (8 * k) 8 = BitVec.ofNat 8 (n / 256 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]

theorem sub_ofN {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 64) : ofN a - ofN b = ofN (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

theorem wOf {C : Call} {q : Addr} (hw : writes C.m C.a = true) (hv : VR C q) :
    writable C.m C.a q := by
  unfold VR at hv
  right; exact ⟨hw, hv⟩

section
variable {C : Call} (g : Good C)
include g

theorem Good.word (x : Nat) : C.e.cpu.mem.read64 (ofN x) = ofN (u64At C.m x) := by
  rw [ContractBridge.u64At_read64 C.m C.e.cpu.mem g.adm.memory x, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Good.vFormEq : vForm C = ofN (slotRef C.m C.a).form := by
  unfold Ssz.RISCV64.ssz_decode_value.vForm; rw [← BitVec.ofNat_add, g.word]; rfl

theorem Good.vPEq : vP C = ofN (slotRef C.m C.a).p := by
  unfold Ssz.RISCV64.ssz_decode_value.vP; rw [g.word]; rfl

theorem Good.ctxW : C.e.cpu.mem.read64 (ofN C.a.ctx + ofN 16) = ofN (ctxWrite C.m C.a.ctx) := by
  rw [← BitVec.ofNat_add, g.word]; rfl

theorem Good.ctxW01 : ctxWrite C.m C.a.ctx = 0 ∨ ctxWrite C.m C.a.ctx = 1 := by
  obtain ⟨⟨_, _, _, _, _, _, _, h⟩, _⟩ := g.ent
  exact h

/-- `Frm` survives a store of 8 writable bytes. -/
theorem Frm.wStore {mem : Memory} (F : Frm C mem) {q : Addr} (hX : ∀ i < 8, writable C.m C.a (q + ofN i))
    (v : Addr) : Frm C (mem.write64 q v) := by
  have slotKeep : ∀ {j : Nat}, j + 8 ≤ 192 → (mem.write64 q v).read64 (sp1 C + ofN j) =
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

theorem Good.regionCursor {p : Addr} (hw : writes C.m C.a = true) :
    VR C p → ¬Within C.a.cursor 16 p := by
  intro hv
  unfold VR at hv
  have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
  obtain ⟨_, hap, _⟩ := (writeRegion_iff C.m C.a).mp hwr hw
  obtain ⟨h1, _⟩ := hap p hv
  exact h1

/-- The size store of label 288. -/
theorem size_store {st : DState} {mem : Memory} (F : Frm C mem) (cu : Cur C st mem)
    (hn : (slotRef C.m C.a).form = formNested) (hw : writes C.m C.a = true) (hs : SizeOk C st) :
    Frm C (mem.write64 (ofN (slotRef C.m C.a).p + 0x0) (ofN st.next - ofN (slotRef C.m C.a).p)) ∧
      Cur C (finOf C st) (mem.write64 (ofN (slotRef C.m C.a).p + 0x0) (ofN st.next - ofN (slotRef C.m C.a).p)) := by
  obtain ⟨_, hle, hlt, hreg⟩ := hs hn hw
  generalize hp : (slotRef C.m C.a).p = p at hle hreg
  have ef : finOf C st = st.store (p, u64Bytes (st.next - p)) := by unfold finOf; rw [if_pos hn, hp]
  rw [ef, MerkleRec.addZ, sub_ofN (by omega : p ≤ st.next) hlt]
  have hX : ∀ i < 8, writable C.m C.a (ofN p + ofN i) := fun i hi => by
    rw [← BitVec.ofNat_add]; exact wOf (C := C) (q := ofN (p + i)) hw (hreg i hi)
  have hC : ∀ i < 8, ¬Within C.a.cursor 16 (ofN p + ofN i) := fun i hi => by
    rw [← BitVec.ofNat_add]
    have := Good.regionCursor (p := ofN (p + i)) g hw
    exact this (hreg i hi)
  have curKeep : ∀ {k : Nat}, k + 8 ≤ 16 → (mem.write64 (ofN p) (ofN (st.next - p))).read64 (cur C + ofN k) =
      mem.read64 (cur C + ofN k) := fun hk =>
    read64_away (X := fun q => ¬Within C.a.cursor 16 q) mem hC fun i hi hn' => hn' (g.curByte hk hi)
  refine ⟨F.wStore g hX _, ?_, ?_, fun _ => ?_, fun _ x hx => ?_, ?_⟩
  · have := curKeep (k := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this]; exact cu.pos
  · rw [curKeep (by decide)]; exact cu.next
  · intro x b h
    simp only [DState.store] at h
    rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
      Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] at h
    by_cases hin : p ≤ x ∧ x < p + 8
    · rw [if_pos hin] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      apply UInt8.toBitVec_inj.mp
      show (mem.write64 (ofN p) (ofN (st.next - p))).read8 (ofN x) = _
      have ex : ofN x = ofN p + ofN (x - p) := by rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hin.1]
      rw [ex, Ssz.RISCV64.Bytes.read8_write64, sub_add_cancel', toNat_ofN_small (by omega), if_pos (by omega),
        extract_ofN _ _ (by omega), u64Bytes_get _ _ (by omega)]
    · rw [if_neg hin] at h
      simp only [Option.none_or] at h
      have hx64 : x < 2 ^ 64 := by
        by_contra hc
        rw [cu.fit hw x (by omega)] at h; exact absurd h (by simp)
      have old := cu.holds hw x b h
      rw [← old]
      have e : (mem.write64 (ofN p) (ofN (st.next - p))).read8 (ofN x) = mem.read8 (ofN x) := by
        apply Ssz.RISCV64.Bytes.read8_write64_outside
        rw [BitVec.toNat_sub, toNat_ofN_small hx64, toNat_ofN_small (by omega)]
        omega
      simp only [byteAt, addr]
      rw [e]
  · simp only [DState.store]
    rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
      Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size, if_neg (by omega), cu.fit hw x hx]
    rfl
  · intro hwrite b hstack hcursor hlast
    simp only [DState.store] at hlast
    rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
      Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] at hlast
    have hout : ¬(p ≤ b.toNat ∧ b.toNat < p + 8) := by
      intro h
      simp [h] at hlast
    simp only [ite_eq_right hout, Option.none_or] at hlast
    rw [Ssz.RISCV64.Bytes.read8_write64_outside]
    · exact cu.keep hwrite b hstack hcursor hlast
    · rw [BitVec.toNat_sub, toNat_ofN_small (by omega : p < 2 ^ 64)]
      have := b.isLt
      omega

end

end Ssz.RISCV64.ssz_decode_value
