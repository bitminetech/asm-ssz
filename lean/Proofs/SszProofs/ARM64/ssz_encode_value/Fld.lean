import SszProofs.ARM64.ssz_encode_value.PVar5
import SszProofs.Reference.CallSiteEncodeChildFields

/-!
Field records of a container call: `fsl m a` the records the walk uses, their bytes in
the descriptor (`frec`), the record address the code computes (`rec_eq`), the flag bit
(`lsb0`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At descriptorAt TypeField fieldAt)
open Ssz.Reference (nodeRec fieldRec fieldRecs fieldVariable)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The field records of the call's container. -/
abbrev fsl (m : Bytes) (a : Args) : List TypeField := fieldRecs (D m a) (nd m a)

theorem lsb0 (x : Nat) (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x).getLsbD 0 = decide (x % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_zero]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem fsl_len (he : EntryK m a) {v : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    (fsl m a).length = (nd m a).length ∧ (nd m a).element + (fsl m a).length ≤ (D m a).fieldsCount :=
  Ssz.Proofs.Reference.CallSite.EncodeChild.fields_count_entry he hb

theorem fsl_get {k : Nat} (hk : k < (fsl m a).length) :
    (fsl m a)[k] = fieldAt m ((D m a).fieldAddr ((nd m a).element + k)) := by
  simp [fsl, fieldRecs, fieldRec]; rfl

/-- Bytes `[c, c + 8)` of field record `j`. -/
theorem frec (he : EntryK m a) (A : Adm e m a) {j : Nat} (hj : j < (D m a).fieldsCount) (c : Nat) (hc : c + 8 ≤ 32) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 ((D m a).fieldAddr j) + BitVec.ofNat 64 c) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).fieldAddr j) + BitVec.ofNat 64 c) =
        BitVec.ofNat 64 (u64At m ((D m a).fieldAddr j + c)) ∧
      ∀ p, Within (BitVec.ofNat 64 ((D m a).fieldAddr j) + BitVec.ofNat 64 c) 8 p → readable m a p ∨ writable m a p := by
  obtain ⟨_, hfit, _, _, _, _, h2, _⟩ := he.1.1.1
  have e2 : Ssz.Layout.fieldStride = 32 := rfl
  have hj' : j < (descriptorAt m a.desc).fieldsCount := hj
  have hb : (descriptorAt m a.desc).base = a.desc := rfl
  have hfa : (D m a).fieldAddr j + 32 ≤ a.desc + (D m a).size := by
    show (descriptorAt m a.desc).fieldAddr j + 32 ≤ _
    unfold Ssz.Layout.Descriptor.fieldAddr; rw [e2, hb]; simp only [e2] at h2
    have : 32 * j + 32 ≤ 32 * (descriptorAt m a.desc).fieldsCount := by omega
    show a.desc + _ + 32 * j + 32 ≤ a.desc + (descriptorAt m a.desc).size; omega
  have hge : a.desc ≤ (D m a).fieldAddr j := by
    show a.desc ≤ (descriptorAt m a.desc).fieldAddr j
    unfold Ssz.Layout.Descriptor.fieldAddr; rw [hb]; omega
  have hf : a.desc + (D m a).size ≤ 2 ^ 64 := hfit
  rw [ofNat_add]
  refine rd3 he A (by omega) fun q hq => Or.inl (Or.inl ?_)
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *
  exact ⟨by omega, by show q.toNat < a.desc + (D m a).size; omega⟩

/-- The `fields` table of the `Ctx`. -/
theorem fields_T0 (he : EntryK m a) (A : Adm e m a) :
    RdOk (T0 e) (WS e m a) (Xc a + 8#64) ∧
      (T0 e).mem.read64 (Xc a + 8#64) = BitVec.ofNat 64 ((D m a).base + (D m a).fieldsOffset) ∧
      ∀ p, Within (Xc a + 8#64) 8 p → readable m a p ∨ writable m a p := by
  have hf := ctx_fits he
  have r : ∀ q, Ssz.Layout.Within (a.ctx + 8) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  obtain ⟨o, v, f⟩ := rd3 he A (x := a.ctx + 8) (by omega) r
  rw [show Xc a + 8#64 = BitVec.ofNat 64 (a.ctx + 8) from ofNat_add _ _]
  refine ⟨o, ?_, f⟩
  rw [v]
  have h2 : Ssz.Layout.ctxFields m a.ctx = a.desc + (descriptorAt m a.desc).fieldsOffset := he.1.1.2.2.2.2.1
  unfold Ssz.Layout.ctxFields at h2
  rw [h2]; rfl

theorem rec_eq (j k : Nat) :
    BitVec.ofNat 64 ((D m a).base + (D m a).fieldsOffset) + (BitVec.ofNat 64 j <<< 5) + (BitVec.ofNat 64 k <<< 5) =
      BitVec.ofNat 64 ((D m a).fieldAddr (j + k)) := by
  unfold Ssz.Layout.Descriptor.fieldAddr
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul, Ssz.Layout.fieldStride]
  omega

end

end Ssz.ARM64.ssz_encode_value
