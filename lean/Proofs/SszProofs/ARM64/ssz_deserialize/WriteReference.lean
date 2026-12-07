import SszProofs.ARM64.ssz_deserialize.Res
import SszProofs.Reference.DecodeRequests

namespace Ssz.ARM64.ssz_deserialize

open Crypto.Baseline Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem encodingFits {m : Memory} {a : Args} (he : entry m a) :
    Fits (startN m a) (byteListCount m a.serialized) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := he
  unfold Fits startN
  omega

/-- Acceptance of the measure call yields acceptance of the write pass at the actual output address. -/
theorem measureToWrite {m : Memory} {a : Args} (he : entry m a) {st : DState} {size : Nat}
    (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size)) :
    ∃ value st', reference m a = .ok (value, size) ∧
      deTopWalk (descriptorAt m a.type) m a.value (startN m a) (byteListCount m a.serialized) = .ok (st', size) := by
  have ht0 := Ssz.Proofs.Reference.DecodeStores.topComposes m a.type 0 (startN m a) (byteListCount m a.serialized) he.1 (encodingFits he)
  have htv := Ssz.Proofs.Reference.DecodeStores.topComposes m a.type a.value (startN m a) (byteListCount m a.serialized) he.1 (encodingFits he)
  unfold reference
  change ∃ value st', Reference.decode (descriptorAt m a.type) (bytesAt m (startN m a) (byteListCount m a.serialized)) = _ ∧ _
  cases hw : Reference.decode (descriptorAt m a.type) (bytesAt m (startN m a) (byteListCount m a.serialized)) with
  | error c =>
    have h0 := (ht0.1 c).mp hw
    change deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .error c at h0
    rw [h] at h0
    cases h0
  | ok r =>
    obtain ⟨value, n⟩ := r
    obtain ⟨st0, img, h0, _, _, _⟩ := ht0.2 value n hw
    have h0' : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st0, n) := h0
    rw [h] at h0'
    cases h0'
    obtain ⟨st', _, hv, _, _, _⟩ := htv.2 value size hw
    exact ⟨value, st', rfl, hv⟩

theorem measuredSize_fits {m : Memory} {a : Args} (he : entry m a) {st : DState} {size : Nat}
    (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value) :
    writtenExtent m a = size ∧ size ≤ valueExtent m a := by
  obtain ⟨value, _, href, _⟩ := measureToWrite he h
  unfold writtenExtent valueExtent
  by_cases hf : (root m a).sszSize = 0
  · have hsz := room hf
    rw [if_pos hf, if_pos hf, href]
    exact ⟨Nat.min_eq_left hsz, hsz⟩
  · have hfix : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by
      rw [rootNode_rec he]
      exact hf
    have hsz := Ssz.Proofs.Reference.DecodeEntry2.top_size_fixed m a.type 0 (startN m a) (byteListCount m a.serialized) hfix st size h
    rw [if_neg hf, if_neg hf]
    unfold root
    rw [← rootNode_rec he, ← hsz]
    exact ⟨rfl, le_rfl⟩

/-- A variable-size value always includes its eight-byte size field. -/
theorem measuredSize_min {m : Memory} {a : Args} (he : entry m a)
    (hv : (root m a).sszSize = 0) {st : DState} {size : Nat}
    (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size)) :
    8 ≤ size := by
  have hN := Ssz.Proofs.Reference.DecodeComposes.allValid_of m a.type he.1
  have hE := Ssz.Proofs.Reference.DecodeComposes.noEmpty_of m a.type he.1
  have hco := (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_deserialize m a he 0).1
  have zero : ¬(rootNode m a.type).sszSize ≠ 0 := fun hn => hn hv
  simp only [rootNode_rec he, if_neg zero] at hco
  cases hw : WF m a ⟨0, 0, formTop⟩ ⟨startN m a, 0, []⟩ with
  | error c =>
    rw [top_var_err he hv hw] at h
    cases h
  | ok state =>
    rw [top_var_ok he hv hw] at h
    have sz : size = state.next := by
      split at h
      · exact ((Prod.mk.inj (Except.ok.inj h)).2.trans (Nat.sub_zero _)).symm
      · split at h
        · cases h
        · exact ((Prod.mk.inj (Except.ok.inj h)).2.trans (Nat.sub_zero _)).symm
    obtain ⟨hn, hf⟩ := Ssz.Proofs.Reference.DecodeRequests.nonplace_vf hN hE _ _ _ _ _ _ hco
      (by decide) hw
    rw [sz]
    exact Nat.le_trans hf (by simpa only [Nat.zero_add] using hn)

end Ssz.ARM64.ssz_deserialize
