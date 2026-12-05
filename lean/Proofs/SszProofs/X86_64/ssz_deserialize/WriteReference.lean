import SszProofs.X86_64.ssz_deserialize.Top
import SszProofs.Reference.DecodeStoresMain
import SszProofs.Reference.CallSiteDecodeTop2
import SszProofs.Reference.DecodeRequests

namespace Ssz.X86_64.ssz_deserialize

open Crypto.Baseline
open Ssz.X86_64.Machine (Bytes)
open Ssz.Contract.Deserialize
open Ssz.Layout
open Ssz.Reference


set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev measureWalk (m : Bytes) (a : Args) : Except Nat (DState × Nat) :=
  deTopWalk (descriptorAt m a.type) m 0 (startOf m a) (countOf m a)

theorem rootRec {m : Bytes} {a : Args} (he : entry m a) :
    root m a = nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root := by
  have hr := he.1.2.2.2.2.2.2.2.1
  simp [root, rootNode, Descriptor.node?, hr, nodeRec]

theorem encodingFits {m : Bytes} {a : Args} (he : entry m a) : Fits (startOf m a) (countOf m a) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := he
  unfold Fits startOf countOf
  omega

/-- Acceptance of the measure call yields acceptance of the write pass at the actual output address. -/
theorem measureToWrite {m : Bytes} {a : Args} (he : entry m a) {st : DState} {size : Nat}
    (h : measureWalk m a = .ok (st, size)) :
    ∃ value st', reference m a = .ok (value, size) ∧
      deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st', size) := by
  have ht0 := Ssz.Proofs.Reference.DecodeStores.topComposes m a.type 0 (startOf m a) (countOf m a) he.1 (encodingFits he)
  have htv := Ssz.Proofs.Reference.DecodeStores.topComposes m a.type a.value (startOf m a) (countOf m a) he.1 (encodingFits he)
  unfold reference
  change ∃ value st', Reference.decode (descriptorAt m a.type) (bytesAt m (startOf m a) (countOf m a)) = _ ∧ _
  cases hw : Reference.decode (descriptorAt m a.type) (bytesAt m (startOf m a) (countOf m a)) with
  | error c =>
    have h0 := (ht0.1 c).mp hw
    change measureWalk m a = .error c at h0
    rw [h] at h0
    cases h0
  | ok r =>
    obtain ⟨value, n⟩ := r
    obtain ⟨st0, img, h0, _, _, _⟩ := ht0.2 value n hw
    have h0' : measureWalk m a = .ok (st0, n) := h0
    rw [h] at h0'
    cases h0'
    obtain ⟨st', _, hv, _, _, _⟩ := htv.2 value size hw
    exact ⟨value, st', rfl, hv⟩

theorem measuredSize_fits {m : Bytes} {a : Args} (he : entry m a) {st : DState} {size : Nat}
    (h : measureWalk m a = .ok (st, size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value) :
    writtenExtent m a = size ∧ size ≤ valueExtent m a := by
  obtain ⟨value, _, href, _⟩ := measureToWrite he h
  unfold writtenExtent valueExtent
  by_cases hf : (root m a).sszSize = 0
  · have hsz := room hf
    rw [if_pos hf, if_pos hf, href]
    exact ⟨Nat.min_eq_left hsz, hsz⟩
  · have hfix : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by
      rwa [rootRec he] at hf
    have hsz := Ssz.Proofs.Reference.DecodeEntry2.top_size_fixed m a.type 0 (startOf m a) (countOf m a) hfix st size h
    rw [if_neg hf, if_neg hf, rootRec he, ← hsz]
    exact ⟨rfl, le_rfl⟩

end Ssz.X86_64.ssz_deserialize
