import SszProofs.RISCV64.ssz_deserialize.MeasureBase
import SszProofs.Reference.DecodeStoresMain
import SszProofs.Reference.CallSiteDecodeTop2
import SszProofs.Reference.DecodeRequests

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

theorem measuredSize_min {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (hvar : P.nSsz = 0) {walk : DState} {size : Nat}
    (h : measureWalk m a = .ok (walk, size)) : 8 ≤ size := by
  have hvar' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by
    rw [nrZ g]
    exact hvar
  have hv := g.ent.1
  have hN := Ssz.Proofs.Reference.DecodeComposes.allValid_of m a.type hv
  have hE := Ssz.Proofs.Reference.DecodeComposes.noEmpty_of m a.type hv
  have hCount : countOf m a < 2 ^ 64 := Ssz.RISCV64.ssz_child_level.u64_lt _ _
  have hEnd : startOf m a + countOf m a ≤ 2 ^ 56 := g.ent.2.2.2.2.2.2.2.2.2.2.2.1
  have hco := Ssz.Proofs.Reference.DecodeEntry2.top_callOk m a.type 0 (startOf m a) (countOf m a) hv hCount hEnd
  have hp := measure_variable g hvar
  rw [h] at hp
  cases hw : rawMeasure m a with
  | error c =>
    rw [hw] at hp
    cases hp
  | ok st =>
    rw [hw] at hp
    simp only [Except.bind] at hp
    have hsize : size = st.next := by
      split at hp
      · exact (Prod.mk.inj (Except.ok.inj hp)).2
      · split at hp
        · cases hp
        · exact (Prod.mk.inj (Except.ok.inj hp)).2
    have H := Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot_var (descriptorAt m a.type) 0 (startOf m a) hvar'
    unfold rawMeasure at hw
    rw [H.1, H.2] at hw
    dsimp only at hco
    simp only [ite_eq_right (not_not_intro hvar')] at hco
    obtain ⟨h1, h2⟩ := Ssz.Proofs.Reference.DecodeRequests.nonplace_vf hN hE _ _ _ _ _ st hco (by decide) hw
    omega

end Ssz.RISCV64.ssz_deserialize
