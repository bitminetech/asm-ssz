import SszProofs.RISCV64.ssz_get_generalized_index.Spec
import SszReference.Contract.ssz_get_generalized_index

/-! The layout facts `Good` from the contract entry. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.Contract.GetGeneralizedIndex

/-- The public data of a call with contract memory `V`. -/
def pubOf (base : Addr) (V : Crypto.Baseline.Memory) (a : Args) : Pub := ⟨base, V, a.type, a.path, a.gindex⟩

theorem info_kind {D : Descriptor} {i f : Nat} {info : Builder.Info} {n : TypeNode}
    (h : Builder.info D f i = some info) (hn : D.node? i = some n) : n.kind ≤ 9 := by
  cases f with
  | zero => simp [Builder.info] at h
  | succ f =>
    by_contra hk
    have h1 : n.kind ≠ kindBoolean := by simp [kindBoolean]; omega
    have h2 : n.kind ≠ kindUint := by simp [kindUint]; omega
    have h3 : n.kind ≠ kindByteVector := by simp [kindByteVector]; omega
    have h4 : n.kind ≠ kindByteList := by simp [kindByteList]; omega
    have h5 : n.kind ≠ kindBitVector := by simp [kindBitVector]; omega
    have h6 : n.kind ≠ kindBitList := by simp [kindBitList]; omega
    have h7 : n.kind ≠ kindVector := by simp [kindVector]; omega
    have h8 : n.kind ≠ kindList := by simp [kindList]; omega
    have h9 : n.kind ≠ kindContainer := by simp [kindContainer]; omega
    simp [Builder.info, hn, h1, h2, h3, h4, h5, h6, h7, h8, h9] at h

theorem nodeOk_of {D : Descriptor} (hN : ∀ i, i < D.nodesCount → D.NodeValid i) {i : Nat}
    (hi : i < D.nodesCount) : NodeOk D i := by
  obtain ⟨n, info, hn, hinfo, -, -, -, -, -, -, hseq, hcont, ha, -, -⟩ := hN i hi
  have e := Ssz.Proofs.Reference.GindexStep.nodeRec_eq hn
  refine ⟨hi, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact info_kind hinfo hn
  · rw [e]; intro h; exact (hseq h).2
  · rw [e]; intro h
    obtain ⟨hfc, fs, hfs, hnodes, -⟩ := hcont h
    refine ⟨hfc, fun j hj => ?_⟩
    have hl := Ssz.Proofs.Reference.MerkleNodes.fieldsOf_length D n fs hfs
    have hg := Ssz.Proofs.Reference.MerkleFixed.fieldsOf_get D n fs hfs j (by omega)
    rw [Ssz.Proofs.Reference.GindexStep.fieldRec_eq (by omega)] at hg
    rw [hg]
    exact (hnodes _ (List.getElem_mem _)).2
  · rw [e]; intro h
    rcases ha h with ⟨k, -⟩ | ⟨k, -⟩ | k
    exacts [Or.inl k, Or.inr (Or.inl k), Or.inr (Or.inr k)]

theorem good_of (base : Addr) {m : Crypto.Baseline.Memory} {a : Args} (ent : entry m a) :
    Good (pubOf base m a) := by
  obtain ⟨⟨dA, dF, no, noA, nf, foA, fs, root, hN, -, -, -⟩, ⟨pA, pO, pOA, pS, pF⟩, ⟨gA, gF⟩, -, -⟩ := ent
  exact ⟨dA, dF, no, noA, nf, foA, fs, root, fun i hi => nodeOk_of hN hi, pA, pO, pOA, pS, pF, gA, gF⟩

end Ssz.RISCV64.GG
