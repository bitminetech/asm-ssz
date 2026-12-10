import SszProofs.X86_64.ssz_get_generalized_index.Pos

/-! What a valid descriptor gives the loop: the kind of every node is one of the nine
kinds, a container's fields lie in the field table and name nodes, and a vector's or
list's element is a node. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open Ssz.Layout Ssz.Reference

theorem info_kind (D : Descriptor) (f i : Nat) (info : Builder.Info) (n : TypeNode) (hn : D.node? i = some n)
    (h : Builder.info D (f + 1) i = some info) : 1 ≤ n.kind ∧ n.kind ≤ 9 := by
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

theorem node_facts (D : Descriptor) (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D) (i : Nat) (hi : i < D.nodesCount) :
    1 ≤ (nodeRec D i).kind ∧ (nodeRec D i).kind ≤ 9 ∧
    ((nodeRec D i).kind = kindVector ∨ (nodeRec D i).kind = kindList → (nodeRec D i).element < D.nodesCount) ∧
    ((nodeRec D i).kind = kindContainer →
      (nodeRec D i).element + (nodeRec D i).length ≤ D.fieldsCount ∧
      ∀ x, x < (nodeRec D i).length → (fieldRec D ((nodeRec D i).element + x)).node < D.nodesCount) := by
  obtain ⟨n, info, hn, hinf, -, -, -, -, -, -, hvl, hct, -, -, -⟩ := hN i hi
  have e := Ssz.Proofs.Reference.GindexStep.nodeRec_eq hn
  rw [e]
  have hf : D.fuel = D.nodesCount + 1 := rfl
  rw [hf] at hinf
  obtain ⟨k1, k9⟩ := info_kind D _ i info n hn hinf
  refine ⟨k1, k9, fun hk => (hvl hk).2, fun hk => ?_⟩
  obtain ⟨hle, fs, hfs, hall, -⟩ := hct hk
  refine ⟨hle, fun x hx => ?_⟩
  obtain ⟨hlen, hget⟩ := Ssz.Proofs.Reference.MerkleBase.option_mapM_spec _ _ fs hfs
  have hx' : x < (List.range n.length).length := by simp; exact hx
  have hx2 : x < fs.length := by rw [hlen]; exact hx'
  have g := hget x hx' hx2
  simp only [List.getElem_range] at g
  have fx : fieldRec D (n.element + x) = fs[x] := by
    rw [← Ssz.Proofs.Reference.GindexStep.fieldRec_eq (by omega)]
    rw [g]; rfl
  rw [fx]
  exact (hall _ (List.getElem_mem hx2)).2

end Ssz.X86_64.ssz_get_generalized_index
