import SszProofs.X86_64.ssz_get_generalized_index.Pos
import SszProofs.Reference.MerkleBase

/-! What a valid descriptor gives the loop: the kind of every node is one of the nine
kinds, a container's fields lie in the field table and name nodes, and a vector's or
list's element is a node. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open Ssz.Layout Ssz.Reference

theorem info_kind (D : Descriptor) (f i : Nat) (info : Builder.Info) (n : TypeNode) (hn : D.node? i = some n)
    (h : Builder.info D (f + 1) i = some info) : 1 ≤ n.kind ∧ n.kind ≤ 9 := by
  revert h
  simp only [Builder.info, hn, Option.bind_eq_bind, Option.bind_some]
  by_cases h1 : n.kind = kindBoolean
  · intro _; unfold kindBoolean at h1; omega
  by_cases h2 : n.kind = kindUint
  · intro _; unfold kindUint at h2; omega
  by_cases h3 : n.kind = kindByteVector
  · intro _; unfold kindByteVector at h3; omega
  by_cases h4 : n.kind = kindByteList
  · intro _; unfold kindByteList at h4; omega
  by_cases h5 : n.kind = kindBitVector
  · intro _; unfold kindBitVector at h5; omega
  by_cases h6 : n.kind = kindBitList
  · intro _; unfold kindBitList at h6; omega
  by_cases h7 : n.kind = kindVector ∨ n.kind = kindList
  · intro _; unfold kindVector kindList at h7; omega
  by_cases h9 : n.kind = kindContainer
  · intro _; unfold kindContainer at h9; omega
  simp [h1, h2, h3, h4, h5, h6, h7, h9]

theorem node_facts (D : Descriptor) (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D) (i : Nat) (hi : i < D.nodesCount) :
    1 ≤ (nodeRec D i).kind ∧ (nodeRec D i).kind ≤ 9 ∧
    ((nodeRec D i).kind = kindVector ∨ (nodeRec D i).kind = kindList → (nodeRec D i).element < D.nodesCount) ∧
    ((nodeRec D i).kind = kindContainer →
      (nodeRec D i).element + (nodeRec D i).length ≤ D.fieldsCount ∧
      ∀ x, x < (nodeRec D i).length → (fieldRec D ((nodeRec D i).element + x)).node < D.nodesCount) := by
  obtain ⟨n, info, hn, hinf, -, -, -, -, -, -, hvl, hct⟩ := hN i hi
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
