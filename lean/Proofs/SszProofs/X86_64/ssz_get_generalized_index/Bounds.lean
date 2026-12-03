import SszProofs.X86_64.ssz_get_generalized_index.Whole

/-! Pure facts of the walk: a step keeps a node of the descriptor and a 64-bit
index, and the instruction count of a turn is at most 67. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open Ssz.Layout Ssz.Reference

theorem step_ok (D : Descriptor) (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D) (st st' : GState) (s : Nat)
    (hs : s < 2 ^ 64) (l : Bool) (hw : WalkOk D st) (h : asmStep D st s l = .next st') : WalkOk D st' := by
  obtain ⟨k1, k9, hvl, hct⟩ := node_facts D hN st.node hw.1
  by_cases hp : st.packed = true
  · revert h; dsimp only [asmStep]; rw [if_pos hp]; intro h; cases h
  have hp' : st.packed = false := by simpa using hp
  by_cases hb : (nodeRec D st.node).kind ≤ kindBoolean
  · revert h; dsimp only [asmStep]; rw [hp']; simp only [Bool.false_eq_true, if_false, if_pos hb]; intro h; cases h
  by_cases hl : s = stepLength
  · revert h; dsimp only [asmStep]; rw [hp']; simp only [Bool.false_eq_true, if_false, if_neg hb, if_pos hl]
    split_ifs <;> intro h <;> cases h
  rw [asm_pos D st s l hp' hb hl] at h
  revert h
  generalize hL : gindexLeaf D st (nodeRec D st.node) s = L
  cases L with
  | error c => intro h; cases h
  | ok v =>
    obtain ⟨leaf, nx, pk⟩ := v
    intro h
    simp only [GOut.next.injEq] at h
    subst h
    unfold gindexLeaf at hL
    split_ifs at hL with h9 hln hby hbi <;> simp only [Except.ok.injEq, reduceCtorEq, Prod.mk.injEq] at hL
    · obtain ⟨rfl, rfl, rfl⟩ := hL
      constructor
      · exact (hct h9).2 _ (by omega)
      · have := splice_lt (isListKind (nodeRec D st.node).kind) (treeDepth (nodeRec D st.node).chunks) s st.index
          st.over hw.2 hs
        dsimp only; exact this
    · obtain ⟨rfl, rfl, rfl⟩ := hL
      constructor
      · exact hw.1
      · have := splice_lt (isListKind (nodeRec D st.node).kind) (treeDepth (nodeRec D st.node).chunks) (s / 32)
          st.index st.over hw.2 (by have := Nat.div_le_self s 32; omega)
        dsimp only; exact this
    · obtain ⟨rfl, rfl, rfl⟩ := hL
      constructor
      · exact hw.1
      · have := splice_lt (isListKind (nodeRec D st.node).kind) (treeDepth (nodeRec D st.node).chunks) (s / 256)
          st.index st.over hw.2 (by have := Nat.div_le_self s 256; omega)
        dsimp only; exact this
    · obtain ⟨rfl, rfl, rfl⟩ := hL
      constructor
      · dsimp only
        apply hvl
        simp only [kindBoolean, kindContainer, kindByteVector, kindByteList, kindBitVector, kindBitList, kindVector,
          kindList, not_or] at *
        omega
      · dsimp only
        exact splice_lt _ _ _ _ _ hw.2 (Nat.mod_lt _ (by decide))

end Ssz.X86_64.ssz_get_generalized_index
