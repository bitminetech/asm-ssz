import SszProofs.X86_64.ssz_get_generalized_index.Whole

/-! Pure facts of the walk: a step keeps a node of the descriptor, a 64-bit index, and an index
that is not 0 until the walk has overflowed. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open Ssz.Layout Ssz.Reference

/-- The leaf of a position step is a 64-bit number and its next node is a node of the descriptor. -/
theorem leaf_ok (D : Descriptor) (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D) (st : GState)
    (hw : st.node < D.nodesCount) (s : Nat) (hs : s < 2 ^ 64) (hb : ¬ (nodeRec D st.node).kind ≤ kindBoolean)
    (leaf nx : Nat) (pk : Bool) (hL : gindexLeaf D st (nodeRec D st.node) s = .ok (leaf, nx, pk)) :
    leaf < 2 ^ 64 ∧ nx < D.nodesCount := by
  obtain ⟨k1, k9, hvl, hct⟩ := node_facts D hN st.node hw
  unfold gindexLeaf at hL
  by_cases h9 : (nodeRec D st.node).kind = kindContainer
  · rw [if_pos h9] at hL
    by_cases hl : (nodeRec D st.node).length ≤ s
    · rw [if_pos hl] at hL; cases hL
    · rw [if_neg hl] at hL
      simp only [Except.ok.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl, rfl⟩ := hL
      refine ⟨?_, (hct h9).2 _ (by omega)⟩
      have hfl : (fieldRec D ((nodeRec D st.node).element + s)).flags < 2 ^ 64 := u64_lt _ _
      by_cases hsp : (nodeRec D st.node).chunks = chunksSpine
      · simp only [hsp, if_true]
        unfold fieldPositionShift
        rw [Nat.shiftRight_eq_div_pow]
        have := Nat.div_le_self (fieldRec D ((nodeRec D st.node).element + s)).flags (2 ^ 8)
        omega
      · simp only [hsp, if_false]; exact hs
  · rw [if_neg h9] at hL
    by_cases hl : (nodeRec D st.node).chunks ≠ chunksSpine ∧ (nodeRec D st.node).length ≤ s
    · rw [if_pos hl] at hL; cases hL
    · rw [if_neg hl] at hL
      by_cases hby : (nodeRec D st.node).kind = kindByteVector ∨ (nodeRec D st.node).kind = kindByteList
      · rw [if_pos hby] at hL
        simp only [Except.ok.injEq, Prod.mk.injEq] at hL
        obtain ⟨rfl, rfl, rfl⟩ := hL
        exact ⟨by have := Nat.div_le_self s 32; omega, hw⟩
      · rw [if_neg hby] at hL
        by_cases hbi : (nodeRec D st.node).kind = kindBitVector ∨ (nodeRec D st.node).kind = kindBitList
        · rw [if_pos hbi] at hL
          simp only [Except.ok.injEq, Prod.mk.injEq] at hL
          obtain ⟨rfl, rfl, rfl⟩ := hL
          exact ⟨by have := Nat.div_le_self s 256; omega, hw⟩
        · rw [if_neg hbi] at hL
          simp only [Except.ok.injEq, Prod.mk.injEq] at hL
          obtain ⟨rfl, rfl, rfl⟩ := hL
          refine ⟨Nat.mod_lt _ (by decide), ?_⟩
          apply hvl
          simp only [kindBoolean, kindContainer, kindByteVector, kindByteList, kindBitVector, kindBitList, kindVector,
            kindList, not_or] at *
          omega

theorem step_ok (D : Descriptor) (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D) (st st' : GState) (s : Nat)
    (hs : s < 2 ^ 64) (l : Bool) (hw : WalkOk D st) (h : asmStep D st s l = .next st') : WalkOk D st' := by
  by_cases hp : st.packed = true
  · revert h; dsimp only [asmStep]; rw [if_pos hp]; intro h; cases h
  have hp' : st.packed = false := by simpa using hp
  by_cases hb : (nodeRec D st.node).kind ≤ kindBoolean
  · revert h; dsimp only [asmStep]; rw [hp']; simp only [Bool.false_eq_true, if_false, if_pos hb]; intro h; cases h
  by_cases hl : s = stepLength
  · revert h; dsimp only [asmStep]; rw [hp']; simp only [Bool.false_eq_true, if_false, if_neg hb, if_pos hl]
    split_ifs <;> intro h <;> cases h
  by_cases ha : s = stepActiveFields
  · revert h; dsimp only [asmStep]; rw [hp']; simp only [Bool.false_eq_true, if_false, if_neg hb, if_neg hl, if_pos ha]
    split_ifs <;> intro h <;> cases h
  rw [asm_pos D st s l hp' hb hl ha] at h
  revert h
  generalize hL : gindexLeaf D st (nodeRec D st.node) s = L
  cases L with
  | error c => intro h; cases h
  | ok v =>
    obtain ⟨leaf, nx, pk⟩ := v
    intro h
    simp only [GOut.next.injEq] at h
    subst h
    obtain ⟨hlf, hnx⟩ := leaf_ok D hN st hw.1 s hs hb leaf nx pk hL
    exact afterLeaf_ok D st _ leaf nx pk hnx hw hlf (u64_lt _ _)

end Ssz.X86_64.ssz_get_generalized_index
