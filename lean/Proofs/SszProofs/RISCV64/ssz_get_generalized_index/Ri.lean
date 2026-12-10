import SszProofs.RISCV64.ssz_get_generalized_index.Iter

/-! A reference walk state that has not overflowed has an index of at least 1 (`RI`), and the
leaf of a position step is a 64 bit number. Both are needed to relate the spine placement of
the registers to `spineTurn`. -/

namespace Ssz.RISCV64.GG

open Ssz.Layout
open Ssz.Reference

theorem shiftR_pos (i1 d leaf : Nat) (hi : 1 ≤ i1) (hd : d ≤ 64) (hd0 : d ≠ 0)
    (h : i1 >>> (64 - d) = 0) : 1 ≤ shiftR i1 d leaf := by
  rw [Nat.shiftRight_eq_div_pow] at h
  have hlt : i1 < 2 ^ (64 - d) := by
    by_contra hc
    have h1 : 2 ^ (64 - d) ≤ i1 := by omega
    have h2 := Nat.div_pos h1 (Nat.two_pow_pos _)
    omega
  have h1 : (i1 + 1) * 2 ^ d ≤ 2 ^ (64 - d) * 2 ^ d := Nat.mul_le_mul_right _ hlt
  rw [← Nat.pow_add, Nat.sub_add_cancel hd, Nat.add_mul, Nat.one_mul] at h1
  have h2 := Nat.two_pow_pos d
  have h3 := Nat.mul_le_mul_right (2 ^ d) hi
  have e : (i1 <<< d) % 2 ^ 64 = i1 * 2 ^ d := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  unfold shiftR
  rw [e]
  exact Nat.le_trans (by omega) Nat.left_le_or

theorem ri_spineTurn (r : GState) (hr : RI r) (leaf nxt : Nat) (pk : Bool) (hl : leaf < 2 ^ 64) :
    RI (spineTurn r leaf nxt pk) := by
  unfold RI spineTurn
  by_cases hov : r.over = true
  · rw [if_pos hov]
    intro h
    simp at h
  · rw [if_neg hov]
    have hov' : r.over = false := by simpa using hov
    have h1 : 1 ≤ r.index := hr hov'
    by_cases hf : Nat.log2 r.index + 1 + spineAdded leaf ≤ 64
    · rw [if_pos hf]
      intro _
      exact spineIndex_pos h1 hl
    · rw [if_neg hf]
      intro h
      simp at h

theorem ri_nextIdx (st : GState) (hr : RI st) (n : TypeNode) (leaf : Nat) (hd : treeDepth n.chunks ≤ 64)
    (nxt : Nat) (pk : Bool) :
    RI ⟨nxt, (nextIdx shiftR st n leaf).1, pk, (nextIdx shiftR st n leaf).2⟩ := by
  have hr' : st.over = false → 1 ≤ st.index := hr
  unfold RI
  intro h
  change (nextIdx shiftR st n leaf).2 = false at h
  show 1 ≤ (nextIdx shiftR st n leaf).1
  unfold nextIdx at h ⊢
  by_cases hl : isListKind n.kind = true
  · by_cases hd0 : treeDepth n.chunks = 0
    · simp only [hl, hd0, if_true] at h ⊢
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
      have := hr' h.1
      omega
    · simp only [hl, hd0, if_true, if_false] at h ⊢
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le, ne_eq, Decidable.not_not] at h
      have := hr' h.1.1
      exact shiftR_pos _ _ _ (by omega) hd hd0 h.2
  · by_cases hd0 : treeDepth n.chunks = 0
    · simp only [hl, hd0, if_true, Bool.false_eq_true, if_false] at h ⊢
      exact hr' h
    · simp only [hl, hd0, if_true, Bool.false_eq_true, if_false] at h ⊢
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h
      exact shiftR_pos _ _ _ (hr' h.1) hd hd0 h.2

theorem ri_turn (r r' : GState) (hr : RI r) (n : TypeNode) (L : Except Nat (Nat × Nat × Bool)) (s : Nat)
    (last : Bool) (hd : treeDepth n.chunks ≤ 64) (hL : ∀ v, L = .ok v → v.1 < 2 ^ 64)
    (h : turn shiftR spineTurn r n L s last = .next r') : RI r' := by
  by_cases hp : r.packed = true
  · rw [turn_packed _ _ _ _ _ _ _ hp] at h; cases h
  have hp' : r.packed = false := by simpa using hp
  by_cases hb : n.kind ≤ kindBoolean
  · rw [turn_basic _ _ _ _ _ _ _ hp' hb] at h; cases h
  by_cases hs : s = stepLength
  · rw [turn_len _ _ _ _ _ _ _ hp' hb hs] at h
    by_cases hli : isListKind n.kind = true
    · rw [if_pos hli] at h
      split at h <;> cases h
    · rw [if_neg hli] at h; cases h
  by_cases hs2 : s = stepActiveFields
  · rw [turn_act _ _ _ _ _ _ _ hp' hb hs hs2] at h
    split at h
    · split at h <;> cases h
    · cases h
  cases L with
  | error c => rw [turn_err _ _ _ _ _ _ _ hp' hb hs hs2 rfl] at h; cases h
  | ok v =>
    obtain ⟨leaf, nxt, pk⟩ := v
    by_cases hsp : n.chunks = chunksSpine
    · rw [turn_ok_sp _ _ _ _ _ _ _ hp' hb hs hs2 rfl hsp] at h
      cases h
      exact ri_spineTurn r hr leaf nxt pk (hL _ rfl)
    · rw [turn_ok _ _ _ _ _ _ _ hp' hb hs hs2 rfl hsp] at h
      cases h
      exact ri_nextIdx r hr n leaf hd nxt pk

theorem ri_step (D : Descriptor) (r r' : GState) (hr : RI r) (s : Nat) (last : Bool)
    (hd : treeDepth (nodeRec D r.node).chunks ≤ 64)
    (hL : ∀ v, gindexLeaf D r (nodeRec D r.node) s = .ok v → v.1 < 2 ^ 64)
    (h : gindexStep D r s last = .next r') : RI r' := by
  rw [gindexStep_turn] at h
  exact ri_turn r r' hr _ _ s last hd hL h

theorem leaf_lt (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (hs : s < 2 ^ 64) :
    ∀ v, gindexLeaf D st n s = .ok v → v.1 < 2 ^ 64 := by
  intro v h
  unfold gindexLeaf at h
  by_cases h9 : n.kind = kindContainer
  · rw [if_pos h9] at h
    by_cases hle : n.length ≤ s
    · rw [if_pos hle] at h; cases h
    · rw [if_neg hle] at h
      cases h
      show (if n.chunks = chunksSpine then (fieldRec D (n.element + s)).flags >>> fieldPositionShift else s) < 2 ^ 64
      split
      · rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (u64_lt _ _)
      · exact hs
  · rw [if_neg h9] at h
    by_cases hlim : n.chunks ≠ chunksSpine ∧ n.length ≤ s
    · rw [if_pos hlim] at h; cases h
    · rw [if_neg hlim] at h
      by_cases hb : n.kind = kindByteVector ∨ n.kind = kindByteList
      · rw [if_pos hb] at h; cases h; exact lt_of_le_of_lt (Nat.div_le_self _ _) hs
      · rw [if_neg hb] at h
        by_cases hbi : n.kind = kindBitVector ∨ n.kind = kindBitList
        · rw [if_pos hbi] at h; cases h; exact lt_of_le_of_lt (Nat.div_le_self _ _) hs
        · rw [if_neg hbi] at h; cases h; exact Nat.mod_lt _ (by decide)

end Ssz.RISCV64.GG
