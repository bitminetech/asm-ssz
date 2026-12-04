import SszReference.Contract.L0

/-!
The `Range` entry of `ssz_subtree_root` along the walk of `Reference.walkLevel` and
`Reference.walkTree` (BuildProof.lean): every subtree the walk names has a depth at
most the level's depth and a first leaf that is a multiple of 2^depth. The walk
starts at `(0, L.depth)`; a turn at depth `dd + 1` names `(lo, dd)` and
`(lo + 2^dd, dd)`, for its sibling and for the next turn.

The `ssz_child_level` and `ssz_level_root` sides of the walk are `ChildMain.child_slot`
and `ChildMain.child_levelOf`.

On a spine level (depth `SSZ_DEPTH_SPINE`) the walk runs the same halving inside spine level
`k` (leaf offset `spineLo k`, depth `2 k`): every subtree it names is `InSpineLevel` (hence a
`RangeStart` of the level), and the spine levels themselves are `SpineStart` ranges
(`CallSiteBuildProof5.spineNext`).
-/
namespace Ssz.Proofs.Reference.ProofRange

open Ssz.Layout Ssz.Reference Ssz.Contract.L0

/-- The `Range` entry of `ssz_subtree_root` (`depth ≤ L.depth`, `lo % 2^depth = 0`). -/
def RangeOk (L : Level) (lo dd : Nat) : Prop := dd ≤ L.depth ∧ lo % 2 ^ dd = 0

/-- The whole tree of the level: the first walk call and the mixed-in contents sibling. -/
theorem range_top (L : Level) : RangeOk L 0 L.depth := ⟨Nat.le_refl _, Nat.zero_mod _⟩

/-- The left half of a subtree. -/
theorem range_left (L : Level) (lo dd : Nat) (h : RangeOk L lo (dd + 1)) : RangeOk L lo dd := by
  refine ⟨by have := h.1; omega, ?_⟩
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ dd)) (Nat.dvd_of_mod_eq_zero h.2)

/-- The right half of a subtree. -/
theorem range_right (L : Level) (lo dd : Nat) (h : RangeOk L lo (dd + 1)) : RangeOk L (lo + 2 ^ dd) dd := by
  have hl := range_left L lo dd h
  exact ⟨hl.1, by rw [Nat.add_mod_right]; exact hl.2⟩

/-- Both subtrees one turn names meet the entry: the sibling and the next turn. -/
theorem range_turn (L : Level) (lo dd : Nat) (h : RangeOk L lo (dd + 1)) :
    RangeOk L lo dd ∧ RangeOk L (lo + 2 ^ dd) dd :=
  ⟨range_left L lo dd h, range_right L lo dd h⟩

/-! ## Inside spine level `k` -/

/-- The left half of a subtree inside spine level `k`. -/
theorem inSpine_left {lo dd k : Nat} (h : InSpineLevel lo (dd + 1) k) : InSpineLevel lo dd k := by
  obtain ⟨hk, hd, hlo, hhi, hmod⟩ := h
  have h2 : 2 ^ (dd + 1) = 2 ^ dd * 2 := Nat.pow_succ 2 dd
  have h3 := Nat.two_pow_pos dd
  refine ⟨hk, by omega, hlo, by omega, ?_⟩
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ dd)) (Nat.dvd_of_mod_eq_zero hmod)

/-- The right half of a subtree inside spine level `k`. -/
theorem inSpine_right {lo dd k : Nat} (h : InSpineLevel lo (dd + 1) k) : InSpineLevel (lo + 2 ^ dd) dd k := by
  have hl := inSpine_left h
  obtain ⟨hk, hd, hlo, hhi, hmod⟩ := h
  have h2 : 2 ^ (dd + 1) = 2 ^ dd * 2 := Nat.pow_succ 2 dd
  have h3 := Nat.two_pow_pos dd
  refine ⟨hk, hl.2.1, by omega, by omega, ?_⟩
  rw [show lo + 2 ^ dd - spineLo k = (lo - spineLo k) + 2 ^ dd by omega, Nat.add_mod_right]
  exact hl.2.2.2.2

/-- The `Range` entry of `ssz_subtree_root` on a level of any depth: the left half of a range. -/
theorem rangeStart_left {ld lo dd : Nat} (h : RangeStart ld lo (dd + 1)) : RangeStart ld lo dd := by
  rcases h with h | ⟨hd, k, hk⟩
  · left
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ dd)) (Nat.dvd_of_mod_eq_zero h)
  · exact Or.inr ⟨hd, k, inSpine_left hk⟩

/-- The right half of a range. -/
theorem rangeStart_right {ld lo dd : Nat} (h : RangeStart ld lo (dd + 1)) : RangeStart ld (lo + 2 ^ dd) dd := by
  rcases h with h | ⟨hd, k, hk⟩
  · left
    have hl : lo % 2 ^ dd = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ dd)) (Nat.dvd_of_mod_eq_zero h))
    rw [Nat.add_mod_right]; exact hl
  · exact Or.inr ⟨hd, k, inSpine_right hk⟩

/-- Both subtrees one turn names meet the entry, on any level. -/
theorem rangeStart_turn {ld lo dd : Nat} (h : RangeStart ld lo (dd + 1)) :
    RangeStart ld lo dd ∧ RangeStart ld (lo + 2 ^ dd) dd :=
  ⟨rangeStart_left h, rangeStart_right h⟩

end Ssz.Proofs.Reference.ProofRange
