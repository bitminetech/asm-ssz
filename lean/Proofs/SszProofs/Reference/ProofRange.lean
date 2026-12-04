import SszProofs.Reference.ChildMain

/-!
The `Range` entry of `ssz_subtree_root` along the walk of `Reference.walkLevel` and
`Reference.walkTree` (BuildProof.lean): every subtree the walk names has a depth at
most the level's depth and a first leaf that is a multiple of 2^depth. The walk
starts at `(0, L.depth)`; a turn at depth `dd + 1` names `(lo, dd)` and
`(lo + 2^dd, dd)`, for its sibling and for the next turn.

The `ssz_child_level` and `ssz_level_root` sides of the walk are `ChildMain.child_slot`
and `ChildMain.child_levelOf`.
-/
namespace Ssz.Proofs.Reference.ProofRange

open Ssz.Layout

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

end Ssz.Proofs.Reference.ProofRange
