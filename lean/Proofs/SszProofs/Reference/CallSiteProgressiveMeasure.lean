import SszReference.Contract.L0

/-!
The measure of the Merkle recursion with the new function, for the joint induction.

The recursion is `ssz_level_root` → `ssz_progressive_root` → `ssz_subtree_root` → `ssz_level_leaf`
→ `ssz_level_root` (a level of depth below `SSZ_DEPTH_SPINE` goes from `ssz_level_root` straight to
`ssz_subtree_root`). `rank4` orders the four functions within one node, `measure4 D i f :=
4 × workNeed D i + rank4 f`. Along every call inside one node the measure falls
(`measure4_root_prog`, `measure4_prog_sub`, `measure4_root_sub`, `measure4_sub_leaf`); along
`ssz_level_leaf` → `ssz_level_root` the node changes to a child with a smaller work area
(`Measure.child_workNeed_lt`, which gives the hypothesis of `measure4_leaf_root`), so the
measure falls there too. `ssz_progressive_root` → `ssz_hash_pair` and `ssz_level_root` →
`ssz_active_fields_word` end the chain (leaves).

This file replaces `CallSiteMeasure.measure` (3 functions, factor 3) for the cycle with four
functions; the old names are untouched.
-/
namespace Ssz.Proofs.Reference.CallSite.MeasureP

open Ssz.Layout Ssz.Contract.L0

/-- The four recursive functions, in the order the recursion runs inside one node. -/
inductive Fn4 where
  | leaf
  | subtree
  | progressive
  | root

def rank4 : Fn4 → Nat
  | .leaf => 0
  | .subtree => 1
  | .progressive => 2
  | .root => 3

/-- The measure of a call of function `f` on a level of node `i`. -/
def measure4 (D : Descriptor) (i : Nat) (f : Fn4) : Nat := 4 * workNeed D i + rank4 f

/-- `ssz_level_root` → `ssz_progressive_root`. -/
theorem measure4_root_prog (D : Descriptor) (i : Nat) : measure4 D i .progressive < measure4 D i .root := by
  simp only [measure4, rank4]; omega

/-- `ssz_progressive_root` → `ssz_subtree_root`. -/
theorem measure4_prog_sub (D : Descriptor) (i : Nat) : measure4 D i .subtree < measure4 D i .progressive := by
  simp only [measure4, rank4]; omega

/-- `ssz_level_root` → `ssz_subtree_root` (a level below depth 64). -/
theorem measure4_root_sub (D : Descriptor) (i : Nat) : measure4 D i .subtree < measure4 D i .root := by
  simp only [measure4, rank4]; omega

/-- `ssz_subtree_root` → `ssz_level_leaf`. -/
theorem measure4_sub_leaf (D : Descriptor) (i : Nat) : measure4 D i .leaf < measure4 D i .subtree := by
  simp only [measure4, rank4]; omega

/-- `ssz_level_leaf` of node `i` → `ssz_level_root` of a child `j` with a smaller work area. -/
theorem measure4_leaf_root (D : Descriptor) {i j : Nat} (h : workNeed D j + 1 ≤ workNeed D i) :
    measure4 D j .root < measure4 D i .leaf := by
  simp only [measure4, rank4]; omega

/-- The measure of a call on a node depends only on the work area of the node. -/
theorem measure4_congr {D D' : Descriptor} {i i' : Nat} (f : Fn4) (h : workNeed D' i' = workNeed D i) :
    measure4 D' i' f = measure4 D i f := by
  simp only [measure4, h]

end Ssz.Proofs.Reference.CallSite.MeasureP
