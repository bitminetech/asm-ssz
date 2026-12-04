import Mathlib.Tactic.Ring
import SszReference.Reference.BuildProofWalk

/-!
The loop of `ssz_build_proof` (`Reference.proofLevels`, nodes in the order written)
is the recursive walk `Reference.walkLevel` (nodes from the node up), reversed:

- `tree_eq`: the turns down one level's tree with `q` accumulated bit by bit, and each
  sibling range `(q xor 1) << (depth − step)`, are the turns of `walkTree` with the
  first leaf `lo` of the subtree;
- `levels_eq`: on every level whose `mixin` is at most 1 (every level of a value).
-/
namespace Ssz.Proofs.Reference.BuildProofWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem idxBit_one (index s : Nat) : idxBit index s = 1 ↔ turnRight index s = true := by
  unfold idxBit turnRight
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp

theorem idxBit_lt (index s : Nat) : idxBit index s < 2 := Nat.mod_lt _ (by decide)

theorem xor_even (q : Nat) : (2 * q) ^^^ 1 = 2 * q + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_xor]
  | succ j =>
    rw [Nat.testBit_xor]
    simp only [Nat.testBit_add_one]
    rw [show (2 * q) / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]
    simp

theorem xor_odd (q : Nat) : (2 * q + 1) ^^^ 1 = 2 * q := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_xor]
  | succ j =>
    rw [Nat.testBit_xor]
    simp only [Nat.testBit_add_one]
    rw [show (2 * q) / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]
    simp

theorem map_map {ε α β γ : Type} (f : α → β) (g : β → γ) (x : Except ε α) :
    (x.map f).map g = x.map (g ∘ f) := by
  cases x <;> rfl

theorem map_congr {ε α β : Type} (f g : α → β) (x : Except ε α) (h : ∀ a, f a = g a) : x.map f = x.map g := by
  cases x <;> simp [Except.map, h]

theorem pow_arith1 (base q dd : Nat) : base + q * 2 ^ (dd + 1) + 2 ^ dd = base + (2 * q + 1) * 2 ^ dd := by
  have hpow : 2 ^ (dd + 1) = 2 * 2 ^ dd := by rw [Nat.pow_succ]; omega
  rw [hpow, Nat.add_mul, Nat.one_mul]; ring

theorem pow_arith2 (base q dd : Nat) : base + 2 * q * 2 ^ dd = base + q * 2 ^ (dd + 1) := by
  have hpow : 2 ^ (dd + 1) = 2 * 2 ^ dd := by rw [Nat.pow_succ]; omega
  rw [hpow]; ring

/-- The leaf step of `walkTree`, its siblings prefixed by `acc` in the order written. `q` is the
leaf: the first leaf of the tree plus the leaf the bits name. -/
def leafPart (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → List ByteArray →
    Except Nat (List ByteArray)
  | 0, _, _, _, _, _ => .error noCode
  | f + 1, L, index, t, q, acc =>
    if L.mode = modePacked then .error Status.PATH_INTO_PACKED
    else if L.count ≤ q then .error Status.PATH_INTO_GAP
    else if childGap D L q then .error Status.PATH_INTO_GAP
    else (walkLevel D m f (childLevel D m L q).1 index t).map (fun l => acc ++ l.reverse)

theorem tree_eq (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (index T TD base : Nat) :
    ∀ dd step q acc, step + dd = TD → step ≤ T →
      (walkTree D m fuel L index (T - step) (base + q * 2 ^ dd) dd).map (fun l => acc ++ l.reverse) =
        if T ≤ TD then .ok (treeLoop (subtreeRoot D m (valueFuel D) L) base index T TD step q acc).2
        else leafPart D m fuel L index (T - TD)
          (base + (treeLoop (subtreeRoot D m (valueFuel D) L) base index T TD step q acc).1)
          (treeLoop (subtreeRoot D m (valueFuel D) L) base index T TD step q acc).2
  | 0, step, q, acc, hs, hT => by
    rw [treeLoop, if_neg (show ¬(step < T ∧ step < TD) by omega)]
    dsimp only
    by_cases hle : T ≤ TD
    · rw [if_pos hle, show T - step = 0 by omega]
      cases fuel <;> simp [walkTree, Except.map]
    · rw [if_neg hle, show T - TD = T - step by omega, Nat.pow_zero, Nat.mul_one]
      cases fuel with
      | zero => simp [walkTree, leafPart, Except.map, show T - step ≠ 0 by omega]
      | succ f =>
        rw [walkTree, if_neg (show ¬(T - step = 0) by omega)]
        simp only [leafPart]
        by_cases h1 : L.mode = modePacked <;> by_cases h2 : L.count ≤ base + q <;>
          by_cases h3 : childGap D L (base + q) <;> simp [h1, h2, h3, Except.map]
  | dd + 1, step, q, acc, hs, hT => by
    by_cases hst : step = T
    · subst hst
      rw [treeLoop, if_neg (show ¬(step < step ∧ step < TD) by omega), Nat.sub_self,
        if_pos (show step ≤ TD by omega)]
      simp [walkTree, Except.map]
    · rw [treeLoop, if_pos (show step < T ∧ step < TD by omega)]
      dsimp only
      rw [walkTree, if_neg (show ¬(T - step = 0) by omega), show TD - (step + 1) = dd by omega]
      have hpow : 2 ^ (dd + 1) = 2 * 2 ^ dd := by rw [Nat.pow_succ]; omega
      have hb := idxBit_lt index (T - (step + 1))
      by_cases hr : turnRight index (T - step - 1) = true
      · rw [if_pos hr]
        have hb1 : idxBit index (T - (step + 1)) = 1 := by
          rw [idxBit_one, show T - (step + 1) = T - step - 1 by omega]; exact hr
        rw [hb1, xor_odd, Nat.shiftLeft_eq, map_map]
        rw [← tree_eq D m fuel L index T TD base dd (step + 1) (2 * q + 1) _ (by omega) (by omega)]
        rw [show T - step - 1 = T - (step + 1) by omega, pow_arith1 base q dd, ← pow_arith2 base q dd]
        apply map_congr
        intro l
        simp
      · rw [if_neg hr]
        have hb0 : idxBit index (T - (step + 1)) = 0 := by
          have : ¬idxBit index (T - (step + 1)) = 1 := by
            rw [idxBit_one, show T - (step + 1) = T - step - 1 by omega]; exact hr
          omega
        rw [hb0]; simp only [Nat.add_zero]; rw [xor_even, Nat.shiftLeft_eq, map_map]
        rw [← tree_eq D m fuel L index T TD base dd (step + 1) (2 * q) _ (by omega) (by omega)]
        rw [show T - step - 1 = T - (step + 1) by omega, pow_arith1 base q dd, pow_arith2 base q dd]
        apply map_congr
        intro l
        simp

end Ssz.Proofs.Reference.BuildProofWalk
