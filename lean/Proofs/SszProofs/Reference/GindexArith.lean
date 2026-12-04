import SszReference.Reference.GindexWalk
import SszReference.Reference.GetGeneralizedIndex

/-!
Arithmetic of the node walk of `ssz_get_generalized_index`: the tree depth of the
assembly is EthLib's `depthFor`, EthLib's `gindexConcat` is a splice `cat` that
associates, and the u64 index with its overflow flag tracks the exact index
through each shift.
-/
namespace Ssz.Proofs.Reference.GindexArith

open Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-! ## Tree depth -/

theorem depthFor_eq_treeDepth : ∀ c, depthFor c = treeDepth c := by
  intro c
  refine Nat.strongRecOn c ?_
  intro c ih
  · 
    rw [depthFor]
    unfold treeDepth
    by_cases h : c ≤ 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), ih _ (by omega)]
      unfold treeDepth
      by_cases h2 : c = 2
      · subst h2; simp; decide
      · rw [if_neg (by omega)]
        rw [Nat.log2_def (c - 1), if_pos (by omega)]
        have : (c + 1) / 2 - 1 = (c - 1) / 2 := by omega
        rw [this]

theorem treeDepth_le (c : Nat) (hc : c ≤ 2 ^ 64) : treeDepth c ≤ 64 := by
  unfold treeDepth
  split
  · omega
  · have := (Nat.log2_lt (n := c - 1) (k := 64) (by omega)).mpr (by omega)
    omega

theorem le_pow_depth (c : Nat) : c ≤ 2 ^ depthFor c := by
  rw [depthFor_eq_treeDepth]
  unfold treeDepth
  split
  · simp; omega
  · have := Nat.lt_log2_self (n := c - 1)
    omega

/-! ## Splicing indices -/

/-- EthLib's `gindexConcat` on indices at least 1. -/
def cat (A R : Nat) : Nat := A * 2 ^ Nat.log2 R + (R - 2 ^ Nat.log2 R)

theorem concat_eq (A R : Nat) (hA : 1 ≤ A) (hR : 1 ≤ R) : gindexConcat A R = .ok (cat A R) := by
  unfold gindexConcat gindexDepth cat
  simp [show ¬A < 1 by omega, show ¬R < 1 by omega, bind, Except.bind, pure, Except.pure]

theorem log2_pow_add (k c : Nat) (hc : c < 2 ^ k) : Nat.log2 (2 ^ k + c) = k := by
  rw [Nat.log2_eq_iff (by have := Nat.one_le_two_pow (n := k); omega)]
  rw [Nat.pow_succ]
  omega

theorem cat_pow (A k c : Nat) (hc : c < 2 ^ k) : cat A (2 ^ k + c) = A * 2 ^ k + c := by
  unfold cat
  rw [log2_pow_add k c hc]
  omega

theorem pow_log2_split (R : Nat) (hR : 1 ≤ R) :
    R = 2 ^ Nat.log2 R + (R - 2 ^ Nat.log2 R) ∧ R - 2 ^ Nat.log2 R < 2 ^ Nat.log2 R := by
  have h1 := Nat.log2_self_le (n := R) (by omega)
  have h2 := Nat.lt_log2_self (n := R)
  rw [Nat.pow_succ] at h2
  omega

theorem cat_one (A : Nat) : cat A 1 = A := by
  unfold cat; rw [show Nat.log2 1 = 0 by decide]; simp

theorem one_cat (R : Nat) (hR : 1 ≤ R) : cat 1 R = R := by
  unfold cat
  have := pow_log2_split R hR
  omega

theorem cat_pos (A R : Nat) (hA : 1 ≤ A) : 1 ≤ cat A R := by
  unfold cat
  have := Nat.one_le_two_pow (n := Nat.log2 R)
  have := Nat.mul_le_mul hA this
  omega

theorem cat_assoc (A I R : Nat) (hI : 1 ≤ I) (hR : 1 ≤ R) : cat (cat A I) R = cat A (cat I R) := by
  obtain ⟨hi1, hi2⟩ := pow_log2_split I hI
  obtain ⟨hr1, hr2⟩ := pow_log2_split R hR
  generalize Nat.log2 I = k at hi1 hi2
  generalize Nat.log2 R = j at hr1 hr2
  generalize I - 2 ^ k = c at hi1 hi2
  generalize R - 2 ^ j = e at hr1 hr2
  subst hi1 hr1
  have hce : c * 2 ^ j + e < 2 ^ (k + j) := by
    have := Nat.mul_le_mul_right (2 ^ j) (show c + 1 ≤ 2 ^ k by omega)
    rw [Nat.pow_add, Nat.add_mul] at *
    omega
  have hIR : cat (2 ^ k + c) (2 ^ j + e) = 2 ^ (k + j) + (c * 2 ^ j + e) := by
    rw [cat_pow _ j e hr2, Nat.add_mul, Nat.pow_add]; omega
  rw [hIR, cat_pow A (k + j) _ hce, cat_pow A k c hi2, cat_pow _ j e hr2, Nat.add_mul, Nat.pow_add,
    Nat.mul_assoc]
  omega

/-! ## The u64 index and its overflow flag -/

/-- The register `x` and flag `o` track the exact index `A`, with every wrap kept. -/
def RelX (x : Nat) (o : Bool) (A : Nat) : Prop := x = A % 2 ^ 64 ∧ o = decide (2 ^ 64 ≤ A)

/-- The register `x` and flag `o` stand for the exact index `A`: either the register holds
`A` mod 2^64 and the flag says whether `A` needs 64 bits, or the flag is set and `A` needs
more than 64 bits. In the second case the register holds anything: a spine turn leaves it
unchanged once the flag is set, and the flag makes the walk refuse at its end. -/
def Rel (x : Nat) (o : Bool) (A : Nat) : Prop := RelX x o A ∨ (o = true ∧ 2 ^ 64 ≤ A)

theorem relx_shift (x : Nat) (o : Bool) (A c t : Nat) (h : RelX x o A) (hc : c < 2 ^ t) (ht : t ≤ 64) :
    RelX (if t = 0 then x else (x <<< t) % 2 ^ 64 ||| c)
      (if t = 0 then o else o || decide (x >>> (64 - t) ≠ 0)) (A * 2 ^ t + c) := by
  obtain ⟨hx, ho⟩ := h
  by_cases h0 : t = 0
  · subst h0; simp at hc; subst hc
    simp only [if_true, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    exact ⟨hx, ho⟩
  rw [if_neg h0, if_neg h0]
  have hPQ : 2 ^ 64 = 2 ^ (64 - t) * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
  generalize hP : 2 ^ (64 - t) = P at hPQ
  generalize hQ : 2 ^ t = Q at hPQ hc
  have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.one_le_two_pow
  have hQ1 : 1 ≤ Q := by rw [← hQ]; exact Nat.one_le_two_pow
  have hAP := Nat.mod_lt A (show P > 0 by omega)
  have hlow : (A % P) * Q + Q ≤ P * Q := by
    have := Nat.mul_le_mul_right Q (show A % P + 1 ≤ P by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hsplit : A * Q + c = ((A % P) * Q + c) + (A / P) * (P * Q) := by
    have := Nat.mod_add_div A P
    have h2 : A * Q = (A % P + P * (A / P)) * Q := by rw [this]
    rw [h2, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (A / P) (P * Q), Nat.mul_assoc P Q (A / P),
      Nat.mul_comm Q (A / P)]
    omega
  constructor
  · have hor := Nat.shiftLeft_add_eq_or_of_lt (i := t) (b := c) (by rw [hQ]; exact hc) (A % P)
    rw [Nat.shiftLeft_eq, hQ] at hor
    have lhs : (x <<< t) % 2 ^ 64 ||| c = (A % P) * Q + c := by
      rw [hx, hPQ, Nat.shiftLeft_eq, hQ, Nat.mul_mod_mul_right,
        Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right P Q), hor]
    have rhs : (A * Q + c) % 2 ^ 64 = (A % P) * Q + c := by
      rw [hPQ, hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [lhs, rhs]
  · rw [ho, Nat.shiftRight_eq_div_pow, hP, hPQ]
    by_cases hA : P * Q ≤ A
    · have : A ≤ A * Q := Nat.le_mul_of_pos_right A (by omega)
      simp [hA, show P * Q ≤ A * Q + c by omega]
    · have hxA : x = A := by rw [hx, hPQ, Nat.mod_eq_of_lt (by omega)]
      rw [hxA]
      simp only [hA, decide_false, Bool.false_or]
      by_cases hPA : P ≤ A
      · have := Nat.mul_le_mul_right Q hPA
        have hd : A / P ≠ 0 := by
          intro h; rw [Nat.div_eq_zero_iff] at h; omega
        simp [hd, show P * Q ≤ A * Q + c by omega]
      · have := Nat.mul_le_mul_right Q (show A + 1 ≤ P by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        have hd : A / P = 0 := Nat.div_eq_of_lt (by omega)
        simp [hd, show ¬P * Q ≤ A * Q + c by omega]

theorem relx_double (x : Nat) (o : Bool) (A : Nat) (h : RelX x o A) :
    RelX (x * 2 % 2 ^ 64) (o || decide (2 ^ 63 ≤ x)) (A * 2) := by
  have := relx_shift x o A 0 1 h (by decide) (by decide)
  simp only [show (1 : Nat) ≠ 0 by decide, if_false, Nat.pow_one, Nat.add_zero, Nat.or_zero] at this
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.shiftRight_eq_div_pow] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨h1, ?_⟩
  rw [← h2]
  congr 1
  have : x < 2 ^ 64 := by rw [h.1]; exact Nat.mod_lt _ (by decide)
  by_cases hx : 2 ^ 63 ≤ x
  · have : x / 2 ^ 63 ≠ 0 := by intro h; rw [Nat.div_eq_zero_iff] at h; omega
    simp [hx, this]
  · have : x / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
    simp [hx, this]

theorem relx_double_one (x : Nat) (o : Bool) (A : Nat) (h : RelX x o A) :
    RelX (x * 2 % 2 ^ 64 + 1) (o || decide (2 ^ 63 ≤ x)) (A * 2 + 1) := by
  obtain ⟨h1, h2⟩ := relx_double x o A h
  refine ⟨?_, ?_⟩
  · rw [h1]; omega
  · rw [h2]
    by_cases hA : 2 ^ 64 ≤ A * 2
    · rw [decide_eq_true hA, decide_eq_true (show 2 ^ 64 ≤ A * 2 + 1 by omega)]
    · rw [decide_eq_false hA, decide_eq_false (show ¬2 ^ 64 ≤ A * 2 + 1 by omega)]

/-- Once the flag stands for an index above 2^64, every later index of the walk is above 2^64. -/
theorem rel_big_shift (o : Bool) (x A c t : Nat) (h : o = true ∧ 2 ^ 64 ≤ A) :
    o = true ∧ 2 ^ 64 ≤ A * 2 ^ t + c := by
  refine ⟨h.1, ?_⟩
  have := Nat.le_mul_of_pos_right A (Nat.two_pow_pos t)
  omega

theorem rel_shift (x : Nat) (o : Bool) (A c t : Nat) (h : Rel x o A) (hc : c < 2 ^ t) (ht : t ≤ 64) :
    Rel (if t = 0 then x else (x <<< t) % 2 ^ 64 ||| c)
      (if t = 0 then o else o || decide (x >>> (64 - t) ≠ 0)) (A * 2 ^ t + c) := by
  rcases h with h | h
  · exact Or.inl (relx_shift x o A c t h hc ht)
  · right
    obtain ⟨ho, hA⟩ := h
    subst ho
    refine ⟨?_, (rel_big_shift true x A c t ⟨rfl, hA⟩).2⟩
    split <;> simp

theorem rel_double (x : Nat) (o : Bool) (A : Nat) (h : Rel x o A) :
    Rel (x * 2 % 2 ^ 64) (o || decide (2 ^ 63 ≤ x)) (A * 2) := by
  rcases h with h | ⟨ho, hA⟩
  · exact Or.inl (relx_double x o A h)
  · right
    subst ho
    refine ⟨by simp, by omega⟩

theorem rel_double_one (x : Nat) (o : Bool) (A : Nat) (h : Rel x o A) :
    Rel (x * 2 % 2 ^ 64 + 1) (o || decide (2 ^ 63 ≤ x)) (A * 2 + 1) := by
  rcases h with h | ⟨ho, hA⟩
  · exact Or.inl (relx_double_one x o A h)
  · right
    subst ho
    refine ⟨by simp, by omega⟩

end Ssz.Proofs.Reference.GindexArith
