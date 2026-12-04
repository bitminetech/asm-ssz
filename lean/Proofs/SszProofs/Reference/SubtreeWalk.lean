import SszReference.Reference.SubtreeWalk
import SszProofs.Reference.SubtreeArith

/-!
The frontier loop of `ssz_subtree_root` (`Reference.subtreeWalk`) computes the
recursive tree `subtreeWith` (`subtreeWalk_eq`), whatever the work area holds at entry,
when the cap of step 2 leaves no leaf with data outside the range: the assembly caps
the leaves at 2^`depth` when `depth < 64`, so for `depth ≥ 64` the theorem asks
`count ≤ lo + 2^depth`, which every count below 2^64 meets (`subtreeWalk_eq_u64`).

Invariant of the leaf loop after `k` leaves (`Inv`): for each bit `i` of `k` that is 1,
`frontier[i]` is the root of the block of 2^`i` leaves from `lo + k / 2^(i+1) × 2^(i+1)`.
Invariant of the closing loop at `j`: `pending` is 1 exactly when `m mod 2^j ≠ 0`, and
then `h` is the root of the block of 2^`j` leaves from `lo + m / 2^j × 2^j`.
-/
namespace Ssz.Proofs.Reference.SubtreeWalk

open Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Reference.SubtreeArith

variable (leaf : Nat → ByteArray) (count : Nat)

theorem t_zero (j a : Nat) (h : count ≤ a) : subtreeWith leaf count a j = zeroSubtree j := by
  cases j <;> simp [subtreeWith, h]

theorem t_leaf (a : Nat) (h : a < count) : subtreeWith leaf count a 0 = leaf a := by
  simp [subtreeWith, show ¬count ≤ a by omega]

theorem t_succ (j a : Nat) (h : a < count) :
    subtreeWith leaf count a (j + 1) =
      hashPair (subtreeWith leaf count a j) (subtreeWith leaf count (a + 2 ^ j) j) := by
  simp [subtreeWith, show ¬count ≤ a by omega]

/-- The leaf loop invariant after `k` leaves. -/
def Inv (lo k : Nat) (F : Frontier) : Prop :=
  ∀ i, k / 2 ^ i % 2 = 1 → F i = subtreeWith leaf count (lo + k / 2 ^ (i + 1) * 2 ^ (i + 1)) i

theorem merge_spec (lo k : Nat) (F : Frontier) (hI : Inv leaf count lo k F) (hk : lo + k < count) :
    ∀ n j h, k + 1 - 2 ^ j = n → k % 2 ^ j = 2 ^ j - 1 →
      h = subtreeWith leaf count (lo + k / 2 ^ j * 2 ^ j) j →
      k / 2 ^ (mergeRun F k j h).1 % 2 = 0 ∧ k % 2 ^ (mergeRun F k j h).1 = 2 ^ (mergeRun F k j h).1 - 1 ∧
        (mergeRun F k j h).2 =
          subtreeWith leaf count (lo + k / 2 ^ (mergeRun F k j h).1 * 2 ^ (mergeRun F k j h).1)
            (mergeRun F k j h).1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro j h hn h1 hh
    rw [mergeRun]
    by_cases hb : k.testBit j
    · rw [dif_pos hb]
      have hb' : k / 2 ^ j % 2 = 1 := by rw [bit_eq] at hb; simpa using hb
      have hge := Nat.ge_two_pow_of_testBit hb
      have hp := pow_pos' j
      have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
      apply ih (k + 1 - 2 ^ (j + 1)) (by omega) (j + 1) _ rfl (low_step k j h1 hb')
      have ha := blk_le k (j + 1)
      rw [hI j hb', hh, ← blk_one k j hb', t_succ leaf count j _ (by omega), Nat.add_assoc]
    · rw [dif_neg hb]
      have hb' : k / 2 ^ j % 2 = 0 := by rw [bit_eq] at hb; simp at hb; omega
      exact ⟨hb', h1, hh⟩

theorem turn_inv (lo k : Nat) (F : Frontier) (hI : Inv leaf count lo k F) (hk : lo + k < count) :
    Inv leaf count lo (k + 1) (leafTurn leaf lo k F).1 := by
  have hs := merge_spec leaf count lo k F hI hk _ 0 (leaf (lo + k)) rfl (by simp [Nat.mod_one])
    (by simp [t_leaf leaf count _ hk])
  unfold leafTurn
  generalize mergeRun F k 0 (leaf (lo + k)) = r at hs
  obtain ⟨j0, h⟩ := r
  obtain ⟨hz, h1, hh⟩ := hs
  simp only at hz h1 hh ⊢
  intro i hi
  unfold setSlot
  by_cases hij : i = j0
  · subst hij
    rw [if_pos rfl, hh, succ_blk k i h1 hz]
  · rw [if_neg hij]
    by_cases hlt : i < j0
    · rw [succ_low k j0 i h1 hlt] at hi; cases hi
    · have hgt : j0 < i := by omega
      rw [succ_high k j0 i h1 hz hgt] at hi
      rw [hI i hi, succ_high k j0 (i + 1) h1 hz (by omega)]

theorem loop_inv (lo m : Nat) (hm : lo + m ≤ count) :
    ∀ n k F h, m - k = n → k ≤ m → Inv leaf count lo k F → Inv leaf count lo m (leafLoop leaf lo m k F h).1
  | 0, k, F, h, hn, hk, hI => by
    rw [leafLoop, if_neg (by omega)]
    rwa [show m = k by omega]
  | n + 1, k, F, h, hn, hk, hI => by
    rw [leafLoop, if_pos (by omega)]
    exact loop_inv lo m hm n (k + 1) _ _ (by omega) (by omega) (turn_inv leaf count lo k F hI (by omega))

theorem close_spec (lo m depth : Nat) (F : Frontier) (hI : Inv leaf count lo m F) (hm0 : 0 < m)
    (hmd : m ≤ 2 ^ depth) (hc : m < 2 ^ depth → lo + m = count) :
    ∀ n j pending h, depth - j = n → j ≤ depth → pending = decide (m % 2 ^ j ≠ 0) →
      (pending = true → h = subtreeWith leaf count (lo + m / 2 ^ j * 2 ^ j) j) →
      (closeRun F m depth j pending h).1 = decide (m % 2 ^ depth ≠ 0) ∧
        ((closeRun F m depth j pending h).1 = true →
          (closeRun F m depth j pending h).2 = subtreeWith leaf count (lo + m / 2 ^ depth * 2 ^ depth) depth)
  | 0, j, pending, h, hn, hj, hp, hh => by
    have hjd : j = depth := by omega
    subst hjd
    rw [closeRun, if_neg (Nat.lt_irrefl _)]
    exact ⟨hp, hh⟩
  | n + 1, j, pending, h, hn, hj, hp, hh => by
    have hjd : j < depth := by omega
    have hpj := pow_pos' j
    have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hms := mod_succ m j
    have hle := blk_le m j
    have hlt := lt_blk m j
    -- `m` is not 2^depth when a bit below `depth` is 1 or a remainder is left
    have hcount : (m / 2 ^ j % 2 = 1 ∨ m % 2 ^ j ≠ 0) → lo + m = count := by
      intro hx
      apply hc
      rcases Nat.lt_or_eq_of_le hmd with h' | h'
      · exact h'
      · exfalso
        rw [h'] at hx
        rcases hx with hx | hx
        · rw [pow_div_even depth j hjd] at hx; cases hx
        · exact hx (pow_mod_zero depth j (Nat.le_of_lt hjd))
    rw [closeRun, if_pos (by omega)]
    by_cases hb : m.testBit j
    · have hb' : m / 2 ^ j % 2 = 1 := by rw [bit_eq] at hb; simpa using hb
      have hcnt := hcount (Or.inl hb')
      have hblk := blk_one m j hb'
      have hbl1 := blk_le m (j + 1)
      rw [if_pos hb]
      cases pending with
      | true =>
        rw [if_pos rfl]
        apply close_spec lo m depth F hI hm0 hmd hc n (j + 1) true _ (by omega) (by omega)
        · exact (decide_eq_true (by rw [hms, hb']; omega)).symm
        · intro _
          rw [hI j hb', hh rfl, ← hblk, t_succ leaf count j _ (by omega), Nat.add_assoc]
      | false =>
        rw [if_neg (by decide)]
        have hm0' : m % 2 ^ j = 0 := by have := of_decide_eq_false hp.symm; omega
        apply close_spec lo m depth F hI hm0 hmd hc n (j + 1) true _ (by omega) (by omega)
        · exact (decide_eq_true (by rw [hms, hb']; omega)).symm
        · intro _
          have hfull : m / 2 ^ j * 2 ^ j = m := by
            have := Nat.div_add_mod m (2 ^ j); rw [Nat.mul_comm] at this; omega
          rw [hI j hb', t_succ leaf count j _ (by omega),
            t_zero leaf count j (lo + m / 2 ^ (j + 1) * 2 ^ (j + 1) + 2 ^ j) (by omega)]
    · have hb' : m / 2 ^ j % 2 = 0 := by rw [bit_eq] at hb; simp at hb; omega
      have hblk := blk_zero m j hb'
      rw [if_neg hb]
      cases pending with
      | true =>
        rw [if_pos rfl]
        have hm1 : m % 2 ^ j ≠ 0 := of_decide_eq_true hp.symm
        have hcnt := hcount (Or.inr hm1)
        apply close_spec lo m depth F hI hm0 hmd hc n (j + 1) true _ (by omega) (by omega)
        · exact (decide_eq_true (by rw [hms, hb']; omega)).symm
        · intro _
          have hlt' : m / 2 ^ j * 2 ^ j < m := by
            have := Nat.div_add_mod m (2 ^ j); rw [Nat.mul_comm] at this; omega
          rw [hh rfl, t_succ leaf count j _ (by omega), hblk,
            t_zero leaf count j (lo + m / 2 ^ j * 2 ^ j + 2 ^ j) (by omega)]
      | false =>
        rw [if_neg (by decide)]
        apply close_spec lo m depth F hI hm0 hmd hc n (j + 1) false h (by omega) (by omega)
        · have := of_decide_eq_false hp.symm
          exact (decide_eq_false (by rw [hms, hb']; omega)).symm
        · intro h'; cases h'

/-- The frontier loop computes the recursive tree, whatever the work area holds. -/
theorem subtreeWalk_eq (lo depth : Nat) (F0 : Frontier) (h0 : ByteArray)
    (hcap : 64 ≤ depth → count ≤ lo + 2 ^ depth) :
    subtreeWalk leaf count lo depth F0 h0 = subtreeWith leaf count lo depth := by
  unfold subtreeWalk
  by_cases hlo : count ≤ lo
  · rw [if_pos hlo, t_zero leaf count depth lo hlo]
  rw [if_neg hlo]
  dsimp only
  have hpd := pow_pos' depth
  generalize hm : subtreeLeaves count lo depth = m
  have hmb : 0 < m ∧ m ≤ 2 ^ depth ∧ lo + m ≤ count ∧ (m < 2 ^ depth → lo + m = count) := by
    rw [← hm]; unfold subtreeLeaves
    split
    · omega
    · have := hcap (by omega); omega
  obtain ⟨hm0, hmd, hmc, hc⟩ := hmb
  have hI := loop_inv leaf count lo m hmc _ 0 F0 h0 rfl (by omega) (fun i hi => by simp at hi)
  generalize leafLoop leaf lo m 0 F0 h0 = r at hI
  obtain ⟨F, h⟩ := r
  change Inv leaf count lo m F at hI
  have hcl := close_spec leaf count lo m depth F hI hm0 hmd hc _ 0 false h rfl (by omega) (by simp [Nat.mod_one])
    (fun h' => by cases h')
  generalize closeRun F m depth 0 false h = c at hcl
  obtain ⟨pending, h'⟩ := c
  obtain ⟨hp, hh⟩ := hcl
  simp only at hp hh ⊢
  cases pending with
  | true =>
    rw [if_pos rfl, hh rfl]
    have : m / 2 ^ depth = 0 := by
      apply Nat.div_eq_of_lt
      rcases Nat.lt_or_eq_of_le hmd with h1 | h1
      · exact h1
      · rw [h1, Nat.mod_self] at hp; exact absurd hp (by decide)
    rw [this, Nat.zero_mul, Nat.add_zero]
  | false =>
    rw [if_neg (by decide)]
    have hmeq : m = 2 ^ depth := by
      have hp' := of_decide_eq_false hp.symm
      have := Nat.div_add_mod m (2 ^ depth)
      have h2 : m / 2 ^ depth ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hpd]; omega
      have h3 : 0 < m / 2 ^ depth := Nat.div_pos (by
        rcases Nat.lt_or_eq_of_le hmd with h1 | h1
        · exfalso; rw [Nat.mod_eq_of_lt h1] at hp'; omega
        · omega) hpd
      have h4 : m / 2 ^ depth = 1 := by omega
      rw [h4] at this; omega
    have hbit : m / 2 ^ depth % 2 = 1 := by rw [hmeq, Nat.div_self hpd]
    rw [hI depth hbit, hmeq, show 2 ^ depth / 2 ^ (depth + 1) = 0 from Nat.div_eq_of_lt (by
      rw [Nat.pow_succ]; omega), Nat.zero_mul, Nat.add_zero]

/-- With a count below 2^64, as a `Level` field is, the frontier loop computes the
recursive tree with no side condition. -/
theorem subtreeWalk_eq_u64 (lo depth : Nat) (F0 : Frontier) (h0 : ByteArray) (hc : count < 2 ^ 64) :
    subtreeWalk leaf count lo depth F0 h0 = subtreeWith leaf count lo depth := by
  apply subtreeWalk_eq leaf count lo depth F0 h0
  intro h
  have : 2 ^ 64 ≤ 2 ^ depth := Nat.pow_le_pow_right (by decide) h
  omega

end Ssz.Proofs.Reference.SubtreeWalk
