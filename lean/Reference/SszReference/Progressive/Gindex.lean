import SszReference.Progressive.Spine
import EthLib.Serialization.Ssz.Merkle.Gindex
import Mathlib.Tactic.Ring

/-!
Reference of the spine placement in `ssz_get_generalized_index`, for a chunk `c` of a
progressive type. After the mixin bit the index is `g`; the assembly then walks the spine
(`spineWalk`) and appends `k = d / 2` one bits, one zero bit and the `d` low bits of the
remainder (`spineAppend`).

Register fact used: the chunk `c` is a 64 bit value (`c < 2^64`), and `d` is compared with
64 before `2^d` is formed.
-/
namespace Ssz.Reference

open EthLib.Serialization.Ssz

/-- The walk of label 66: `rem := c`, `d := 0`; while `d < 64` and `2^d ≤ rem`:
`rem -= 2^d`, `d += 2`. It returns `(rem, d)`. -/
def spineWalk (rem d : Nat) : Nat × Nat :=
  if d < 64 ∧ 2 ^ d ≤ rem then spineWalk (rem - 2 ^ d) (d + 2) else (rem, d)
termination_by rem
decreasing_by
  have := Nat.two_pow_pos d
  omega

/-- The index after the spine bits: from `g`, `k = d / 2` one bits, a zero bit, then the
`d` low bits of `rem`, where `(rem, d)` is the walk of chunk `c`. -/
def spineAppend (g c : Nat) : Nat :=
  let r := spineWalk c 0
  ((g * 2 ^ (r.2 / 2) + (2 ^ (r.2 / 2) - 1)) * 2) * 2 ^ r.2 + r.1

/-- The number of bits the spine adds to the index, mixin bit included, as the assembly
counts them: the mixin bit, `k` ones, a zero, `d` bits. -/
def spineAdded (c : Nat) : Nat :=
  let r := spineWalk c 0
  2 + r.2 / 2 + r.2

/-- The index after a mixin step from `g0`: the mixin bit, then the spine. -/
def spineIndex (g0 c : Nat) : Nat := spineAppend (2 * g0) c

/-- The base case of the walk: the walk stops at once. -/
theorem walk_base (s rem k : Nat) (hlt : rem + spineLo k < 2 ^ 64) (hk : k ≤ 32)
    (hstop : ¬ (2 * k < 64 ∧ 4 ^ k ≤ rem)) :
    rem < 4 ^ k ∧ spineWalk rem (2 * k) = (rem, 2 * k) ∧
      progressiveChunkGindex rem (2 * k) s = (s * 2) * 2 ^ (2 * k) + rem := by
  have hw := two_pow_two_mul k
  have hlt4 : rem < 4 ^ k := by
    refine Nat.lt_of_not_le fun hc => ?_
    have hk32 : k = 32 := by omega
    subst hk32
    have h6 : 4 ^ 32 = 2 ^ 64 := by decide
    have h7 := spineLo_spec 32
    omega
  refine ⟨hlt4, ?_, ?_⟩
  · rw [spineWalk, if_neg (fun h => hstop ⟨h.1, by rw [← hw]; exact h.2⟩)]
  · rw [progressiveChunkGindex, if_pos (by rw [hw]; exact hlt4)]

/-- The arithmetic of one step of the splice. -/
theorem step_arith (s X : Nat) (hX : 1 ≤ X) :
    (s * 2 + 1) * X + (X - 1) = s * (2 * X) + (2 * X - 1) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
  have h1 : Y + 1 - 1 = Y := by omega
  have h2 : 2 * (Y + 1) - 1 = 2 * Y + 1 := by omega
  rw [h1, h2]
  ring

/-- The walk from level `k` (depth `2k`) with `rem` left: it ends on level `k + j` with the
leaves before that level taken off, the remainder is below the width of its level, and the
index EthLib builds from there is the spliced one. -/
theorem spineWalk_chunk :
    ∀ n s rem k, rem ≤ n → rem + spineLo k < 2 ^ 64 → k ≤ 32 →
      ∃ j, spineWalk rem (2 * k) = (rem - (spineLo (k + j) - spineLo k), 2 * (k + j)) ∧
        k + j ≤ 32 ∧ spineLo (k + j) - spineLo k ≤ rem ∧
        rem - (spineLo (k + j) - spineLo k) < 4 ^ (k + j) ∧
        progressiveChunkGindex rem (2 * k) s =
          ((s * 2 ^ j + (2 ^ j - 1)) * 2) * 2 ^ (2 * (k + j)) +
            (rem - (spineLo (k + j) - spineLo k)) := by
  intro n
  induction n with
  | zero =>
    intro s rem k hn hlt hk
    have hpos := Nat.pow_pos (show 0 < 4 by omega) (n := k)
    obtain ⟨h1, h2, h3⟩ := walk_base s rem k hlt hk (by omega)
    refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h2
    · omega
    · simp
    · simpa using h1
    · simpa using h3
  | succ n ih =>
    intro s rem k hn hlt hk
    have hw : 2 ^ (2 * k) = 4 ^ k := two_pow_two_mul k
    by_cases hgo : 2 * k < 64 ∧ 4 ^ k ≤ rem
    · obtain ⟨hk64, hle⟩ := hgo
      have hsp := spineLo_succ k
      have hpos := Nat.pow_pos (show 0 < 4 by omega) (n := k)
      have hs2 : 2 * (k + 1) = 2 * k + 2 := by omega
      obtain ⟨j, h1, h2, h3, h4, h5⟩ :=
        ih (s * 2 + 1) (rem - 4 ^ k) (k + 1) (by omega) (by omega) (by omega)
      rw [hs2] at h1 h5
      have hm := spineLo_mono (show k + 1 ≤ k + 1 + j by omega)
      have e1 : k + (j + 1) = k + 1 + j := by omega
      have hX := Nat.pow_pos (show 0 < 2 by omega) (n := j)
      refine ⟨j + 1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [spineWalk, if_pos ⟨hk64, by rw [hw]; exact hle⟩, hw, h1, e1]
        refine Prod.ext ?_ ?_
        · show rem - 4 ^ k - (spineLo (k + 1 + j) - spineLo (k + 1)) = _
          omega
        · show 2 * (k + 1 + j) = 2 * (k + 1 + j)
          rfl
      · omega
      · rw [e1]; omega
      · rw [e1]; omega
      · rw [progressiveChunkGindex, if_neg (by rw [hw]; omega), hw, h5, e1]
        have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
        rw [e2, ← step_arith s (2 ^ j) hX]
        have e5 : rem - 4 ^ k - (spineLo (k + 1 + j) - spineLo (k + 1)) =
            rem - (spineLo (k + 1 + j) - spineLo k) := by omega
        rw [e5]
    · obtain ⟨h1, h2, h3⟩ := walk_base s rem k hlt hk hgo
      refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using h2
      · omega
      · simp
      · simpa using h1
      · simpa using h3

/-- The walk of chunk `c` ends on level `k ≤ 32`, with `rem = c - spineLo k < 4^k`. -/
theorem spineWalk_spec {c : Nat} (hc : c < 2 ^ 64) :
    ∃ k, k ≤ 32 ∧ spineWalk c 0 = (c - spineLo k, 2 * k) ∧ spineLo k ≤ c ∧
      c - spineLo k < 4 ^ k := by
  obtain ⟨j, h1, h2, h3, h4, _⟩ := spineWalk_chunk c 2 c 0 (Nat.le_refl _) (by rw [spineLo_zero]; omega) (by omega)
  refine ⟨j, by omega, ?_, ?_, ?_⟩
  · simpa [spineLo] using h1
  · simpa [spineLo] using h3
  · simpa [spineLo] using h4

/-- EthLib's index of chunk `c` from spine node `s` is the spliced one. -/
theorem spineAppend_eq (s c : Nat) (hc : c < 2 ^ 64) :
    spineAppend s c = progressiveChunkGindex c 0 s := by
  obtain ⟨j, h1, h2, h3, h4, h5⟩ :=
    spineWalk_chunk c s c 0 (Nat.le_refl _) (by rw [spineLo_zero]; omega) (by omega)
  have h1' : spineWalk c 0 = (c - spineLo j, 2 * j) := by simpa [spineLo] using h1
  have h5' : progressiveChunkGindex c 0 s =
      ((s * 2 ^ j + (2 ^ j - 1)) * 2) * 2 ^ (2 * j) + (c - spineLo j) := by
    simpa [spineLo] using h5
  rw [h5']
  unfold spineAppend
  rw [h1']
  have : 2 * j / 2 = j := by omega
  simp only [this]

/-- After the mixin step from the root (index 2), the spine bits give EthLib's
`progressiveChunkGindex`. -/
theorem spineAppend_two (c : Nat) (hc : c < 2 ^ 64) :
    spineAppend 2 c = progressiveChunkGindex c :=
  spineAppend_eq 2 c hc

/-- The remainder is below `2^d` for the depth the walk ends on. -/
theorem spineWalk_rem_lt {c : Nat} (hc : c < 2 ^ 64) :
    (spineWalk c 0).1 < 2 ^ (spineWalk c 0).2 ∧ (spineWalk c 0).2 ≤ 64 ∧
      (spineWalk c 0).2 % 2 = 0 := by
  obtain ⟨k, hk, h1, h2, h3⟩ := spineWalk_spec hc
  rw [h1]
  refine ⟨?_, by omega, by omega⟩
  simp only
  rw [two_pow_two_mul]
  exact h3

/-- The exact bit length of the index after the spine: the bits of `g`, then `k` ones,
a zero and `d` bits. -/
theorem spineAppend_bits {g : Nat} (hg : 1 ≤ g) {c : Nat} (hc : c < 2 ^ 64) :
    Nat.log2 (spineAppend g c) + 1 =
      Nat.log2 g + 1 + ((spineWalk c 0).2 / 2 + 1 + (spineWalk c 0).2) := by
  obtain ⟨k, hk, h1, h2, h3⟩ := spineWalk_spec hc
  unfold spineAppend
  rw [h1]
  simp only
  have e : 2 * k / 2 = k := by omega
  rw [e]
  set L := Nat.log2 g with hL
  have hgl : 2 ^ L ≤ g := Nat.log2_self_le (by omega)
  have hgu : g < 2 ^ (L + 1) := Nat.lt_log2_self
  set r := c - spineLo k with hr
  have hrl : r < 2 ^ (2 * k) := by rw [two_pow_two_mul]; exact h3
  have hk1 := Nat.two_pow_pos k
  have hd1 := Nat.two_pow_pos (2 * k)
  have hlow : 2 ^ (L + k + 1 + 2 * k) ≤ ((g * 2 ^ k + (2 ^ k - 1)) * 2) * 2 ^ (2 * k) + r := by
    have a1 : 2 ^ L * 2 ^ k ≤ g * 2 ^ k := Nat.mul_le_mul_right _ hgl
    have a2 : 2 ^ (L + k + 1 + 2 * k) = (2 ^ L * 2 ^ k) * 2 * 2 ^ (2 * k) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    rw [a2]
    have a3 : (2 ^ L * 2 ^ k) * 2 * 2 ^ (2 * k) ≤ ((g * 2 ^ k + (2 ^ k - 1)) * 2) * 2 ^ (2 * k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  have hup : ((g * 2 ^ k + (2 ^ k - 1)) * 2) * 2 ^ (2 * k) + r < 2 ^ (L + k + 1 + 2 * k + 1) := by
    have b1 : (g + 1) * 2 ^ k ≤ 2 ^ (L + 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    have b2 : g * 2 ^ k + (2 ^ k - 1) + 1 ≤ 2 ^ (L + 1 + k) := by
      have c1 : (g + 1) * 2 ^ k = g * 2 ^ k + 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.pow_add]
      omega
    have b3 : (g * 2 ^ k + (2 ^ k - 1) + 1) * 2 * 2 ^ (2 * k) ≤ 2 ^ (L + 1 + k) * 2 * 2 ^ (2 * k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b2)
    have b4 : 2 ^ (L + k + 1 + 2 * k + 1) = 2 ^ (L + 1 + k) * 2 * 2 ^ (2 * k) := by
      rw [show L + k + 1 + 2 * k + 1 = (L + 1 + k) + 1 + 2 * k by omega, Nat.pow_add, Nat.pow_add,
        Nat.pow_one]
    rw [b4]
    have : (g * 2 ^ k + (2 ^ k - 1) + 1) * 2 * 2 ^ (2 * k) =
        (g * 2 ^ k + (2 ^ k - 1)) * 2 * 2 ^ (2 * k) + 2 * 2 ^ (2 * k) := by ring
    omega
  have := (Nat.log2_eq_iff (by omega)).2 ⟨hlow, hup⟩
  omega

/-- The number of added bits the assembly counts is the growth of the bit length of the
index after a mixin step from `g0`. -/
theorem spineIndex_bits {g0 : Nat} (hg : 1 ≤ g0) {c : Nat} (hc : c < 2 ^ 64) :
    Nat.log2 (spineIndex g0 c) + 1 = (Nat.log2 g0 + 1) + spineAdded c := by
  unfold spineIndex spineAdded
  have h := spineAppend_bits (g := 2 * g0) (by omega) hc
  have h2 : Nat.log2 (2 * g0) = Nat.log2 g0 + 1 := by
    have hl : 2 ^ Nat.log2 g0 ≤ g0 := Nat.log2_self_le (by omega)
    have hu : g0 < 2 ^ (Nat.log2 g0 + 1) := Nat.lt_log2_self
    refine (Nat.log2_eq_iff (by omega)).2 ⟨?_, ?_⟩
    · rw [Nat.pow_succ]; omega
    · have e : 2 ^ (Nat.log2 g0 + 1 + 1) = 2 * 2 ^ (Nat.log2 g0 + 1) := by
        rw [Nat.pow_succ]; omega
      omega
  simp only
  omega

/-- The overflow test: the index fits 64 bits exactly when the bit count is at most 64. -/
theorem spineIndex_lt_iff {g0 : Nat} (hg : 1 ≤ g0) {c : Nat} (hc : c < 2 ^ 64) :
    spineIndex g0 c < 2 ^ 64 ↔ (Nat.log2 g0 + 1) + spineAdded c ≤ 64 := by
  have h := spineIndex_bits hg hc
  have hne : spineIndex g0 c ≠ 0 := by
    intro h0
    rw [h0] at h
    have : Nat.log2 0 = 0 := by decide
    have : 2 ≤ spineAdded c := by
      show 2 ≤ 2 + (spineWalk c 0).2 / 2 + (spineWalk c 0).2
      omega
    omega
  constructor
  · intro hl
    have := (Nat.log2_lt hne).2 hl
    omega
  · intro hl
    exact (Nat.log2_lt hne).1 (by omega)

/-- The arithmetic of the splice. -/
theorem concat_arith (g0 P' Q r : Nat) :
    g0 * (4 * (P' + 1) * Q) + (((2 * (P' + 1) + P') * 2) * Q + r - 4 * (P' + 1) * Q) =
      (((2 * g0) * (P' + 1) + P') * 2) * Q + r := by
  have : ((2 * (P' + 1) + P') * 2) * Q + r = 4 * (P' + 1) * Q + (2 * P' * Q + r) := by ring
  rw [this, Nat.add_sub_cancel_left]
  ring

/-- The index of a chunk after a step from `g0`, as EthLib's `getGeneralizedIndex` joins it:
`gindexConcat g0 (progressiveChunkGindex c)`. -/
theorem spineIndex_concat {g0 : Nat} (hg : 1 ≤ g0) {c : Nat} (hc : c < 2 ^ 64) :
    gindexConcat g0 (progressiveChunkGindex c) = .ok (spineIndex g0 c) := by
  obtain ⟨k, hk, h1, h2, h3⟩ := spineWalk_spec hc
  have hin : progressiveChunkGindex c = spineAppend 2 c := (spineAppend_two c hc).symm
  have hb := spineAppend_bits (g := 2) (by omega) hc
  have hlog : Nat.log2 (spineAppend 2 c) = 3 * k + 2 := by
    have : Nat.log2 2 = 1 := by decide
    rw [h1] at hb
    simp only at hb
    have e : 2 * k / 2 = k := by omega
    rw [e, this] at hb
    omega
  have hP := Nat.two_pow_pos k
  have hQ := Nat.two_pow_pos (2 * k)
  have hval : spineAppend 2 c =
      ((2 * 2 ^ k + (2 ^ k - 1)) * 2) * 2 ^ (2 * k) + (c - spineLo k) := by
    unfold spineAppend
    rw [h1]
    simp only
    have e : 2 * k / 2 = k := by omega
    rw [e]
  have hpos : 1 ≤ spineAppend 2 c := by
    rw [hval]
    have : 0 < ((2 * 2 ^ k + (2 ^ k - 1)) * 2) * 2 ^ (2 * k) := by
      apply Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hQ
    omega
  have hD : 2 ^ (3 * k + 2) = 4 * 2 ^ k * 2 ^ (2 * k) := by
    rw [show 3 * k + 2 = k + 2 * k + 2 by omega, Nat.pow_add, Nat.pow_add]
    ring
  rw [hin]
  simp only [gindexConcat, gindexDepth, show ¬ (g0 < 1) from by omega,
    show ¬ (spineAppend 2 c < 1) from by omega, if_false, hlog]
  show Except.ok _ = _
  congr 1
  unfold spineIndex spineAppend
  rw [h1]
  simp only
  have e : 2 * k / 2 = k := by omega
  rw [e]
  obtain ⟨P', hP'⟩ : ∃ P', 2 ^ k = P' + 1 := ⟨2 ^ k - 1, by omega⟩
  have hm : 2 ^ k - 1 = P' := by omega
  rw [hD, hm, hP']
  exact concat_arith g0 P' (2 ^ (2 * k)) (c - spineLo k)

end Ssz.Reference
