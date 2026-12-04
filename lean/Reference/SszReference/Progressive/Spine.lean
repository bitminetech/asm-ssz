import SszReference.Reference.SubtreeWith

/-!
Reference of the spine of a progressive tree, as `ssz_progressive_root` walks it.

Spine level `k` holds `4^k` leaves from leaf `spineLo k = (4^k - 1) / 3`, in a perfect
subtree of depth `2k`. `spineWith` is the recursive definition. `spineLast` and
`spineFold` are the two loops of the assembly: find the last level with data, then hash
back to the first level with the zero node on the right.

Register facts used: `count` is a 64 bit value (`count < 2^64`), and `d` is compared with
64 before `2^d` is formed.
-/
namespace Ssz.Reference

open EthLib.Serialization.Ssz

/-- The 32 zero bytes that end a spine. -/
def zeroNode : ByteArray := ⟨Array.replicate 32 0⟩

/-- The zero node is EthLib's zero chunk. -/
theorem zeroNode_eq_zeroChunk : zeroNode = zeroChunk := rfl

/-- The first leaf of spine level `k`. -/
def spineLo (k : Nat) : Nat := (4 ^ k - 1) / 3

/-- The defining fact of `spineLo`. -/
theorem spineLo_spec (k : Nat) : 3 * spineLo k + 1 = 4 ^ k := by
  induction k with
  | zero => simp [spineLo]
  | succ k ih =>
    have h : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; omega
    have hp : 0 < 4 ^ k := Nat.pow_pos (by omega)
    unfold spineLo at *
    omega

/-- Level 0 starts at leaf 0. -/
theorem spineLo_zero : spineLo 0 = 0 := by simp [spineLo]

/-- Level `k + 1` starts after the `4^k` leaves of level `k`. -/
theorem spineLo_succ (k : Nat) : spineLo (k + 1) = spineLo k + 4 ^ k := by
  have h1 := spineLo_spec k
  have h2 := spineLo_spec (k + 1)
  have h : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; omega
  omega

/-- The width of a level in terms of its depth. -/
theorem two_pow_two_mul (k : Nat) : 2 ^ (2 * k) = 4 ^ k := by
  rw [Nat.pow_mul]

/-- Levels start further right as `k` grows. -/
theorem spineLo_mono {j k : Nat} (h : j ≤ k) : spineLo j ≤ spineLo k := by
  have h1 := spineLo_spec j
  have h2 := spineLo_spec k
  have := Nat.pow_le_pow_right (show 0 < 4 by omega) h
  omega

/-- A level number is below the first level that starts at or after the leaf count. -/
theorem spineLo_lt {j k : Nat} (h : spineLo j < spineLo k) : j < k := by
  refine Nat.lt_of_not_le fun hc => ?_
  have := spineLo_mono hc
  omega

/-- The spine from the level that starts at leaf `lo` and has depth `d`: the zero node
when `lo` is at or after `count`, else the hash of the level subtree (left) and the rest
of the spine (right). -/
def spineWith (leaf : Nat → ByteArray) (count lo d : Nat) : ByteArray :=
  if count ≤ lo then zeroNode
  else hashPair (subtreeWith leaf count lo d) (spineWith leaf count (lo + 2 ^ d) (d + 2))
termination_by count - lo
decreasing_by
  have := Nat.two_pow_pos d
  omega

/-- One unfolding of `spineWith` when there is data. -/
theorem spineWith_of_lt (leaf : Nat → ByteArray) {count lo : Nat} (d : Nat) (h : lo < count) :
    spineWith leaf count lo d =
      hashPair (subtreeWith leaf count lo d) (spineWith leaf count (lo + 2 ^ d) (d + 2)) := by
  rw [spineWith, if_neg (by omega)]

/-- With no data the spine is the zero node. -/
theorem spineWith_of_le (leaf : Nat → ByteArray) {count lo : Nat} (d : Nat) (h : count ≤ lo) :
    spineWith leaf count lo d = zeroNode := by
  rw [spineWith, if_pos h]

/-- The first loop of `ssz_progressive_root`: while `d < 64` and `2^d < count - lo`,
`lo += 2^d` and `d += 2`. It returns the final `(lo, d)`. -/
def spineLast (count lo d : Nat) : Nat × Nat :=
  if h : d < 64 ∧ 2 ^ d < count - lo then spineLast count (lo + 2 ^ d) (d + 2) else (lo, d)
termination_by count - lo
decreasing_by
  have := Nat.two_pow_pos d
  have := h.2
  omega

/-- The second loop: hash the subtree of the level `(lo, d)` with `acc` on the right; stop
when `d` is the first depth `d0`, else `d -= 2` and `lo -= 2^d`. The test is written
`d ≤ d0`; `fold_stop_iff` shows it is the assembly's `d = d0` while `d0 ≤ d`. -/
def spineFold (leaf : Nat → ByteArray) (count d0 lo d : Nat) (acc : ByteArray) : ByteArray :=
  let acc' := hashPair (subtreeWith leaf count lo d) acc
  if d ≤ d0 then acc' else spineFold leaf count d0 (lo - 2 ^ (d - 2)) (d - 2) acc'
termination_by d
decreasing_by
  omega

/-- The whole of `ssz_progressive_root` after its arguments are read: the range is
`(lo0, d0)`. -/
def progressiveRootWith (leaf : Nat → ByteArray) (count lo0 d0 : Nat) : ByteArray :=
  if count ≤ lo0 then zeroNode
  else
    let r := spineLast count lo0 d0
    spineFold leaf count d0 r.1 r.2 zeroNode

/-! ### Facts of the first loop -/

/-- The state invariant of the first loop: level `m`, with data. -/
def SearchInv (count lo d m : Nat) : Prop := d = 2 * m ∧ lo = spineLo m ∧ lo < count

/-- The loop test as the assembly sees it: no 64 bit wrap, in the guard `d < 64` first. -/
def SearchGo (count lo d : Nat) : Prop := d < 64 ∧ 2 ^ d < count - lo

/-- A step keeps the invariant, with the next level. -/
theorem search_step_inv {count lo d m : Nat} (hi : SearchInv count lo d m)
    (hg : SearchGo count lo d) : SearchInv count (lo + 2 ^ d) (d + 2) (m + 1) := by
  obtain ⟨hd, hlo, hlt⟩ := hi
  obtain ⟨_, hg2⟩ := hg
  refine ⟨by omega, ?_, by omega⟩
  rw [spineLo_succ, ← hlo, hd, two_pow_two_mul]

/-- A step does not wrap: `lo + 2^d` stays below `count`, and `d + 2 ≤ 64`. -/
theorem search_step_nowrap {count lo d : Nat} (hc : count < 2 ^ 64) (hev : d % 2 = 0)
    (hg : SearchGo count lo d) :
    lo + 2 ^ d < count ∧ lo + 2 ^ d < 2 ^ 64 ∧ d + 2 ≤ 64 ∧ 2 ^ d < 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := hg
  have := Nat.two_pow_pos d
  refine ⟨by omega, by omega, by omega, ?_⟩
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- The variant of the first loop: `count - lo` falls by `2^d`, which is positive. -/
theorem search_variant {count lo d : Nat} (hg : SearchGo count lo d) :
    count - (lo + 2 ^ d) < count - lo := by
  have := Nat.two_pow_pos d
  obtain ⟨_, h2⟩ := hg
  omega

/-- The depth is a second variant: `64 - d` falls by 2 while the loop runs. -/
theorem search_variant_depth {d : Nat} (h : d < 64) : 64 - (d + 2) < 64 - d := by omega

/-- On exit, the level has data, `d ≤ 64`, and either `d = 64` or `count - lo ≤ 2^d`. -/
theorem search_exit {count lo d m : Nat} (hi : SearchInv count lo d m) (hd : d ≤ 64)
    (hx : ¬ SearchGo count lo d) :
    d ≤ 64 ∧ (d = 64 ∨ count - lo ≤ 2 ^ d) := by
  unfold SearchGo at hx
  omega

/-- The depth bound of the loop: `d ≤ 64` is kept (a step starts below 64 and adds 2). -/
theorem search_depth_le {d : Nat} (hd : d ≤ 64) (hg : d < 64) : d + 2 ≤ 66 := by omega

/-- A level with data has `m ≤ 32` when `count` is below `2^64`: `spineLo 33 ≥ 2^64`. -/
theorem level_le_32 {m count : Nat} (hc : count < 2 ^ 64) (h : spineLo m < count) : m ≤ 32 := by
  refine Nat.le_of_not_lt fun hm => ?_
  have h1 := spineLo_mono (show 33 ≤ m by omega)
  have h2 := spineLo_spec 33
  have h3 : 4 ^ 33 = 2 ^ 66 := by decide
  have h4 : 2 ^ 66 = 4 * 2 ^ 64 := by decide
  omega

/-- The first loop ends on the last level with data. -/
theorem spineLast_spec (count : Nat) (hc : count < 2 ^ 64) :
    ∀ n lo d m, count - lo ≤ n → SearchInv count lo d m →
      ∃ m', m ≤ m' ∧ m' ≤ 32 ∧ spineLast count lo d = (spineLo m', 2 * m') ∧
        spineLo m' < count ∧ count ≤ spineLo (m' + 1) := by
  intro n
  induction n with
  | zero =>
    intro lo d m hn hi
    obtain ⟨_, _, hlt⟩ := hi
    omega
  | succ n ih =>
    intro lo d m hn hi
    by_cases hg : SearchGo count lo d
    · have hi' := search_step_inv hi hg
      have hv := search_variant hg
      obtain ⟨m', h1, h2, h3, h4, h5⟩ := ih (lo + 2 ^ d) (d + 2) (m + 1) (by omega) hi'
      refine ⟨m', by omega, h2, ?_, h4, h5⟩
      have hg' : d < 64 ∧ 2 ^ d < count - lo := hg
      rw [spineLast, dif_pos hg']
      exact h3
    · obtain ⟨hd, hlo, hlt⟩ := hi
      have h32 := level_le_32 hc (hlo ▸ hlt)
      refine ⟨m, Nat.le_refl _, h32, ?_, hlo ▸ hlt, ?_⟩
      · have hg' : ¬ (d < 64 ∧ 2 ^ d < count - lo) := hg
        rw [spineLast, dif_neg hg', hd, hlo]
      · rw [spineLo_succ, ← hlo]
        unfold SearchGo at hg
        rw [hd, two_pow_two_mul] at hg
        by_cases h64 : 2 * m < 64
        · have : ¬ (4 ^ m < count - lo) := fun h => hg ⟨h64, h⟩
          omega
        · have : m = 32 := by omega
          subst this
          have h2 := spineLo_spec 33
          have h3 : 4 ^ 33 = 2 ^ 66 := by decide
          have h4 : 2 ^ 66 = 4 * 2 ^ 64 := by decide
          have h5 := spineLo_spec 32
          have h6 : 4 ^ 32 = 2 ^ 64 := by decide
          omega

/-! ### Facts of the second loop -/

/-- The state invariant of the second loop at level `m`, `m` not below the first level `k`:
the accumulator is the spine from level `m + 1`. -/
def FoldInv (leaf : Nat → ByteArray) (count lo d m : Nat) (acc : ByteArray) : Prop :=
  d = 2 * m ∧ lo = spineLo m ∧ lo < count ∧
    acc = spineWith leaf count (spineLo (m + 1)) (2 * (m + 1))

/-- While the loop runs, `d0 ≤ d`, so the test `d = d0` of the assembly is `d ≤ d0`. -/
theorem fold_stop_iff {d d0 : Nat} (h : d0 ≤ d) : d = d0 ↔ d ≤ d0 := by omega

/-- A step down: `d - 2` is exact (no wrap) when `d0 < d`, `d0` even, `d` even. -/
theorem fold_step_nowrap {d d0 : Nat} (h : d0 < d) (hd : d % 2 = 0) (hd0 : d0 % 2 = 0) :
    2 ≤ d ∧ d0 ≤ d - 2 ∧ (d - 2) % 2 = 0 := by omega

/-- A step down at level `m + 1` gives level `m`: `lo - 2^(d-2)` does not wrap and is
`spineLo m`. -/
theorem fold_step_lo {m : Nat} :
    spineLo (m + 1) - 2 ^ (2 * (m + 1) - 2) = spineLo m := by
  have : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [this, two_pow_two_mul, spineLo_succ]
  omega

/-- The step down does not wrap in the shift: `d - 2 < 64` when `d ≤ 64`. -/
theorem fold_step_shift {d : Nat} (hd : d ≤ 64) (h2 : 2 ≤ d) : d - 2 < 64 := by omega

/-- The invariant starts true: the zero node is the spine after the last level. -/
theorem fold_init (leaf : Nat → ByteArray) {count m : Nat} (hlt : spineLo m < count)
    (hle : count ≤ spineLo (m + 1)) : FoldInv leaf count (spineLo m) (2 * m) m zeroNode := by
  refine ⟨rfl, rfl, hlt, ?_⟩
  rw [spineWith_of_le leaf _ hle]

/-- One step of the fold keeps the invariant at the level below. -/
theorem fold_step_inv (leaf : Nat → ByteArray) {count lo d m : Nat} {acc : ByteArray}
    (hi : FoldInv leaf count lo d m acc) (hm : 0 < m) :
    FoldInv leaf count (lo - 2 ^ (d - 2)) (d - 2) (m - 1)
      (hashPair (subtreeWith leaf count lo d) acc) := by
  obtain ⟨hd, hlo, hlt, hacc⟩ := hi
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : j + 1 - 1 = j := by omega
  have hd2 : d - 2 = 2 * j := by omega
  have hl : lo = spineLo (j + 1) := hlo
  have hdd : d = 2 * (j + 1) := hd
  have hpos : 0 < 4 ^ j := Nat.pow_pos (by omega)
  have hlo' : lo - 2 ^ (d - 2) = spineLo j := by
    rw [hd2, two_pow_two_mul, hl, spineLo_succ]; omega
  refine ⟨by rw [hj]; omega, by rw [hj]; exact hlo', ?_, ?_⟩
  · rw [hlo', hl, spineLo_succ] at *
    omega
  · rw [hj, spineWith_of_lt (count := count) (lo := spineLo (j + 1)) leaf (2 * (j + 1)) (by omega)]
    rw [hacc, ← hl, ← hdd]
    congr 2
    · rw [hl, hdd, two_pow_two_mul, ← spineLo_succ]
    · omega

/-- The accumulator after one fold step is the spine from the level. -/
theorem fold_acc_next (leaf : Nat → ByteArray) {count lo d m : Nat} {acc : ByteArray}
    (hi : FoldInv leaf count lo d m acc) :
    hashPair (subtreeWith leaf count lo d) acc = spineWith leaf count lo d := by
  obtain ⟨hd, hlo, hlt, hacc⟩ := hi
  rw [spineWith_of_lt leaf d hlt, hacc]
  have e1 : lo + 2 ^ d = spineLo (m + 1) := by
    rw [hd, hlo, two_pow_two_mul, spineLo_succ]
  have e2 : d + 2 = 2 * (m + 1) := by omega
  rw [e1, e2]

/-- The second loop, run from level `m` down to level `k`, returns the spine from level `k`. -/
theorem spineFold_correct (leaf : Nat → ByteArray) (count k : Nat) :
    ∀ n m lo d acc, k + n = m → FoldInv leaf count lo d m acc →
      spineFold leaf count (2 * k) lo d acc = spineWith leaf count (spineLo k) (2 * k) := by
  intro n
  induction n with
  | zero =>
    intro m lo d acc hm hi
    have hmk : m = k := by omega
    subst hmk
    have hd := hi.1
    have hlo := hi.2.1
    rw [spineFold]
    rw [if_pos (by omega), fold_acc_next leaf hi, hd, hlo]
  | succ n ih =>
    intro m lo d acc hm hi
    have hd := hi.1
    have hstep := fold_step_inv leaf hi (by omega)
    rw [spineFold]
    rw [if_neg (by omega)]
    exact ih (m - 1) _ _ _ (by omega) hstep

/-- `ssz_progressive_root` as a whole is the recursive spine, for a range that names a spine
level `k` and a leaf count below `2^64`. -/
theorem progressiveRootWith_eq (leaf : Nat → ByteArray) {count : Nat} (hc : count < 2 ^ 64)
    (k : Nat) : progressiveRootWith leaf count (spineLo k) (2 * k) =
      spineWith leaf count (spineLo k) (2 * k) := by
  unfold progressiveRootWith
  by_cases hle : count ≤ spineLo k
  · rw [if_pos hle, spineWith_of_le leaf _ hle]
  · rw [if_neg hle]
    dsimp only
    obtain ⟨m', h1, h2, h3, h4, h5⟩ :=
      spineLast_spec count hc (count - spineLo k) (spineLo k) (2 * k) k (Nat.le_refl _)
        ⟨rfl, rfl, by omega⟩
    rw [h3]
    exact spineFold_correct leaf count k (m' - k) m' _ _ _ (by omega) (fold_init leaf h4 h5)

end Ssz.Reference
