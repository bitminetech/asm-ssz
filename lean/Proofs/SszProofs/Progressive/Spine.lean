import SszReference.Progressive.Spine
import Mathlib.Tactic.Ring
import SszProofs.Reference.ZeroTableRec

/-!
Bridge of the progressive spine to EthLib: `spineWith` is EthLib's `progressiveRoot` over
the chunks `leaf 0 .. leaf (count - 1)`, with EthLib's zero node and `combine` (the node
hash, equal to `hashPair`), and the two loops of `ssz_progressive_root` compute it.
-/
namespace Ssz.Proofs.Progressive

open Ssz.Reference EthLib.Serialization.Ssz

/-- The perfect tree root over leaves `g lo ..`, hashing with `combine`. -/
def T (g : Nat → ByteArray) : Nat → Nat → ByteArray
  | 0, lo => g lo
  | d + 1, lo => combine (T g d lo) (T g d (lo + 2 ^ d))

/-- EthLib's node recursion from leaf block `j` is `T` from leaf `j * 2^d`. -/
theorem node_go_eq_T (g : Nat → ByteArray) :
    ∀ d j, EthLib.Cryptography.Merkle.node.go (m := Id) (fun _ => combine) g d j = T g d (j * 2 ^ d) := by
  intro d
  induction d with
  | zero => intro j; simp [EthLib.Cryptography.Merkle.node.go, T]
  | succ d ih =>
    intro j
    simp only [EthLib.Cryptography.Merkle.node.go, T]
    show combine _ _ = _
    rw [ih, ih]
    have e1 : 2 * j * 2 ^ d = j * 2 ^ (d + 1) := by rw [Nat.pow_succ]; ring
    have e2 : (2 * j + 1) * 2 ^ d = j * 2 ^ (d + 1) + 2 ^ d := by rw [Nat.pow_succ]; ring
    rw [e1, e2]

/-- EthLib's `subtreeRoot` is `T` from leaf 0. -/
theorem subtreeRoot_eq_T (g : Nat → ByteArray) (d : Nat) :
    EthLib.Serialization.Ssz.subtreeRoot combine d g = T g d 0 := by
  unfold EthLib.Serialization.Ssz.subtreeRoot EthLib.Cryptography.Merkle.root EthLib.Cryptography.Merkle.node
  have := node_go_eq_T g d 0
  rw [Nat.zero_mul] at this
  exact this

/-- `T` reads only the leaves it covers. -/
theorem T_congr (g g' : Nat → ByteArray) :
    ∀ d lo, (∀ i, i < 2 ^ d → g (lo + i) = g' (lo + i)) → T g d lo = T g' d lo := by
  intro d
  induction d with
  | zero => intro lo h; simpa [T] using h 0 (by simp)
  | succ d ih =>
    intro lo h
    simp only [T]
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    rw [ih lo (fun i hi => h i (by omega)),
      ih (lo + 2 ^ d) (fun i hi => by
        have := h (2 ^ d + i) (by omega)
        rwa [show lo + (2 ^ d + i) = lo + 2 ^ d + i by omega] at this)]

/-- Shifting the leaf function shifts the start. -/
theorem T_shift (g : Nat → ByteArray) (s : Nat) :
    ∀ d i, T (fun j => g (s + j)) d i = T g d (s + i) := by
  intro d
  induction d with
  | zero => intro i; simp [T]
  | succ d ih =>
    intro i
    simp only [T]
    rw [ih, ih, show s + (i + 2 ^ d) = s + i + 2 ^ d by omega]

/-- EthLib's depth of a power of four. -/
theorem depthFor_four_pow (k : Nat) : depthFor (4 ^ k) = 2 * k := by
  apply Nat.le_antisymm
  · apply depthFor_le_of_le_two_pow
    rw [← Ssz.Reference.two_pow_two_mul]
  · have h := le_two_pow_depthFor (4 ^ k)
    have h2 : 2 ^ (2 * k) ≤ 2 ^ depthFor (4 ^ k) := by
      rw [Ssz.Reference.two_pow_two_mul]; exact h
    exact (Nat.pow_le_pow_iff_right (show 1 < 2 by omega)).1 h2

/-- The leaves of `subtreeWith`: `leaf` below `count`, the zero chunk after. -/
def G (leaf : Nat → ByteArray) (count : Nat) (j : Nat) : ByteArray :=
  if j < count then leaf j else zeroChunk

/-- A subtree wholly past the data is the zero subtree. -/
theorem subtreeWith_zero_of_le (leaf : Nat → ByteArray) {count lo : Nat} (h : count ≤ lo)
    (d : Nat) : subtreeWith leaf count lo d = zeroSubtree d := by
  cases d <;> simp [subtreeWith, h]

/-- `subtreeWith` is the tree over zero padded leaves. -/
theorem subtreeWith_eq_T (leaf : Nat → ByteArray) (count : Nat) :
    ∀ d lo, subtreeWith leaf count lo d = T (G leaf count) d lo := by
  intro d
  induction d with
  | zero =>
    intro lo
    show (if count ≤ lo then zeroSubtree 0 else leaf lo) = G leaf count lo
    by_cases h : count ≤ lo
    · have h' : ¬ lo < count := by omega
      simp [h, h', G, Ssz.Proofs.Reference.ZeroTable.zeroSubtree_zero]
    · have h' : lo < count := by omega
      simp [h, h', G]
  | succ d ih =>
    intro lo
    have hp := Nat.two_pow_pos d
    by_cases h : count ≤ lo
    · have h1 : subtreeWith leaf count lo d = zeroSubtree d := subtreeWith_zero_of_le leaf h d
      have h2 : subtreeWith leaf count (lo + 2 ^ d) d = zeroSubtree d :=
        subtreeWith_zero_of_le leaf (by omega) d
      have e : subtreeWith leaf count lo (d + 1) = zeroSubtree (d + 1) := by
        simp [subtreeWith, h]
      rw [e, T, ← ih lo, ← ih (lo + 2 ^ d), h1, h2, Ssz.Proofs.Reference.ZeroTable.zeroSubtree_succ]
    · rw [subtreeWith, if_neg h, T, ih, ih]
      rfl

/-- The unfolding of EthLib's progressive root, one level. -/
theorem progressiveRoot_unfold (chunks : List ByteArray) (level : Nat) :
    progressiveRoot combine zeroChunk chunks level =
      if chunks.isEmpty then zeroChunk
      else combine (EthLib.Serialization.Ssz.subtreeRoot combine (depthFor (4 ^ level))
                (padded zeroChunk (chunks.take (4 ^ level)).toArray))
              (progressiveRoot combine zeroChunk (chunks.drop (4 ^ level)) (level + 1)) := by
  have hcons : ∀ (x : ByteArray) (xs : List ByteArray),
      spine combine zeroChunk (x :: xs) = combine x (spine combine zeroChunk xs) := by
    intro x xs
    simp [spine, spineM, List.foldrM_cons]
    rfl
  by_cases h : chunks.isEmpty
  · rw [if_pos h]
    have : chunks = [] := by simpa using h
    subst this
    simp [progressiveRoot, progressiveWindows, spine, spineM]
    try rfl
  · rw [if_neg h, progressiveRoot, progressiveWindows, if_neg h, List.map_cons, hcons]
    try rfl

/-- A level subtree of EthLib's progressive windows is `subtreeWith` at the level. -/
theorem window_subtree (leaf : Nat → ByteArray) (count k : Nat) :
    EthLib.Serialization.Ssz.subtreeRoot combine (depthFor (4 ^ k))
        (padded zeroChunk
          ((((List.range count).map leaf).drop (spineLo k)).take (4 ^ k)).toArray) =
      subtreeWith leaf count (spineLo k) (2 * k) := by
  rw [depthFor_four_pow, subtreeRoot_eq_T, subtreeWith_eq_T]
  have hw : 2 ^ (2 * k) = 4 ^ k := Ssz.Reference.two_pow_two_mul k
  have h1 := T_congr
    (padded zeroChunk
      ((((List.range count).map leaf).drop (spineLo k)).take (4 ^ k)).toArray)
    (fun j => G leaf count (spineLo k + j)) (2 * k) 0 (by
      intro i hi
      rw [hw] at hi
      simp only [padded, G, Nat.zero_add]
      simp [List.getElem?_take, List.getElem?_drop, List.getElem?_map, List.getElem?_range, hi]
      by_cases h : spineLo k + i < count
      · simp [h]
      · simp [h])
  rw [h1, T_shift (G leaf count) (spineLo k) (2 * k) 0]
  rfl

/-- The recursive spine from level `k` is EthLib's `progressiveRoot` from level `k` over the
chunks from leaf `spineLo k`. -/
theorem spineWith_eq_progressiveRoot (leaf : Nat → ByteArray) (count : Nat) :
    ∀ n k, count - spineLo k ≤ n →
      spineWith leaf count (spineLo k) (2 * k) =
        progressiveRoot combine zeroChunk
          (((List.range count).map leaf).drop (spineLo k)) k := by
  intro n
  induction n with
  | zero =>
    intro k hn
    rw [spineWith_of_le leaf _ (by omega), progressiveRoot_unfold]
    have : (((List.range count).map leaf).drop (spineLo k)).isEmpty = true := by
      simp [List.isEmpty_iff_length_eq_zero]
      omega
    rw [if_pos this]
    rfl
  | succ n ih =>
    intro k hn
    by_cases hle : count ≤ spineLo k
    · rw [spineWith_of_le leaf _ hle, progressiveRoot_unfold]
      have : (((List.range count).map leaf).drop (spineLo k)).isEmpty = true := by
        simp [List.isEmpty_iff_length_eq_zero]
        omega
      rw [if_pos this]
      rfl
    · rw [spineWith_of_lt leaf _ (by omega), progressiveRoot_unfold]
      have : (((List.range count).map leaf).drop (spineLo k)).isEmpty = false := by
        simp [List.isEmpty_iff_length_eq_zero]
        omega
      rw [if_neg (by simp [this]), window_subtree]
      have e1 : spineLo k + 2 ^ (2 * k) = spineLo (k + 1) := by
        rw [Ssz.Reference.two_pow_two_mul, spineLo_succ]
      have e2 : 2 * k + 2 = 2 * (k + 1) := by omega
      have e3 : ((((List.range count).map leaf).drop (spineLo k)).drop (4 ^ k)) =
          ((List.range count).map leaf).drop (spineLo (k + 1)) := by
        rw [List.drop_drop, spineLo_succ, Nat.add_comm]
      rw [e1, e2, e3, ih (k + 1) (by rw [spineLo_succ] at *; have := Nat.pow_pos (show 0 < 4 by omega) (n := k); omega)]
      rfl

/-- EthLib's `progressiveRoot` over the chunks `leaf 0 .. leaf (count - 1)` is the spine. -/
theorem spineWith_zero_eq_progressiveRoot (leaf : Nat → ByteArray) (count : Nat) :
    spineWith leaf count 0 0 =
      progressiveRoot combine zeroChunk ((List.range count).map leaf) := by
  have h := spineWith_eq_progressiveRoot leaf count count 0 (by omega)
  simpa [spineLo] using h

/-- The whole of `ssz_progressive_root` for a range that names spine level `k` is EthLib's
`progressiveRoot` from that level over the chunks from leaf `spineLo k`. -/
theorem progressiveRootWith_eq_ethlib (leaf : Nat → ByteArray) {count : Nat}
    (hc : count < 2 ^ 64) (k : Nat) :
    progressiveRootWith leaf count (spineLo k) (2 * k) =
      progressiveRoot combine zeroChunk
        (((List.range count).map leaf).drop (spineLo k)) k := by
  rw [progressiveRootWith_eq leaf hc k]
  exact spineWith_eq_progressiveRoot leaf count count k (by omega)

/-- From the start: range `(0, 0)`. -/
theorem progressiveRootWith_zero_eq_ethlib (leaf : Nat → ByteArray) {count : Nat}
    (hc : count < 2 ^ 64) :
    progressiveRootWith leaf count 0 0 =
      progressiveRoot combine zeroChunk ((List.range count).map leaf) := by
  have h := progressiveRootWith_eq_ethlib leaf hc 0
  simpa [spineLo] using h

end Ssz.Proofs.Progressive
