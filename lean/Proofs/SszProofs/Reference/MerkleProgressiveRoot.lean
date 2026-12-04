import SszProofs.Reference.Composition
import SszProofs.Progressive.Spine

/-!
EthLib's progressive root in terms of the math layer: `merkleizeProgressiveUnchecked` of a
chunk array is `spineWith` over any leaf function that reads the chunks. Only EthLib and the
math layer are used here.
-/
namespace Ssz.Proofs.Reference.MerkleProgressiveRoot

open Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Progressive

/-- A tree whose leaves are all zero chunks is the zero subtree. -/
theorem T_zero (g : Nat → ByteArray) :
    ∀ d lo, (∀ i, i < 2 ^ d → g (lo + i) = zeroChunk) → T g d lo = zeroSubtree d
  | 0, lo, h => by
    simpa [T, Ssz.Proofs.Reference.ZeroTable.zeroSubtree_zero] using h 0 (by simp)
  | d + 1, lo, h => by
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    rw [T, T_zero g d lo (fun i hi => h i (by omega)),
      T_zero g d (lo + 2 ^ d) (fun i hi => by
        have := h (2 ^ d + i) (by omega)
        rwa [show lo + (2 ^ d + i) = lo + 2 ^ d + i by omega] at this),
      Ssz.Proofs.Reference.ZeroTable.zeroSubtree_succ]

/-- EthLib's `subtreeAt` is the tree over the zero padded chunks. -/
theorem subtreeAt_eq_T (chunks : Array ByteArray) :
    ∀ d s, subtreeAt chunks d s = T (padded zeroChunk chunks) d s := by
  intro d
  induction d with
  | zero =>
    intro s
    unfold subtreeAt subtreeAtM
    by_cases h : s ≥ chunks.size
    · simp only [h, if_true, sha256Hasher]
      rw [Ssz.Proofs.Reference.ZeroTable.zeroSubtree_zero]
      simp [T, padded, Array.getElem?_eq_none h]
      rfl
    · simp only [h, if_false]
      rfl
  | succ d ih =>
    intro s
    by_cases h : s ≥ chunks.size
    · have h0 : subtreeAt chunks (d + 1) s = zeroSubtree (d + 1) := by
        unfold subtreeAt subtreeAtM
        simp [h, sha256Hasher]
        rfl
      rw [h0, T_zero]
      intro i _
      simp [padded, Array.getElem?_eq_none (show chunks.size ≤ s + i by omega)]
    · have : subtreeAt chunks (d + 1) s =
          combine (subtreeAt chunks d s) (subtreeAt chunks d (s + 2 ^ d)) := by
        rw [subtreeAt, subtreeAtM]
        simp only [h, if_false]
        rfl
      rw [this, ih, ih, T]

theorem mapM_id {α β : Type} (f : α → β) :
    ∀ l : List α, (l.mapM (m := Id) f) = l.map f
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.map_cons, mapM_id f l]
    rfl

theorem foldrM_id {α β : Type} (f : α → β → β) (z : β) :
    ∀ l : List α, (l.foldrM (m := Id) f z) = l.foldr f z
  | [] => rfl
  | a :: l => by
    rw [List.foldrM_cons, List.foldr_cons, foldrM_id f z l]
    rfl

/-- EthLib's progressive root over chunks is the math layer's `progressiveRoot`. -/
theorem merkleizeProgressive_eq (chunks : List ByteArray) (level : Nat) :
    merkleizeProgressiveUnchecked chunks level = progressiveRoot combine zeroChunk chunks level := by
  unfold merkleizeProgressiveUnchecked merkleizeProgressiveUncheckedM progressiveRoot spine spineM
  simp only [Id.run]
  rw [mapM_id]
  have hm : ∀ w : List ByteArray × Nat,
      subtreeAtM sha256Hasher w.1.toArray (depthFor (4 ^ w.2)) 0 =
        subtreeRoot combine (depthFor (4 ^ w.2)) (padded zeroChunk w.1.toArray) := by
    intro w
    have h1 := subtreeAt_eq_T w.1.toArray (depthFor (4 ^ w.2)) 0
    rw [subtreeRoot_eq_T]
    exact h1
  simp only [hm]
  rfl

/-- `spineWith` over leaves that read a chunk array is EthLib's progressive root of it. -/
theorem spineWith_eq_merkleize (leaf : Nat → ByteArray) (chunks : Array ByteArray)
    (hleaf : ∀ k (h : k < chunks.size), leaf k = chunks[k]) :
    spineWith leaf chunks.size 0 0 = merkleizeProgressiveUnchecked chunks.toList := by
  rw [spineWith_zero_eq_progressiveRoot, merkleizeProgressive_eq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [hleaf i h1]

end Ssz.Proofs.Reference.MerkleProgressiveRoot
