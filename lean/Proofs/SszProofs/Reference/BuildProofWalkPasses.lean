import SszProofs.Reference.BuildProofWalk

/-!
The two passes of `ssz_build_proof`:

- `qLoop_eq`: pass 0's `q` is pass 1's `q`;
- `check_eq`: pass 0 (`checkLevels`) is pass 1 (`proofLevels`) with the nodes dropped:
  the same tests in the same order, so the same refusal;
- `write_pass_ok`: once pass 0 passes, pass 1 gives nodes and refuses nothing, so every
  refusal and every `BUFFER_TOO_SMALL` comes before the first write to `branch`;
- `passes_eq`: the two-pass reference is `buildProofWalk`.
-/
namespace Ssz.Proofs.Reference.BuildProofWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem qLoop_eq (sib : Nat → Nat → ByteArray) (index T TD : Nat) :
    ∀ n step q acc, TD - step = n → (treeLoop sib index T TD step q acc).1 = qLoop index T TD step q
  | 0, step, q, acc, hn => by
    rw [treeLoop, qLoop, if_neg (show ¬(step < T ∧ step < TD) by omega),
      if_neg (show ¬(step < T ∧ step < TD) by omega)]
  | n + 1, step, q, acc, hn => by
    rw [treeLoop, qLoop]
    by_cases h : step < T ∧ step < TD
    · rw [if_pos h, if_pos h]
      exact qLoop_eq sib index T TD n (step + 1) _ _ (by omega)
    · rw [if_neg h, if_neg h]

/-- The tree part of one level of pass 0. -/
def treeCheck (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (index t : Nat) : Except Nat Unit :=
  let q := qLoop index t L.depth 0 0
  if t ≤ L.depth then .ok ()
  else match fuel with
    | 0 => .error noCode
    | f + 1 =>
      if L.mode = modePacked then .error Status.PATH_INTO_PACKED
      else if L.count ≤ q then .error Status.PATH_INTO_GAP
      else checkLevels D m f (childLevelWalk D m L q).1 index (t - L.depth)

theorem checkLevels_unfold (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (index t : Nat) :
    checkLevels D m fuel L index t =
      if t = 0 then .ok ()
      else if L.mixin ≠ 0 then
        if idxBit index (t - 1) = 1 then
          if t - 1 ≠ 0 then .error Status.PATH_INTO_MIXIN else .ok ()
        else treeCheck D m fuel L index (t - 1)
      else treeCheck D m fuel L index t := by
  rw [checkLevels]; rfl

/-- Pass 0 is pass 1 with the nodes dropped. -/
theorem check_eq (D : Descriptor) (m : Memory) :
    ∀ fuel L index t, checkLevels D m fuel L index t = (proofLevels D m fuel L index t).map (fun _ => ()) := by
  intro fuel
  induction fuel with
  | zero =>
    intro L index t
    rw [checkLevels_unfold, proofLevels_unfold]
    have ht : ∀ t', treeCheck D m 0 L index t' = (treePart D m 0 L index t').map (fun _ => ()) := by
      intro t'
      unfold treeCheck treePart
      dsimp only
      split <;> rfl
    split; · rfl
    split
    · split
      · split <;> rfl
      · rw [ht, map_map]
    · exact ht t
  | succ f ih =>
    intro L index t
    rw [checkLevels_unfold, proofLevels_unfold]
    have ht : ∀ t', treeCheck D m (f + 1) L index t' = (treePart D m (f + 1) L index t').map (fun _ => ()) := by
      intro t'
      unfold treeCheck treePart
      dsimp only
      rw [qLoop_eq _ index t' L.depth _ 0 0 [] rfl]
      split; · rfl
      split; · rfl
      split; · rfl
      rw [ih, map_map]
    split; · rfl
    split
    · split
      · split <;> rfl
      · rw [ht, map_map]
    · exact ht t

/-- Once pass 0 passes, pass 1 gives its nodes: it refuses nothing. -/
theorem write_pass_ok (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (index t : Nat)
    (h : checkLevels D m fuel L index t = .ok ()) : ∃ nodes, proofLevels D m fuel L index t = .ok nodes := by
  rw [check_eq] at h
  cases hp : proofLevels D m fuel L index t with
  | ok nodes => exact ⟨nodes, rfl⟩
  | error c => rw [hp] at h; cases h

/-- The two-pass reference is `buildProofWalk`. -/
theorem passes_eq (D : Descriptor) (m : Memory) (L : Level) (index : Nat) (scratchOk : Bool) (branchSize : Nat) :
    buildProofPasses D m L index scratchOk branchSize = buildProofWalk D m L index scratchOk branchSize := by
  unfold buildProofPasses buildProofWalk
  split; · rfl
  split; · rfl
  split; · rfl
  rw [check_eq]
  cases proofLevels D m (valueFuel D) L index (Nat.log2 index) with
  | error c => rfl
  | ok nodes =>
    simp only [Except.map]
    try (split <;> rfl)

end Ssz.Proofs.Reference.BuildProofWalk
