import SszProofs.Reference.FrameWalk
import SszProofs.Reference.BuildProofWalk

/-!
Frame lemmas, part 3d: the loop-level reference of `ssz_build_proof`.

`proofLevels` on an accepted level reads the subtree roots of the level and the child
levels it descends into: `proofLevels_frame` by induction on the fuel, with the child
slot's agreement from `ChildMain.child_slot`. `checkLevels_frame` and
`buildProofWalk_frame` follow.
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0

theorem subtreeFun_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) :
    Reference.subtreeRoot (descriptorAt m' d) m' (valueFuel (descriptorAt m' d)) L =
      Reference.subtreeRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L := by
  rw [valueFuel_same h.same]
  funext lo depth
  exact subtreeRoot_frame h hL _ (Nat.le_of_succ_le (valueFuel_ge _)) lo depth

/-- The child of an accepted level, as `proofLevels` and `checkLevels` descend into it. -/
theorem child_agree {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} {k : Nat} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (hm : L.mode ≠ modePacked) (hk : k < L.count) :
    let c := ChildSlot.childSlot (descriptorAt m d) m L k
    SlotAgree m m' d c.1 c.2 ∧ LevelOf (descriptorAt m d) m c.1 c.2 (childLevelWalk (descriptorAt m d) m L k).1 ∧
      childLevelWalk (descriptorAt m' d) m' L k = childLevelWalk (descriptorAt m d) m L k := by
  obtain ⟨_, hcv, hcs⟩ := ChildMain.child_slot m d i s L k h.valid hL hm hk
  refine ⟨h.sub _ _ hcv hcs, ?_, childLevelWalk_frame h hL hm hk⟩
  rw [ValueLevelWalk.childLevelWalk_eq _ (noKindZero_of h.valid)]
  exact ChildMain.child_levelOf m d i s L k h.valid hL hm hk

theorem proofLevels_frame {m m' : Memory} {d : Nat} (index : Nat) :
    ∀ fuel i s L t, SlotAgree m m' d i s → LevelOf (descriptorAt m d) m i s L →
      proofLevels (descriptorAt m' d) m' fuel L index t = proofLevels (descriptorAt m d) m fuel L index t := by
  intro fuel
  induction fuel with
  | zero =>
    intro i s L t h hL
    have hsub := subtreeFun_frame h hL
    rw [BuildProofWalk.proofLevels_unfold, BuildProofWalk.proofLevels_unfold]
    have ht : ∀ t', BuildProofWalk.treePart (descriptorAt m' d) m' 0 L index t' =
        BuildProofWalk.treePart (descriptorAt m d) m 0 L index t' := by
      intro t'; unfold BuildProofWalk.treePart; rw [hsub]
    rw [hsub, ht, ht]
  | succ f ih =>
    intro i s L t h hL
    have hsub := subtreeFun_frame h hL
    rw [BuildProofWalk.proofLevels_unfold, BuildProofWalk.proofLevels_unfold]
    have ht : ∀ t', BuildProofWalk.treePart (descriptorAt m' d) m' (f + 1) L index t' =
        BuildProofWalk.treePart (descriptorAt m d) m (f + 1) L index t' := by
      intro t'
      unfold BuildProofWalk.treePart
      rw [hsub]
      generalize treeLoop (Reference.subtreeRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L) index t'
        L.depth 0 0 [] = r
      dsimp only
      by_cases h1 : t' ≤ L.depth
      · rw [if_pos h1, if_pos h1]
      rw [if_neg h1, if_neg h1]
      by_cases h2 : L.mode = modePacked
      · rw [if_pos h2, if_pos h2]
      rw [if_neg h2, if_neg h2]
      by_cases h3 : L.count ≤ r.1
      · rw [if_pos h3, if_pos h3]
      rw [if_neg h3, if_neg h3]
      obtain ⟨hc, hcl, hcw⟩ := child_agree h hL h2 (by omega : r.1 < L.count)
      rw [hcw, ih _ _ _ _ hc hcl]
    rw [hsub, ht, ht]

theorem checkLevels_frame {m m' : Memory} {d : Nat} (index : Nat) :
    ∀ fuel i s L t, SlotAgree m m' d i s → LevelOf (descriptorAt m d) m i s L →
      checkLevels (descriptorAt m' d) m' fuel L index t = checkLevels (descriptorAt m d) m fuel L index t := by
  intro fuel
  induction fuel with
  | zero =>
    intro i s L t h hL
    unfold checkLevels; rfl
  | succ f ih =>
    intro i s L t h hL
    unfold checkLevels
    simp only []
    have ht : ∀ t', (if t' ≤ L.depth then (Except.ok () : Except Nat Unit)
        else if L.mode = modePacked then .error Status.PATH_INTO_PACKED
        else if L.count ≤ qLoop index t' L.depth 0 0 then .error Status.PATH_INTO_GAP
        else checkLevels (descriptorAt m' d) m' f (childLevelWalk (descriptorAt m' d) m' L (qLoop index t' L.depth 0 0)).1
          index (t' - L.depth)) =
        (if t' ≤ L.depth then (Except.ok () : Except Nat Unit)
        else if L.mode = modePacked then .error Status.PATH_INTO_PACKED
        else if L.count ≤ qLoop index t' L.depth 0 0 then .error Status.PATH_INTO_GAP
        else checkLevels (descriptorAt m d) m f (childLevelWalk (descriptorAt m d) m L (qLoop index t' L.depth 0 0)).1
          index (t' - L.depth)) := by
      intro t'
      by_cases h1 : t' ≤ L.depth
      · rw [if_pos h1, if_pos h1]
      rw [if_neg h1, if_neg h1]
      by_cases h2 : L.mode = modePacked
      · rw [if_pos h2, if_pos h2]
      rw [if_neg h2, if_neg h2]
      by_cases h3 : L.count ≤ qLoop index t' L.depth 0 0
      · rw [if_pos h3, if_pos h3]
      rw [if_neg h3, if_neg h3]
      obtain ⟨hc, hcl, hcw⟩ := child_agree h hL h2 (by omega : qLoop index t' L.depth 0 0 < L.count)
      rw [hcw, ih _ _ _ _ hc hcl]
    simp only [ht]

/-- `ssz_build_proof`'s loop-level reference on an accepted level is the same in `m'`. -/
theorem buildProofWalk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (index : Nat) (scratchOk : Bool) (branchSize : Nat) :
    buildProofWalk (descriptorAt m' d) m' L index scratchOk branchSize =
      buildProofWalk (descriptorAt m d) m L index scratchOk branchSize := by
  unfold buildProofWalk
  rw [valueFuel_same h.same, proofLevels_frame index _ i s L _ h hL]

theorem buildProofPasses_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (index : Nat) (scratchOk : Bool) (branchSize : Nat) :
    buildProofPasses (descriptorAt m' d) m' L index scratchOk branchSize =
      buildProofPasses (descriptorAt m d) m L index scratchOk branchSize := by
  unfold buildProofPasses
  rw [valueFuel_same h.same, proofLevels_frame index _ i s L _ h hL, checkLevels_frame index _ i s L _ h hL]

end Ssz.Proofs.Reference.Frame
