import SszProofs.Reference.FrameWalk
import SszProofs.Reference.BuildProofWalk
import SszProofs.Reference.ChildPositions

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
    (hL : LevelOf (descriptorAt m d) m i s L) (hm : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    let c := ChildSlot.childSlot (descriptorAt m d) m L k
    SlotAgree m m' d c.1 c.2 ∧ LevelOf (descriptorAt m d) m c.1 c.2 (childLevelWalk (descriptorAt m d) m L k).1 ∧
      childLevelWalk (descriptorAt m' d) m' L k = childLevelWalk (descriptorAt m d) m L k := by
  obtain ⟨_, hcv, hcs⟩ := ChildPositions.child_slot_any m d i s L k h.valid hL hm hk hgap
  refine ⟨h.sub _ _ hcv hcs, ?_, childLevelWalk_frame h hL hm hk⟩
  rw [ValueLevelWalk.childLevelWalk_eq _ (noKindZero_of h.valid) (ValueLevelWalk.spineOk m d h.valid)]
  exact ChildPositions.child_levelOf_any m d i s L k h.valid hL hm hk hgap

theorem walkMixinWord_frame {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) (L : Level) :
    walkMixinWord (descriptorAt m' d) L = walkMixinWord (descriptorAt m d) L := by
  simp only [walkMixinWord, positionsOf_same h.same, nodeIndex_same h.same, h.same.node]

theorem proofSpineRoot_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (lo dd : Nat) :
    proofSpineRoot (descriptorAt m' d) m' L lo dd = proofSpineRoot (descriptorAt m d) m L lo dd := by
  unfold proofSpineRoot
  rw [valueFuel_same h.same]
  exact MerkleLinks.spineWith_congr _ _ L.count
    (fun k hk => leafRoot_frame h hL _ (Nat.le_trans (Nat.le_succ _) (valueFuel_ge _)) k hk) (L.count - lo) lo dd
    (Nat.le_refl _)

theorem dataRoot_frame_proof {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) :
    dataRoot (descriptorAt m' d) m' (valueFuel (descriptorAt m' d)) L =
      dataRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L := by
  have hlf : ∀ k, k < L.count → leafRoot (descriptorAt m' d) m' (valueFuel (descriptorAt m' d)) L k =
      leafRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L k := by
    intro k hk
    rw [valueFuel_same h.same]
    exact leafRoot_frame h hL _ (Nat.le_trans (Nat.le_succ _) (valueFuel_ge _)) k hk
  unfold dataRoot
  by_cases hd : L.depth = depthSpine
  · simp only [hd, if_true]
    exact MerkleLinks.spineWith_congr _ _ L.count hlf (L.count - 0) 0 0 (Nat.le_refl _)
  · simp only [hd, if_false]
    exact MerkleLinks.subtreeWith_congr _ _ L.count hlf _ _

/-- `proofLevels` at fuel `f` agree in `m` and `m'` for every accepted level. -/
def PL (m m' : Memory) (d index f : Nat) : Prop :=
  ∀ i s L t, SlotAgree m m' d i s → LevelOf (descriptorAt m d) m i s L →
    proofLevels (descriptorAt m' d) m' f L index t = proofLevels (descriptorAt m d) m f L index t

def CL (m m' : Memory) (d index f : Nat) : Prop :=
  ∀ i s L t, SlotAgree m m' d i s → LevelOf (descriptorAt m d) m i s L →
    checkLevels (descriptorAt m' d) m' f L index t = checkLevels (descriptorAt m d) m f L index t

theorem proofTree_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (index fuel : Nat) (hP : ∀ f, fuel = f + 1 → PL m m' d index f)
    (t base T : Nat) :
    proofTree (descriptorAt m' d) m' fuel L index t base T = proofTree (descriptorAt m d) m fuel L index t base T := by
  have hsub := subtreeFun_frame h hL
  have hr : treeLoop (Reference.subtreeRoot (descriptorAt m' d) m' (valueFuel (descriptorAt m' d)) L) base index t T 0 0 [] =
      treeLoop (Reference.subtreeRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L) base index t T 0 0 [] := by
    rw [hsub]
  unfold proofTree
  simp only [hr]
  by_cases h1 : t ≤ T
  · simp only [h1, if_true]
  simp only [h1, if_false]
  cases fuel with
  | zero => rfl
  | succ f =>
    by_cases h2 : L.mode = modePacked
    · simp only [h2, if_true]
    simp only [h2, if_false, childGap_same h.same]
    by_cases h3 : L.count ≤ base + (treeLoop (Reference.subtreeRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L)
        base index t T 0 0 []).1
    · simp only [h3, if_true]
    simp only [h3, if_false]
    by_cases h4 : childGap (descriptorAt m d) L (base + (treeLoop (Reference.subtreeRoot (descriptorAt m d) m
        (valueFuel (descriptorAt m d)) L) base index t T 0 0 []).1) = true
    · simp only [h4, if_true]
    simp only [h4, if_false]
    obtain ⟨hc, hcl, hcw⟩ := child_agree (k := base + (treeLoop (Reference.subtreeRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L) base index t T 0 0 []).1) h hL h2 (by omega) (by simpa using h4)
    rw [hcw, hP f rfl _ _ _ _ hc hcl]

theorem proofSpine_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (index fuel : Nat) (hP : ∀ f, fuel = f + 1 → PL m m' d index f) :
    ∀ t lo dd, proofSpine (descriptorAt m' d) m' fuel L index t lo dd = proofSpine (descriptorAt m d) m fuel L index t lo dd := by
  intro t
  induction t with
  | zero => intro lo dd; simp only [proofSpine]
  | succ t ih =>
    intro lo dd
    simp only [proofSpine]
    by_cases h1 : L.count ≤ lo
    · simp only [h1, if_true]
    simp only [h1, if_false]
    by_cases h2 : idxBit index t = 1
    · simp only [h2, if_true]
      rw [ih, subtreeFun_frame h hL]
    · simp only [h2, if_false]
      rw [proofTree_frame h hL index fuel hP, proofSpineRoot_frame h hL]

theorem proofData_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (index fuel : Nat) (hP : ∀ f, fuel = f + 1 → PL m m' d index f)
    (t : Nat) :
    proofData (descriptorAt m' d) m' fuel L index t = proofData (descriptorAt m d) m fuel L index t := by
  unfold proofData
  by_cases hd : L.depth = depthSpine
  · simp only [hd, if_true]; exact proofSpine_frame h hL index fuel hP _ _ _
  · simp only [hd, if_false]; exact proofTree_frame h hL index fuel hP _ _ _

theorem proofLevels_frame_step {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (index fuel : Nat) (hP : ∀ f, fuel = f + 1 → PL m m' d index f)
    (t : Nat) :
    proofLevels (descriptorAt m' d) m' fuel L index t = proofLevels (descriptorAt m d) m fuel L index t := by
  unfold proofLevels
  by_cases h0 : t = 0
  · simp only [h0, if_true]
  simp only [h0, if_false]
  by_cases hm : L.mixin ≠ mixinNone
  · simp only [ne_eq, hm, not_false_eq_true, if_true]
    by_cases hb : idxBit index (t - 1) = 1
    · simp only [hb, if_true]
      by_cases h1 : t - 1 ≠ 0
      · simp only [ne_eq, h1, not_false_eq_true, if_true]
      · have h1' : t - 1 = 0 := not_not.mp h1
        simp only [ne_eq, h1', not_true_eq_false, if_false]
        rw [dataRoot_frame_proof h hL]
    · simp only [hb, if_false]
      rw [proofData_frame h hL index fuel hP, walkMixinWord_frame h]
  · have hm' : L.mixin = mixinNone := not_not.mp hm
    simp only [ne_eq, hm', not_true_eq_false, if_false]
    exact proofData_frame h hL index fuel hP _

theorem proofLevels_frame {m m' : Memory} {d : Nat} (index : Nat) :
    ∀ fuel, PL m m' d index fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro i s L t h hL
    exact proofLevels_frame_step h hL index 0 (fun f hf => by omega) t
  | succ f ih =>
    intro i s L t h hL
    exact proofLevels_frame_step h hL index (f + 1) (fun f' hf => by
      have : f' = f := by omega
      subst this; exact ih) t

theorem checkTree_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (index fuel : Nat) (hP : ∀ f, fuel = f + 1 → CL m m' d index f)
    (t base T : Nat) :
    checkTree (descriptorAt m' d) m' fuel L index t base T = checkTree (descriptorAt m d) m fuel L index t base T := by
  unfold checkTree
  by_cases h1 : t ≤ T
  · simp only [h1, if_true]
  simp only [h1, if_false]
  cases fuel with
  | zero => rfl
  | succ f =>
    by_cases h2 : L.mode = modePacked
    · simp only [h2, if_true]
    simp only [h2, if_false, childGap_same h.same]
    by_cases h3 : L.count ≤ base + qLoop index t T 0 0
    · simp only [h3, if_true]
    simp only [h3, if_false]
    by_cases h4 : childGap (descriptorAt m d) L (base + qLoop index t T 0 0) = true
    · simp only [h4, if_true]
    simp only [h4, if_false]
    obtain ⟨hc, hcl, hcw⟩ := child_agree (k := base + qLoop index t T 0 0) h hL h2 (by omega) (by simpa using h4)
    rw [hcw, hP f rfl _ _ _ _ hc hcl]

theorem checkSpine_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (index fuel : Nat) (hP : ∀ f, fuel = f + 1 → CL m m' d index f) :
    ∀ t lo dd, checkSpine (descriptorAt m' d) m' fuel L index t lo dd = checkSpine (descriptorAt m d) m fuel L index t lo dd := by
  intro t
  induction t with
  | zero => intro lo dd; simp [checkSpine]
  | succ t ih =>
    intro lo dd
    simp only [checkSpine]
    by_cases h1 : L.count ≤ lo
    · simp only [h1, if_true]
    simp only [h1, if_false]
    by_cases h2 : idxBit index t = 1
    · simp only [h2, if_true]; exact ih _ _
    · simp only [h2, if_false]
      exact checkTree_frame h hL index fuel hP _ _ _

theorem checkLevels_frame_step {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (index fuel : Nat) (hP : ∀ f, fuel = f + 1 → CL m m' d index f)
    (t : Nat) :
    checkLevels (descriptorAt m' d) m' fuel L index t = checkLevels (descriptorAt m d) m fuel L index t := by
  have hData : ∀ t', checkData (descriptorAt m' d) m' fuel L index t' = checkData (descriptorAt m d) m fuel L index t' := by
    intro t'
    unfold checkData
    by_cases hd : L.depth = depthSpine
    · simp only [hd, if_true]; exact checkSpine_frame h hL index fuel hP _ _ _
    · simp only [hd, if_false]; exact checkTree_frame h hL index fuel hP _ _ _
  unfold checkLevels
  by_cases h0 : t = 0
  · simp only [h0, if_true]
  simp only [h0, if_false]
  by_cases hm : L.mixin ≠ mixinNone
  · simp only [ne_eq, hm, not_false_eq_true, if_true]
    by_cases hb : idxBit index (t - 1) = 1
    · simp only [hb, if_true]
    · simp only [hb, if_false]; exact hData _
  · simp only [hm, if_false]; exact hData _

theorem checkLevels_frame {m m' : Memory} {d : Nat} (index : Nat) :
    ∀ fuel, CL m m' d index fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro i s L t h hL
    exact checkLevels_frame_step h hL index 0 (fun f hf => by omega) t
  | succ f ih =>
    intro i s L t h hL
    exact checkLevels_frame_step h hL index (f + 1) (fun f' hf => by
      have : f' = f := by omega
      subst this; exact ih) t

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
