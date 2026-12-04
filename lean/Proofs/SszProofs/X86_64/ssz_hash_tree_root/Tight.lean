import SszProofs.X86_64.MerkleRec

/-! The joint induction of `ssz_level_leaf`, `ssz_subtree_root` and `ssz_level_root` at tight
stack bounds.

`MerkleRec.joint` uses `rootStack ℓ = ℓ * 304 + 576`, which counts a full leaf frame below
the last level. A leaf of nesting 1 never calls `ssz_level_root` (its child would have nesting
below 1), so the tight bounds are
- `ssz_level_root`: `ℓ * 304 + 512`,
- `ssz_subtree_root`: `ℓ * 304 + 400`,
- `ssz_level_leaf`: `ℓ * 304 + 272`.
For `ℓ ≤ 12` the root bound is at most 4160, which with the 96 bytes of the frame of
`ssz_hash_tree_root` is its contract bound 4256. The same three step theorems give the
induction step; only the stack arithmetic differs from `MerkleRec`. -/
namespace Ssz.X86_64.MerkleTight

open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Reference MerkleRec
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

/-- Tight cumulative stack bounds. -/
def bL (m : Bytes) (a : LevelLeaf.Args) : Nat := lvL m a * 304 + 272
def bS (m : Bytes) (a : SubtreeRoot.Args) : Nat := lvS m a * 304 + 400
def bR (m : Bytes) (a : LevelRoot.Args) : Nat := lvR m a * 304 + 512

/-- The joint statement below measure `n`, at the tight bounds. -/
def Q (n : Nat) : Prop :=
  (∀ m a, LevelLeaf.entry m a → Ssz.Proofs.Reference.CallSite.Measure.measure (LevelLeaf.D m a) a.node .leaf < n →
    LocalCall.EqualAt (withBC LevelLeaf.spec bL) .x86_64 sbL (Leaf.machineAt bL) m a) ∧
  (∀ m a, SubtreeRoot.entry m a → Ssz.Proofs.Reference.CallSite.Measure.measure (SubtreeRoot.D m a) a.node .subtree < n →
    LocalCall.EqualAt (withBC SubtreeRoot.spec bS) .x86_64 sbS (Sub.machineAt bS) m a) ∧
  (∀ m a, LevelRoot.entry m a → Ssz.Proofs.Reference.CallSite.Measure.measure (LevelRoot.D m a) a.node .root < n →
    LocalCall.EqualAt (withBC LevelRoot.spec bR) .x86_64 sbR (Root.machineAt bR) m a)

theorem stk_leaf {c l : Nat} (h : c + 1 ≤ l) : c * 304 + 512 + 64 ≤ l * 304 + 272 := by
  omega

theorem leaf_case (n : Nat) (ih : Q n) (m : Bytes) (a : LevelLeaf.Args) (ent : LevelLeaf.entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.Measure.measure (LevelLeaf.D m a) a.node .leaf < n + 1) :
    LocalCall.EqualAt (withBC LevelLeaf.spec bL) .x86_64 sbL (Leaf.machineAt bL) m a := by
  obtain ⟨hl1, _⟩ := leaf_stack .x86_64 ent
  have hl : 1 ≤ lvL m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  refine (ssz_level_leaf.step bL sbL m a ent (by unfold bL; omega) (rootS (lvL m a - 1))
    bR sbR (fun hm mc hs => ?_) ?_).1
  · obtain ⟨entR, _⟩ := Ssz.Proofs.Reference.CallSite.LeafCall.levelRoot_call ent hm hs
    have hD := Ssz.Proofs.Reference.Frame.descSame_of_agree hv hs.agree.desc
    obtain ⟨_, _, _, _, _, _, hk, _⟩ := id ent
    have hlt := child_levels_lt m a.desc a.node a.slot (LevelLeaf.L m a) (LevelLeaf.idx m a) hv ent.2.1 hm hk
    have hme := measure_leaf_root m a.desc a.node a.slot (LevelLeaf.L m a) (LevelLeaf.idx m a) hv ent.2.1 hm hk
    have hd : (ssz_level_leaf.la m a).desc = a.desc := rfl
    have hn : (ssz_level_leaf.la m a).node = (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
      simp only [ssz_level_leaf.la, Ssz.Proofs.Reference.CallSite.LeafCall.lrArgs]
    have lvc : lvR mc (ssz_level_leaf.la m a) = levelsOf (descriptorAt m a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
      unfold lvR LevelRoot.D; rw [hd, hn]; exact levelsOf_same hD _
    have hlt' : lvR mc (ssz_level_leaf.la m a) + 1 ≤ lvL m a := by
      rw [lvc]; unfold lvL LevelLeaf.D Ssz.Proofs.Reference.CallSite.LeafCall.childOf; exact hlt
    have hme' : Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m a.desc)
        (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root <
        Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m a.desc) a.node .leaf := by
      unfold Ssz.Proofs.Reference.CallSite.LeafCall.childOf; exact hme
    have mu : Ssz.Proofs.Reference.CallSite.Measure.measure (LevelRoot.D mc (ssz_level_leaf.la m a)) (ssz_level_leaf.la m a).node .root < n := by
      have e1 := measure_same hD (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root
      have : Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m a.desc) a.node .leaf < n + 1 := hμ
      unfold LevelRoot.D; rw [hd, hn]
      exact e1.trans_lt (Nat.lt_of_lt_of_le hme' (by omega))
    have stk : bR mc (ssz_level_leaf.la m a) + 64 ≤ bL m a := by
      unfold bR bL
      exact stk_leaf hlt'
    have stp : sbR mc (ssz_level_leaf.la m a) ≤ rootS (lvL m a - 1) := by
      have q : lvR mc (ssz_level_leaf.la m a) ≤ lvL m a - 1 := by
        have := hlt'; omega
      unfold sbR
      exact rootS_mono q
    exact ⟨ih.2.2 mc _ entR mu, stk, stp⟩
  · show ssz_level_leaf.stepsWith (LevelLeaf.idx m a) (rootS (lvL m a - 1)) ≤ leafS (lvL m a)
    obtain ⟨l, hl'⟩ : ∃ l, lvL m a = l + 1 := ⟨lvL m a - 1, by omega⟩
    rw [hl', leafS_succ_eq, show l + 1 - 1 = l by omega]
    have := u64_lt m a.index
    unfold ssz_level_leaf.stepsWith
    have : LevelLeaf.idx m a = u64At m a.index := rfl
    omega

theorem sub_case (n : Nat) (ih : Q n) (m : Bytes) (a : SubtreeRoot.Args) (ent : SubtreeRoot.entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.Measure.measure (SubtreeRoot.D m a) a.node .subtree < n + 1) :
    LocalCall.EqualAt (withBC SubtreeRoot.spec bS) .x86_64 sbS (Sub.machineAt bS) m a := by
  obtain ⟨hl1, _⟩ := sub_stack .x86_64 ent
  have hl : 1 ≤ lvS m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  refine ssz_subtree_root.step bS sbS m a ent (by unfold bS; omega) (leafS (lvS m a)) bL sbL
    (fun mc x k hs => ?_) ?_
  · obtain ⟨entL, _⟩ := Ssz.Proofs.Reference.CallSite.SubtreeCall.levelLeaf_call ent hs
    have hag := (Ssz.Proofs.Reference.CallSite.SubtreeCall.kept_agree ent hs.keep).1
    have hD := Ssz.Proofs.Reference.Frame.descSame_of_agree hv hag.desc
    have lvc : lvL mc (Ssz.Proofs.Reference.CallSite.SubtreeCall.leafArgs m a x) = lvS m a := levelsOf_same hD _
    have mu : Ssz.Proofs.Reference.CallSite.Measure.measure (LevelLeaf.D mc (Ssz.Proofs.Reference.CallSite.SubtreeCall.leafArgs m a x))
        (Ssz.Proofs.Reference.CallSite.SubtreeCall.leafArgs m a x).node .leaf < n := by
      have e1 := measure_same hD a.node .leaf
      have : Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m a.desc) a.node .subtree < n + 1 := hμ
      exact e1.trans_lt (Nat.lt_of_lt_of_le (measure_sub_leaf _ _) (by omega))
    have stk : bL mc (Ssz.Proofs.Reference.CallSite.SubtreeCall.leafArgs m a x) + 128 ≤ bS m a := by
      unfold bL bS
      rw [lvc]
      try omega
    have stp : sbL mc (Ssz.Proofs.Reference.CallSite.SubtreeCall.leafArgs m a x) ≤ leafS (lvS m a) := by
      unfold sbL; rw [lvc]
    exact ⟨ih.1 mc _ entL mu, stk, stp⟩
  · show ssz_subtree_root.stepsWith (ssz_subtree_root.mm m a) (leafS (lvS m a)) ≤ subS (lvS m a)
    apply sub_mono_k
    have := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt m a.level
    have : ssz_subtree_root.cnt m a = (levelAt m a.level).count := rfl
    have : ssz_subtree_root.mm m a ≤ ssz_subtree_root.cnt m a - ssz_subtree_root.lo0 m a := by
      unfold ssz_subtree_root.mm subtreeLeaves; split <;> omega
    omega

theorem root_case (n : Nat) (ih : Q n) (m : Bytes) (a : LevelRoot.Args) (ent : LevelRoot.entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.Measure.measure (LevelRoot.D m a) a.node .root < n + 1) :
    LocalCall.EqualAt (withBC LevelRoot.spec bR) .x86_64 sbR (Root.machineAt bR) m a := by
  obtain ⟨hl1, _⟩ := root_stack .x86_64 ent
  have hl : 1 ≤ lvR m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  refine ssz_level_root.step bR sbR m a ent (by unfold bR; omega) (subS (lvR m a)) bS sbS
    (fun mc r hs => ?_) (Nat.le_refl _)
  have entS := (Ssz.Proofs.Reference.CallSite.LevelRootCall.subtreeRoot_call ent hs).1
  have hD := Ssz.Proofs.Reference.Frame.descSame_of_agree hv (hs.agree.mono (fun p hp => Or.inl (Or.inl hp)))
  have lvc : lvS mc (Ssz.Proofs.Reference.CallSite.LevelRootCall.stArgs a r) = lvR m a := levelsOf_same hD _
  have mu : Ssz.Proofs.Reference.CallSite.Measure.measure (SubtreeRoot.D mc (Ssz.Proofs.Reference.CallSite.LevelRootCall.stArgs a r))
      (Ssz.Proofs.Reference.CallSite.LevelRootCall.stArgs a r).node .subtree < n := by
    have e1 := measure_same hD a.node .subtree
    have : Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m a.desc) a.node .root < n + 1 := hμ
    exact e1.trans_lt (Nat.lt_of_lt_of_le (measure_root_sub _ _) (by omega))
  have stk : bS mc (Ssz.Proofs.Reference.CallSite.LevelRootCall.stArgs a r) + 112 ≤ bR m a := by
    unfold bS bR
    rw [lvc]
    try omega
  have stp : sbS mc (Ssz.Proofs.Reference.CallSite.LevelRootCall.stArgs a r) ≤ subS (lvR m a) := by
    unfold sbS; rw [lvc]
  exact ⟨ih.2.1 mc _ entS mu, stk, stp⟩

/-- **The joint induction at the tight bounds.** -/
theorem joint : ∀ n, Q n
  | 0 => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => ⟨leaf_case n (joint n), sub_case n (joint n), root_case n (joint n)⟩

/-- `ssz_level_root` at its tight bound, with the contract's callees. -/
theorem root (m : Bytes) (a : LevelRoot.Args) (ent : LevelRoot.entry m a) :
    LocalCall.EqualAt (withBound LevelRoot.spec bR) .x86_64 sbR (Root.machineAt bR) m a :=
  equalAt_closure (by decide) ((joint _).2.2 m a ent (Nat.lt_succ_self _))

/-- `ssz_subtree_root` at its tight bound, with the contract's callees. -/
theorem sub (m : Bytes) (a : SubtreeRoot.Args) (ent : SubtreeRoot.entry m a) :
    LocalCall.EqualAt (withBound SubtreeRoot.spec bS) .x86_64 sbS (Sub.machineAt bS) m a :=
  equalAt_closure (by decide) ((joint _).2.1 m a ent (Nat.lt_succ_self _))

/-- The tight root bound for a nesting of at most 12. -/
theorem bR_le (m : Bytes) (a : LevelRoot.Args) (ent : LevelRoot.entry m a) : bR m a ≤ 4160 := by
  have h := (root_extra ent).2.2.2
  have h12 : Builder.maxLevels = 12 := rfl
  have : lvR m a ≤ 12 := by unfold lvR; rw [← h12]; exact h
  unfold bR
  omega

end Ssz.X86_64.MerkleTight
