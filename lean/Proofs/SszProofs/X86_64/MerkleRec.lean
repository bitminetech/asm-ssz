import SszProofs.X86_64.MerkleRecSteps

/-!
The joint induction of `ssz_level_leaf`, `ssz_subtree_root`, `ssz_progressive_root` and
`ssz_level_root` on x86-64 (MerkleRec), at the tight stack bounds `tR`, `tP`, `tS`, `tL` and the
step bounds `stRoot`, `stProg`, `stSub`, `stLeaf` of `MerkleRecDefs`.

Statement `Joint n`: for each of the four, `EqualAt` (contract `withBC` at the tight bound of the
node's nesting, machine `machineAt` that bound) at every entry whose measure
`MeasureP.measure4 D node f` (4 x workNeed + rank) is below `n`. `joint` proves it for every `n`
by induction from the four steps of `MerkleRecSteps`; `leaf_case`, `sub_case`, `prog_case` and
`root_case` build each step's callee hypothesis (`LeafRootOk`, ...) from the induction hypothesis:
the callee's entry (the call site lemmas of `Reference/CallSite*`), its measure falls
(`measure4_*`), the descriptor is the same (`descSame_of_agree`), the stack and step numbers are
the `stackT_*` and `ProgressiveBounds.steps_*` inequalities.

`equal_*_of` lift the result to the contracts' constant stack bound with `equalAt_mono`.
Callers with a grant between the tight and the contract bound use `Joint` and `equalAt_mono`.
-/

namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.MeasureP
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds

/-- The induction statement. -/
def Joint (n : Nat) : Prop :=
  (∀ m a, LevelLeaf.entry m a → measure4 (LevelLeaf.D m a) a.node .leaf < n →
    LocalCall.EqualAt leafSpec .x86_64 stLeaf leafM m a) ∧
  (∀ m a, SubtreeRoot.entry m a → measure4 (SubtreeRoot.D m a) a.node .subtree < n →
    LocalCall.EqualAt subSpec .x86_64 stSub subM m a) ∧
  (∀ m a, ProgressiveRoot.entry m a → measure4 (ProgressiveRoot.D m a) a.node .progressive < n →
    LocalCall.EqualAt progSpec .x86_64 stProg progM m a) ∧
  (∀ m a, LevelRoot.entry m a → measure4 (LevelRoot.D m a) a.node .root < n →
    LocalCall.EqualAt rootSpec .x86_64 stRoot rootM m a)

theorem rootStepsP_le {l l' : Nat} (h : l ≤ l') : rootStepsP cst K l ≤ rootStepsP cst K l' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (rootStepsP_mono cst K _)

/-- `ssz_level_leaf` at measure `< n + 1` from `Joint n`. -/
theorem leaf_case (leafStep : LeafStep) (n : Nat) (ih : Joint n) (m : Bytes) (a : LevelLeaf.Args)
    (ent : LevelLeaf.entry m a) (hμ : measure4 (LevelLeaf.D m a) a.node .leaf < n + 1) :
    LocalCall.EqualAt leafSpec .x86_64 stLeaf leafM m a := by
  obtain ⟨hl1, _⟩ := leaf_stackT ent
  have hl : 1 ≤ leafLv m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  obtain ⟨l, hl'⟩ : ∃ l, leafLv m a = l + 1 := ⟨leafLv m a - 1, by omega⟩
  refine leafStep bLeaf stLeaf m a ent (by unfold bLeaf tL; omega) (rootStepsP cst K l) bRoot stRoot
    (fun hm mc hg hs => ?_) ?_
  · obtain ⟨entR, _⟩ := LeafCall.levelRoot_call ent hm hg hs
    have hD := Frame.descSame_of_agree hv hs.agree.desc
    obtain ⟨_, _, _, _, _, _, hk, _⟩ := id ent
    have hlt := Measure.child_levels_lt m a.desc a.node a.slot (LevelLeaf.L m a) (LevelLeaf.idx m a) hv ent.2.1 hm hk hg
    have hme := Measure.measure4_leaf_root m a.desc a.node a.slot (LevelLeaf.L m a) (LevelLeaf.idx m a) hv ent.2.1 hm hk hg
    have hco : LeafCall.childOf m a = ChildSlot.childSlot (descriptorAt m a.desc) m (LevelLeaf.L m a) (LevelLeaf.idx m a) := rfl
    rw [← hco] at hlt hme
    generalize (LeafCall.childOf m a).1 = cn at hlt hme entR ⊢
    generalize (LeafCall.childOf m a).2 = cs at entR ⊢
    have lvc : rootLv mc (LeafCall.lrArgs a cn cs) = Measure.levelsOf (descriptorAt m a.desc) cn := by
      unfold rootLv LevelRoot.D; exact levelsOf_same hD _
    have hlt' : rootLv mc (LeafCall.lrArgs a cn cs) + 1 ≤ leafLv m a := by
      rw [lvc]; exact hlt
    have mu : measure4 (LevelRoot.D mc (LeafCall.lrArgs a cn cs)) (LeafCall.lrArgs a cn cs).node .root < n := by
      have e1 := measure4_same hD cn .root
      have : measure4 (descriptorAt m a.desc) a.node .leaf < n + 1 := hμ
      exact e1.trans_lt (Nat.lt_of_lt_of_le hme (by omega))
    refine ⟨ih.2.2.2 mc _ entR mu, ?_, ?_⟩
    · show tR (rootLv mc (LeafCall.lrArgs a cn cs)) + 64 ≤ tL (leafLv m a)
      have := stackT_leaf_root hlt'
      omega
    · show rootStepsP cst K (rootLv mc _) ≤ rootStepsP cst K l
      exact rootStepsP_le (by omega)
  · show cst.leaf + cst.packed + cst.cl + rootStepsP cst K l ≤ leafStepsP cst K (leafLv m a)
    rw [hl']
    exact Nat.le_refl _

/-- `ssz_subtree_root` at measure `< n + 1` from `Joint n`. -/
theorem sub_case (subStep : SubStep) (n : Nat) (ih : Joint n) (m : Bytes) (a : SubtreeRoot.Args)
    (ent : SubtreeRoot.entry m a) (hμ : measure4 (SubtreeRoot.D m a) a.node .subtree < n + 1) :
    LocalCall.EqualAt subSpec .x86_64 stSub subM m a := by
  obtain ⟨hl1, _⟩ := sub_stackT ent
  have hl : 1 ≤ subLv m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  refine subStep bSub stSub m a ent (by unfold bSub tS; omega) (leafStepsP cst K (subLv m a)) bLeaf stLeaf
    (fun mc x k hs => ?_) ?_
  · obtain ⟨entL, _⟩ := SubtreeCall.levelLeaf_call ent hs
    have hag := (SubtreeCall.kept_agree ent hs.keep).1
    have hD := Frame.descSame_of_agree hv hag.desc
    have lvc : leafLv mc (SubtreeCall.leafArgs m a x) = subLv m a := levelsOf_same hD _
    have mu : measure4 (LevelLeaf.D mc (SubtreeCall.leafArgs m a x)) (SubtreeCall.leafArgs m a x).node .leaf < n := by
      have e1 := measure4_same hD a.node .leaf
      have : measure4 (descriptorAt m a.desc) a.node .subtree < n + 1 := hμ
      exact e1.trans_lt (Nat.lt_of_lt_of_le (measure4_sub_leaf _ _) (by omega))
    refine ⟨ih.1 mc _ entL mu, ?_, ?_⟩
    · show tL (leafLv mc (SubtreeCall.leafArgs m a x)) + 128 ≤ tS (subLv m a)
      rw [lvc]
      have := stackT_sub_leaf hl
      omega
    · show leafStepsP cst K (leafLv mc (SubtreeCall.leafArgs m a x)) ≤ leafStepsP cst K (subLv m a)
      rw [lvc]
  · show _ ≤ subStepsP cst K (subLv m a)
    exact Nat.le_refl _

/-- `ssz_progressive_root` at measure `< n + 1` from `Joint n`. -/
theorem prog_case (progStep : ProgStep) (n : Nat) (ih : Joint n) (m : Bytes) (a : ProgressiveRoot.Args)
    (ent : ProgressiveRoot.entry m a) (hμ : measure4 (ProgressiveRoot.D m a) a.node .progressive < n + 1) :
    LocalCall.EqualAt progSpec .x86_64 stProg progM m a := by
  obtain ⟨hl1, _⟩ := prog_stackT ent
  have hl : 1 ≤ progLv m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  refine progStep bProg stProg m a ent (by unfold bProg tP; omega) (subStepsP cst K (progLv m a)) bSub stSub
    (fun mc r t lo d hs => ?_) ?_
  · obtain ⟨entS, _⟩ := ProgressiveCall.subtreeRoot_call ent hs
    obtain ⟨hag, _⟩ := ProgressiveCall.pkept_agree ent (fun p hr hw => hs.agree p ⟨hr, hw⟩)
    have hD := Frame.descSame_of_agree hv hag.desc
    have lvc : subLv mc (ProgressiveCall.stArgs a r t) = progLv m a := levelsOf_same hD _
    have mu : measure4 (SubtreeRoot.D mc (ProgressiveCall.stArgs a r t)) (ProgressiveCall.stArgs a r t).node .subtree < n := by
      have e1 := measure4_same hD a.node .subtree
      have : measure4 (descriptorAt m a.desc) a.node .progressive < n + 1 := hμ
      exact e1.trans_lt (Nat.lt_of_lt_of_le (measure4_prog_sub _ _) (by omega))
    refine ⟨ih.2.1 mc _ entS mu, ?_, ?_⟩
    · show tS (subLv mc (ProgressiveCall.stArgs a r t)) + 128 ≤ tP (progLv m a)
      rw [lvc]
      have := stackT_prog_sub hl
      omega
    · show subStepsP cst K (subLv mc (ProgressiveCall.stArgs a r t)) ≤ subStepsP cst K (progLv m a)
      rw [lvc]
  · show _ ≤ progStepsP cst K (progLv m a)
    exact Nat.le_refl _

/-- `ssz_level_root` at measure `< n + 1` from `Joint n`. -/
theorem root_case (rootStep : RootStep) (n : Nat) (ih : Joint n) (m : Bytes) (a : LevelRoot.Args)
    (ent : LevelRoot.entry m a) (hμ : measure4 (LevelRoot.D m a) a.node .root < n + 1) :
    LocalCall.EqualAt rootSpec .x86_64 stRoot rootM m a := by
  obtain ⟨hl1, _⟩ := root_stackT ent
  have hl : 1 ≤ rootLv m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  refine rootStep bRoot stRoot m a ent (by unfold bRoot tR; omega) (subStepsP cst K (rootLv m a))
    (progStepsP cst K (rootLv m a)) bSub stSub bProg stProg (fun mc r hs hnsp => ?_) (fun mc r hs hsp => ?_) ?_
  · obtain ⟨entS, _⟩ := LevelRootCall.subtreeRoot_call ent hs hnsp
    have hD := Frame.descSame_of_agree hv (hs.agree.mono (fun p hp => Or.inl (Or.inl hp)))
    have lvc : subLv mc (LevelRootCall.stArgs a r) = rootLv m a := levelsOf_same hD _
    have mu : measure4 (SubtreeRoot.D mc (LevelRootCall.stArgs a r)) (LevelRootCall.stArgs a r).node .subtree < n := by
      have e1 := measure4_same hD a.node .subtree
      have : measure4 (descriptorAt m a.desc) a.node .root < n + 1 := hμ
      exact e1.trans_lt (Nat.lt_of_lt_of_le (measure4_root_sub _ _) (by omega))
    refine ⟨ih.2.1 mc _ entS mu, ?_, ?_⟩
    · show tS (subLv mc (LevelRootCall.stArgs a r)) + 112 ≤ tR (rootLv m a)
      rw [lvc]
      have := stackT_root_sub hl
      omega
    · show subStepsP cst K (subLv mc (LevelRootCall.stArgs a r)) ≤ subStepsP cst K (rootLv m a)
      rw [lvc]
  · obtain ⟨entP, _⟩ := LevelRootCall.progressiveRoot_call ent hs hsp
    have hD := Frame.descSame_of_agree hv (hs.agree.mono (fun p hp => Or.inl (Or.inl hp)))
    have lvc : progLv mc (ProgressiveCall.prArgs a r) = rootLv m a := levelsOf_same hD _
    have mu : measure4 (ProgressiveRoot.D mc (ProgressiveCall.prArgs a r)) (ProgressiveCall.prArgs a r).node .progressive < n := by
      have e1 := measure4_same hD a.node .progressive
      have : measure4 (descriptorAt m a.desc) a.node .root < n + 1 := hμ
      exact e1.trans_lt (Nat.lt_of_lt_of_le (measure4_root_prog _ _) (by omega))
    refine ⟨ih.2.2.1 mc _ entP mu, ?_, ?_⟩
    · show tP (progLv mc (ProgressiveCall.prArgs a r)) + 112 ≤ tR (rootLv m a)
      rw [lvc]
      have := stackT_root_prog hl
      omega
    · show progStepsP cst K (progLv mc (ProgressiveCall.prArgs a r)) ≤ progStepsP cst K (rootLv m a)
      rw [lvc]
  · show _ ≤ rootStepsP cst K (rootLv m a)
    exact Nat.le_of_eq (rootStepsP_eq cst K _).symm

/-- **The joint induction.** -/
theorem joint (leafStep : LeafStep) (subStep : SubStep) (progStep : ProgStep) (rootStep : RootStep) :
    ∀ n, Joint n
  | 0 => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    have ih := joint leafStep subStep progStep rootStep n
    exact ⟨fun m a ent hμ => leaf_case leafStep n ih m a ent hμ, fun m a ent hμ => sub_case subStep n ih m a ent hμ,
      fun m a ent hμ => prog_case progStep n ih m a ent hμ, fun m a ent hμ => root_case rootStep n ih m a ent hμ⟩

/-! ## From `withBC` to the contract -/

theorem equalAt_closure {Args : Type} {spec : Ssz.Contract.Spec Args} {b sb : Bytes → Args → Nat}
    {M : Ssz.Contract.Machine Args} {m : Bytes} {a : Args} (hc : ∀ c ∈ closure, c ∈ spec.callees)
    (h : LocalCall.EqualAt (withBC spec b) .x86_64 sb M m a) :
    LocalCall.EqualAt (withBound spec b) .x86_64 sb M m a := by
  intro e adm
  obtain ⟨ex, G⟩ := h e adm
  refine ⟨ex, fun f run hr => ?_⟩
  obtain ⟨G', R⟩ := G f run hr
  exact ⟨⟨G'.result, G'.writes, G'.reads, G'.unchanged, G'.rollback, fun c hc' => hc c (G'.calls c hc'), G'.stack,
    G'.steps⟩, R⟩

/-- `ssz_level_leaf` against its contract, from the four steps. -/
theorem equal_leaf_of (leafStep : LeafStep) (subStep : SubStep) (progStep : ProgStep) (rootStep : RootStep) :
    LevelLeaf.spec.Equal .x86_64 stLeaf (Leaf.machineAt (LevelLeaf.spec.stackBound .x86_64)) := by
  rw [LocalCall.equal_iff]
  intro m a ent
  have hb := (leaf_stackT ent).2
  exact equalAt_mono (b := bLeaf) hb hb
    (equalAt_closure (by decide) ((joint leafStep subStep progStep rootStep _).1 m a ent (Nat.lt_succ_self _)))

/-- `ssz_subtree_root` against its contract, from the four steps. -/
theorem equal_sub_of (leafStep : LeafStep) (subStep : SubStep) (progStep : ProgStep) (rootStep : RootStep) :
    SubtreeRoot.spec.Equal .x86_64 stSub (Sub.machineAt (SubtreeRoot.spec.stackBound .x86_64)) := by
  rw [LocalCall.equal_iff]
  intro m a ent
  have hb := (sub_stackT ent).2
  exact equalAt_mono (b := bSub) hb hb
    (equalAt_closure (by decide) ((joint leafStep subStep progStep rootStep _).2.1 m a ent (Nat.lt_succ_self _)))

/-- `ssz_progressive_root` against its contract, from the four steps. -/
theorem equal_prog_of (leafStep : LeafStep) (subStep : SubStep) (progStep : ProgStep) (rootStep : RootStep) :
    ProgressiveRoot.spec.Equal .x86_64 stProg (Prog.machineAt (ProgressiveRoot.spec.stackBound .x86_64)) := by
  rw [LocalCall.equal_iff]
  intro m a ent
  have hb := (prog_stackT ent).2
  exact equalAt_mono (b := bProg) hb hb
    (equalAt_closure (by decide) ((joint leafStep subStep progStep rootStep _).2.2.1 m a ent (Nat.lt_succ_self _)))

/-- `ssz_level_root` against its contract, from the four steps. -/
theorem equal_root_of (leafStep : LeafStep) (subStep : SubStep) (progStep : ProgStep) (rootStep : RootStep) :
    LevelRoot.spec.Equal .x86_64 stRoot (Root.machineAt (LevelRoot.spec.stackBound .x86_64)) := by
  rw [LocalCall.equal_iff]
  intro m a ent
  have hb := (root_stackT ent).2
  exact equalAt_mono (b := bRoot) hb hb
    (equalAt_closure (by decide) ((joint leafStep subStep progStep rootStep _).2.2.2 m a ent (Nat.lt_succ_self _)))

end Ssz.X86_64.MerkleRec
