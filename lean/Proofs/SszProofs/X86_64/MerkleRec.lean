import SszProofs.X86_64.MerkleRecSteps

/-! The joint induction of `ssz_level_leaf`, `ssz_subtree_root` and `ssz_level_root` on x86-64,
and their `equal` theorems.

`Q n`: each of the three meets `EqualAt` (contract `withBC`, stack bound `leafStack`,
`subStack`, `rootStack` of its nesting, step bound `leafS`, `subS`, `rootS`) at every entry
whose measure (`CallSite.Measure.measure`) is below `n`. Each step theorem takes its callee's
`EqualAt` at the call memory: the callee's measure is smaller (`measure_leaf_root`,
`measure_sub_leaf`, `measure_root_sub`), the descriptor is the same (`descSame_of_agree`), so
`Q n` gives `Q (n + 1)`. The `equal` theorems lift the cumulative bounds to the contracts'
`recursiveStack` (`equalAt_mono`, `root_stack`, `sub_stack`, `leaf_stack`). -/
namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Reference
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

/-- Nesting of the node of each entry. -/
def lvL (m : Bytes) (a : LevelLeaf.Args) : Nat := levelsOf (LevelLeaf.D m a) a.node
def lvS (m : Bytes) (a : SubtreeRoot.Args) : Nat := levelsOf (SubtreeRoot.D m a) a.node
def lvR (m : Bytes) (a : LevelRoot.Args) : Nat := levelsOf (LevelRoot.D m a) a.node

/-- Cumulative stack bounds. -/
def bL (m : Bytes) (a : LevelLeaf.Args) : Nat := leafStack .x86_64 (lvL m a)
def bS (m : Bytes) (a : SubtreeRoot.Args) : Nat := subStack .x86_64 (lvS m a)
def bR (m : Bytes) (a : LevelRoot.Args) : Nat := rootStack .x86_64 (lvR m a)

/-- Step bounds. -/
def sbL (m : Bytes) (a : LevelLeaf.Args) : Nat := leafS (lvL m a)
def sbS (m : Bytes) (a : SubtreeRoot.Args) : Nat := subS (lvS m a)
def sbR (m : Bytes) (a : LevelRoot.Args) : Nat := rootS (lvR m a)

/-- The joint statement below measure `n`. -/
def Q (n : Nat) : Prop :=
  (∀ m a, LevelLeaf.entry m a → Ssz.Proofs.Reference.CallSite.Measure.measure (LevelLeaf.D m a) a.node .leaf < n →
    LocalCall.EqualAt (withBC LevelLeaf.spec bL) .x86_64 sbL (Leaf.machineAt bL) m a) ∧
  (∀ m a, SubtreeRoot.entry m a → Ssz.Proofs.Reference.CallSite.Measure.measure (SubtreeRoot.D m a) a.node .subtree < n →
    LocalCall.EqualAt (withBC SubtreeRoot.spec bS) .x86_64 sbS (Sub.machineAt bS) m a) ∧
  (∀ m a, LevelRoot.entry m a → Ssz.Proofs.Reference.CallSite.Measure.measure (LevelRoot.D m a) a.node .root < n →
    LocalCall.EqualAt (withBC LevelRoot.spec bR) .x86_64 sbR (Root.machineAt bR) m a)

theorem u64_lt (m : Bytes) (p : Nat) : u64At m p < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

/-- `ssz_level_leaf` at measure `≤ n` from `Q n`. -/
theorem leaf_case (n : Nat) (ih : Q n) (m : Bytes) (a : LevelLeaf.Args) (ent : LevelLeaf.entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.Measure.measure (LevelLeaf.D m a) a.node .leaf < n + 1) :
    LocalCall.EqualAt (withBC LevelLeaf.spec bL) .x86_64 sbL (Leaf.machineAt bL) m a := by
  obtain ⟨hl1, _⟩ := leaf_stack .x86_64 ent
  have hl : 1 ≤ lvL m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  refine (ssz_level_leaf.step bL sbL m a ent (by unfold bL; rw [leafStack_eq]; omega) (rootS (lvL m a - 1))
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
      have := stack_leaf_root .x86_64 hlt'
      simp only [frameLeaf] at this
      omega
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

/-- `ssz_subtree_root` at measure `≤ n` from `Q n`. -/
theorem sub_case (n : Nat) (ih : Q n) (m : Bytes) (a : SubtreeRoot.Args) (ent : SubtreeRoot.entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.Measure.measure (SubtreeRoot.D m a) a.node .subtree < n + 1) :
    LocalCall.EqualAt (withBC SubtreeRoot.spec bS) .x86_64 sbS (Sub.machineAt bS) m a := by
  obtain ⟨hl1, _⟩ := sub_stack .x86_64 ent
  have hl : 1 ≤ lvS m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  refine ssz_subtree_root.step bS sbS m a ent (by unfold bS; rw [subStack_eq]; omega) (leafS (lvS m a)) bL sbL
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
      have := stack_sub_leaf .x86_64 hl
      simp only [frameSub] at this
      omega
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

/-- `ssz_level_root` at measure `≤ n` from `Q n`. -/
theorem root_case (n : Nat) (ih : Q n) (m : Bytes) (a : LevelRoot.Args) (ent : LevelRoot.entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.Measure.measure (LevelRoot.D m a) a.node .root < n + 1) :
    LocalCall.EqualAt (withBC LevelRoot.spec bR) .x86_64 sbR (Root.machineAt bR) m a := by
  obtain ⟨hl1, _⟩ := root_stack .x86_64 ent
  have hl : 1 ≤ lvR m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  refine ssz_level_root.step bR sbR m a ent (by unfold bR; rw [rootStack_eq]; omega) (subS (lvR m a)) bS sbS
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
    have := stack_root_sub .x86_64 hl
    simp only [frameRoot] at this
    omega
  have stp : sbS mc (Ssz.Proofs.Reference.CallSite.LevelRootCall.stArgs a r) ≤ subS (lvR m a) := by
    unfold sbS; rw [lvc]
  exact ⟨ih.2.1 mc _ entS mu, stk, stp⟩

/-- **The joint induction.** -/
theorem joint : ∀ n, Q n
  | 0 => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => ⟨leaf_case n (joint n), sub_case n (joint n), root_case n (joint n)⟩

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

end Ssz.X86_64.MerkleRec

namespace Ssz.X86_64.ssz_level_leaf
open Ssz.Contract MerkleRec

/-- **`ssz_level_leaf` meets its contract on x86-64**, at the contract's stack bound, with the
step bound `leafS ℓ` of the node's nesting `ℓ`. -/
theorem equal : LevelLeaf.spec.Equal .x86_64 sbL (Leaf.machineAt (LevelLeaf.spec.stackBound .x86_64)) := by
  rw [LocalCall.equal_iff]
  intro m a ent
  have hb := (Ssz.Proofs.Reference.CallSite.Bounds.leaf_stack .x86_64 ent).2
  exact equalAt_mono (b := bL) hb hb
    (equalAt_closure (by decide) ((joint _).1 m a ent (Nat.lt_succ_self _)))

end Ssz.X86_64.ssz_level_leaf

namespace Ssz.X86_64.ssz_subtree_root
open Ssz.Contract MerkleRec

/-- **`ssz_subtree_root` meets its contract on x86-64**, at the contract's stack bound, with the
step bound `subS ℓ` of the node's nesting `ℓ`. -/
theorem equal : SubtreeRoot.spec.Equal .x86_64 sbS (Sub.machineAt (SubtreeRoot.spec.stackBound .x86_64)) := by
  rw [LocalCall.equal_iff]
  intro m a ent
  have hb := (Ssz.Proofs.Reference.CallSite.Bounds.sub_stack .x86_64 ent).2
  exact equalAt_mono (b := bS) hb hb
    (equalAt_closure (by decide) ((joint _).2.1 m a ent (Nat.lt_succ_self _)))

end Ssz.X86_64.ssz_subtree_root

namespace Ssz.X86_64.ssz_level_root
open Ssz.Contract MerkleRec

/-- **`ssz_level_root` meets its contract on x86-64**, at the contract's stack bound, with the
step bound `rootS ℓ` of the node's nesting `ℓ`. -/
theorem equal : LevelRoot.spec.Equal .x86_64 sbR (Root.machineAt (LevelRoot.spec.stackBound .x86_64)) := by
  rw [LocalCall.equal_iff]
  intro m a ent
  have hb := (Ssz.Proofs.Reference.CallSite.Bounds.root_stack .x86_64 ent).2
  exact equalAt_mono (b := bR) hb hb
    (equalAt_closure (by decide) ((joint _).2.2 m a ent (Nat.lt_succ_self _)))

end Ssz.X86_64.ssz_level_root
