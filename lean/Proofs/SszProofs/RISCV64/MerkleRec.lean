import SszProofs.RISCV64.ssz_level_root.Main
import SszProofs.RISCV64.ssz_level_leaf.Main

/-! The joint induction of the three recursive Merkle helpers on RISC-V.

Statement (`Joint n`): for every entry whose measure (`CallSite.Measure.measure`,
`3 × workNeed D node + rank`) is below `n`, and every stack bound `b` from the cumulative bound of
the function (`rootStack`, `subStack`, `leafStack` of the nesting `ℓ = levelsOf D node`) up to
the contract's bound, the `EqualAt` of the contract at the general machine with stack bound `b`
and the step bounds `sbRoot`, `sbSub`, `sbLeaf` (`Bounds.rootSteps` etc. over the constants
`consts` and `K = 2^64`).

The step of `ssz_level_root` and of `ssz_level_leaf` are proved (`ssz_level_root.step`,
`ssz_level_leaf.step`). The step of `ssz_subtree_root` is the hypothesis `SubStep`: its proof
(the frontier loop) is not written yet. -/

namespace Ssz.RISCV64.MerkleRec

open Ssz.Layout
open Ssz.Contract (Isa)
open Ssz.RISCV64.Machine (Bytes)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf measure Fn)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.LevelRootCall (stArgs)

/-- The step constants of RISC-V. `root`, `leaf`, `packed`, `cl`, `hp` are what the proved steps
use; `sub`, `loop`, `hash` are budgets for the step of `ssz_subtree_root`. -/
def consts : StepConsts where
  root := 51
  sub := 400
  leaf := 48
  loop := 64 * (ssz_hash_pair.steps + 64) + 400
  packed := 274
  hash := 64
  hp := ssz_hash_pair.steps
  cl := 400 + 5 * 2 ^ 64

def KK : Nat := 2 ^ 64

def lvR (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) : Nat := levelsOf (descriptorAt m a.desc) a.node
def lvS (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Nat := levelsOf (descriptorAt m a.desc) a.node
def lvL (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Nat := levelsOf (descriptorAt m a.desc) a.node

def sbRoot (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) : Nat := rootSteps consts KK (lvR m a)
def sbSub (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Nat := subSteps consts KK (lvS m a)
def sbLeaf (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Nat := leafSteps consts KK (lvL m a)

def muR (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) : Nat := measure (descriptorAt m a.desc) a.node .root
def muS (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Nat := measure (descriptorAt m a.desc) a.node .subtree
def muL (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Nat := measure (descriptorAt m a.desc) a.node .leaf

/-- The step of `ssz_subtree_root` (not proved yet): from the `EqualAt` of `ssz_level_leaf` on the
same node at every call memory that keeps the descriptor, the `EqualAt` of `ssz_subtree_root`. -/
def SubStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args), Ssz.Contract.SubtreeRoot.entry m a →
    subStack .riscv64 (lvS m a) ≤ b → b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine (b - 128)) mc ac) →
    EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine b) m a

/-- The joint statement below measure `n`. -/
def Joint (n : Nat) : Prop :=
  (∀ m a b, Ssz.Contract.LevelRoot.entry m a → muR m a < n → rootStack .riscv64 (lvR m a) ≤ b →
      b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine b) m a) ∧
  (∀ m a b, Ssz.Contract.SubtreeRoot.entry m a → muS m a < n → subStack .riscv64 (lvS m a) ≤ b →
      b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine b) m a) ∧
  (∀ m a b, Ssz.Contract.LevelLeaf.entry m a → muL m a < n → leafStack .riscv64 (lvL m a) ≤ b →
      b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine b) m a)

theorem rootSteps_mono' (c : StepConsts) (K : Nat) {l l' : Nat} (h : l ≤ l') : rootSteps c K l ≤ rootSteps c K l' := by
  induction l' with
  | zero => have : l = 0 := by omega
            subst this; exact le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge l (n + 1) with h' | h'
    · exact Nat.le_trans (ih (by omega)) (rootSteps_mono c K n)
    · have : l = n + 1 := by omega
      subst this; exact le_refl _

theorem stackBound_eq (m : Bytes) (aR : Ssz.Contract.LevelRoot.Args) (aS : Ssz.Contract.SubtreeRoot.Args)
    (aL : Ssz.Contract.LevelLeaf.Args) :
    Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m aR = Ssz.Contract.L0.recursiveStack .riscv64 ∧
    Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m aS = Ssz.Contract.L0.recursiveStack .riscv64 ∧
    Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m aL = Ssz.Contract.L0.recursiveStack .riscv64 :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The joint induction step.** -/
theorem joint_succ (hS : SubStep) (n : Nat) (ih : Joint n) : Joint (n + 1) := by
  obtain ⟨ihR, ihS, ihL⟩ := ih
  refine ⟨?_, ?_, ?_⟩
  · -- ssz_level_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := root_stack .riscv64 ent
    have eD : Ssz.Contract.LevelRoot.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hrs := stack_root_hash .riscv64 hl1
    have hrs2 := stack_root_sub .riscv64 hl1
    have hv := ent.1.1
    refine ssz_level_root.step ent (by simp only [frameRoot, hpStack] at hrs; unfold lvR at hb1; omega) hb2
      (sbS := sbSub) (fun mc r he hag => ?_) (fun mc r hag => ?_)
    · have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      refine ihS mc _ _ he ?_ ?_ ?_
      · show measure (descriptorAt mc a.desc) a.node .subtree < n
        unfold muR at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu ⊢
        rw [hw]; omega
      · show subStack .riscv64 (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
        rw [hlv]; unfold lvR at hb1; simp only [frameRoot] at hrs2; omega
      · have e1 : Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (stArgs a r) =
            Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    · show 51 + subSteps consts KK (levelsOf (descriptorAt mc a.desc) a.node) + ssz_hash_pair.steps ≤
        rootSteps consts KK (levelsOf (descriptorAt m a.desc) a.node)
      rw [levelsOf_agree hv hag a.node]
      have := steps_root_sub consts KK (levelsOf (descriptorAt m a.desc) a.node)
      simp only [consts] at this ⊢; omega
  · -- ssz_subtree_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := sub_stack .riscv64 ent
    have eD : Ssz.Contract.SubtreeRoot.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hss := stack_sub_leaf .riscv64 hl1
    have hv := ent.1.1
    refine hS b m a ent hb1 hb2 (fun mc ac he hd hn hag => ?_)
    have hw := workNeed_agree hv hag a.node
    have hlv := levelsOf_agree hv hag a.node
    refine ihL mc ac _ he ?_ ?_ ?_
    · show measure (descriptorAt mc ac.desc) ac.node .leaf < n
      rw [hd, hn]
      unfold muS at hmu
      simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu ⊢
      rw [hw]; omega
    · show leafStack .riscv64 (levelsOf (descriptorAt mc ac.desc) ac.node) ≤ b - 128
      rw [hd, hn, hlv]; unfold lvS at hb1; simp only [frameSub] at hss; omega
    · have e1 : Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac =
          Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a := rfl
      rw [e1]; omega
  · -- ssz_level_leaf
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := leaf_stack .riscv64 ent
    have eD : Ssz.Contract.LevelLeaf.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hlc := stack_leaf_child .riscv64 hl1
    have hv := ent.1.1
    have hL := ent.2.1
    have hk := ent.2.2.2.2.2.2.1
    refine ssz_level_leaf.step ent (by simp only [frameLeaf, clStack] at hlc; unfold lvL at hb1; omega) hb2
      (sbR := sbRoot) (K := rootSteps consts KK (lvL m a - 1)) (fun hm mc he hag => ?_) (fun hm mc hag => ?_) ?_
    · have hcl := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.desc a.node a.slot _ _ hv hL hm hk
      have hmeas := Ssz.Proofs.Reference.CallSite.Measure.measure_leaf_root m a.desc a.node a.slot _ _ hv hL hm hk
      have hw := workNeed_agree hv hag (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
      have hlv := levelsOf_agree hv hag (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
      have hsl := stack_leaf_root .riscv64 hcl
      refine ihR mc _ _ he ?_ ?_ ?_
      · show measure (descriptorAt mc a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root < n
        unfold muL at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu hmeas ⊢
        rw [hw]
        have : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
        rw [this]; omega
      · show rootStack .riscv64 (levelsOf (descriptorAt mc a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1) ≤ b - 96
        have ec : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
        rw [hlv, ec]; unfold lvL at hb1; simp only [frameLeaf] at hsl; omega
      · have e1 : Ssz.Contract.LevelRoot.spec.stackBound .riscv64 mc (ssz_level_leaf.rootArgs m a) =
            Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    · have hcl := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.desc a.node a.slot _ _ hv hL hm hk
      unfold sbRoot lvR
      have en : (ssz_level_leaf.rootArgs m a).node = (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
        simp only [ssz_level_leaf.rootArgs, Ssz.Proofs.Reference.CallSite.LeafCall.lrArgs]
      have ed : (ssz_level_leaf.rootArgs m a).desc = a.desc := by
        simp only [ssz_level_leaf.rootArgs, Ssz.Proofs.Reference.CallSite.LeafCall.lrArgs]
      rw [en, ed]
      have ec2 : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
      rw [levelsOf_agree hv hag, ec2]
      apply rootSteps_mono'
      unfold lvL; omega
    · unfold sbLeaf lvL
      obtain ⟨l, hl⟩ : ∃ l, levelsOf (descriptorAt m a.desc) a.node = l + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hl1).symm⟩
      rw [hl, Nat.add_sub_cancel]
      simp only [leafSteps, consts]
      omega

end Ssz.RISCV64.MerkleRec

namespace Ssz.RISCV64.MerkleRec

open Ssz.Layout
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.Proofs.Reference.CallSite.Bounds

theorem joint_all (hS : SubStep) : ∀ n, Joint n
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => joint_succ hS n (joint_all hS n)

/-- `ssz_level_root` `equal` at the contract's stack bound, given the step of `ssz_subtree_root`. -/
theorem equal_root (hS : SubStep) :
    Ssz.Contract.LevelRoot.spec.Equal .riscv64 sbRoot (Root.machine (Ssz.Contract.L0.recursiveStack .riscv64)) := by
  rw [MachineL.equal_iff]
  intro m a ent
  exact (joint_all hS (muR m a + 1)).1 m a _ ent (Nat.lt_succ_self _) (root_stack .riscv64 ent).2 (le_refl _)

/-- `ssz_subtree_root` `equal`, given its step. -/
theorem equal_sub (hS : SubStep) :
    Ssz.Contract.SubtreeRoot.spec.Equal .riscv64 sbSub (Sub.machine (Ssz.Contract.L0.recursiveStack .riscv64)) := by
  rw [MachineL.equal_iff]
  intro m a ent
  exact (joint_all hS (muS m a + 1)).2.1 m a _ ent (Nat.lt_succ_self _) (sub_stack .riscv64 ent).2 (le_refl _)

/-- `ssz_level_leaf` `equal`, given the step of `ssz_subtree_root`. -/
theorem equal_leaf (hS : SubStep) :
    Ssz.Contract.LevelLeaf.spec.Equal .riscv64 sbLeaf (Leaf.machine (Ssz.Contract.L0.recursiveStack .riscv64)) := by
  rw [MachineL.equal_iff]
  intro m a ent
  exact (joint_all hS (muL m a + 1)).2.2 m a _ ent (Nat.lt_succ_self _) (leaf_stack .riscv64 ent).2 (le_refl _)

end Ssz.RISCV64.MerkleRec
