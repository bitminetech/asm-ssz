import SszProofs.RISCV64.MerkleRecSteps

/-! The joint induction of `ssz_level_root`, `ssz_progressive_root`, `ssz_subtree_root` and
`ssz_level_leaf` on RISC-V, at the tight stack bounds `tR`, `tP`, `tS`, `tL` of `MerkleRecDefs`, with
the stack bound `b` as a parameter.

`Joint n`: for each of the four, every entry whose measure (`MeasureP.measure4`, `4 × workNeed + rank`)
is below `n`, and every `b` from the tight bound of the node's nesting up to the contract's bound,
the `EqualAt` of the contract at the general machine with stack bound `b` and the step bounds
`sbRoot`, `sbProg`, `sbSub`, `sbLeaf`. `joint` proves it for every `n` from the four steps of
`MerkleRecSteps`; `root_tight` and kin are the closed forms at any `b` (the loose forms are the same
theorems with a larger `b`), `equal_*_of` the contracts' `equal` at the constant bound. -/

namespace Ssz.RISCV64.MerkleRec

open Ssz.Layout
open Ssz.Contract (Isa)
open Ssz.RISCV64.Machine (Bytes)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Proofs.Reference.CallSite.MeasureP

/-- The induction statement. -/
def Joint (n : Nat) : Prop :=
  (∀ m a b, Ssz.Contract.LevelRoot.entry m a → muR m a < n → tR (lvR m a) ≤ b →
      b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine b) m a) ∧
  (∀ m a b, Ssz.Contract.ProgressiveRoot.entry m a → muP m a < n → tP (lvP m a) ≤ b →
      b ≤ Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbProg (Prog.machine b) m a) ∧
  (∀ m a b, Ssz.Contract.SubtreeRoot.entry m a → muS m a < n → tS (lvS m a) ≤ b →
      b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine b) m a) ∧
  (∀ m a b, Ssz.Contract.LevelLeaf.entry m a → muL m a < n → tL (lvL m a) ≤ b →
      b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine b) m a)

set_option maxHeartbeats 1000000 in
/-- The joint induction step. -/
theorem joint_succ (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep) (n : Nat)
    (ih : Joint n) : Joint (n + 1) := by
  obtain ⟨ihR, ihP, ihS, ihL⟩ := ih
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ssz_level_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := root_stackT ent
    have hv := ent.1.1
    have hl1' : 1 ≤ levelsOf (descriptorAt m a.desc) a.node := hl1
    have hb1' : tR (levelsOf (descriptorAt m a.desc) a.node) ≤ b := hb1
    refine rootS b m a ent hb1 hb2 (fun mc r he hag => ?_) (fun mc r he hag => ?_)
    · have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      have h1 := measure4_root_sub (descriptorAt m a.desc) a.node
      have h2 := stackT_root_sub hl1'
      refine ihS mc _ (b - 144) he ?_ ?_ ?_
      · show measure4 (descriptorAt mc a.desc) a.node .subtree < n
        rw [measure4_congr .subtree hw]
        unfold muR at hmu; omega
      · show tS (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
        rw [hlv]; omega
      · have e1 : Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc
            (Ssz.Proofs.Reference.CallSite.LevelRootCall.stArgs a r) =
            Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    · have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      have h1 := measure4_root_prog (descriptorAt m a.desc) a.node
      have h2 := stackT_root_prog hl1'
      refine ihP mc _ (b - 144) he ?_ ?_ ?_
      · show measure4 (descriptorAt mc a.desc) a.node .progressive < n
        rw [measure4_congr .progressive hw]
        unfold muR at hmu; omega
      · show tP (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
        rw [hlv]; omega
      · have e1 : Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 mc
            (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) =
            Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
  · -- ssz_progressive_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := prog_stackT ent
    have hv := ent.1.1
    have hl1' : 1 ≤ levelsOf (descriptorAt m a.desc) a.node := hl1
    have hb1' : tP (levelsOf (descriptorAt m a.desc) a.node) ≤ b := hb1
    refine progS b m a ent hb1 hb2 (fun mc r t he hag => ?_)
    have hw := workNeed_agree hv hag a.node
    have hlv := levelsOf_agree hv hag a.node
    have h1 := measure4_prog_sub (descriptorAt m a.desc) a.node
    have h2 := stackT_prog_sub hl1'
    refine ihS mc _ (b - 144) he ?_ ?_ ?_
    · show measure4 (descriptorAt mc a.desc) a.node .subtree < n
      rw [measure4_congr .subtree hw]
      unfold muP at hmu; omega
    · show tS (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
      rw [hlv]; omega
    · have e1 : Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc
          (Ssz.Proofs.Reference.CallSite.ProgressiveCall.stArgs a r t) =
          Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 m a := rfl
      rw [e1]; omega
  · -- ssz_subtree_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := sub_stackT ent
    have hv := ent.1.1
    have hl1' : 1 ≤ levelsOf (descriptorAt m a.desc) a.node := hl1
    have hb1' : tS (levelsOf (descriptorAt m a.desc) a.node) ≤ b := hb1
    refine subS b m a ent hb1 hb2 (fun mc ac he hd hn hag => ?_)
    have hw := workNeed_agree hv hag a.node
    have hlv := levelsOf_agree hv hag a.node
    have h1 := measure4_sub_leaf (descriptorAt m a.desc) a.node
    have h2 := stackT_sub_leaf hl1'
    refine ihL mc ac (b - 128) he ?_ ?_ ?_
    · show measure4 (descriptorAt mc ac.desc) ac.node .leaf < n
      rw [hd, hn, measure4_congr .leaf hw]
      unfold muS at hmu; omega
    · show tL (levelsOf (descriptorAt mc ac.desc) ac.node) ≤ b - 128
      rw [hd, hn, hlv]; omega
    · have e1 : Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac =
          Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a := rfl
      rw [e1]; omega
  · -- ssz_level_leaf
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := leaf_stackT ent
    have hv := ent.1.1
    have hL := ent.2.1
    have hk := ent.2.2.2.2.2.2.1
    have hb1' : tL (levelsOf (descriptorAt m a.desc) a.node) ≤ b := hb1
    refine leafS b m a ent hb1 hb2 (fun hm hg mc he hag => ?_)
    have hcl : levelsOf (descriptorAt m a.desc) (LeafCall.childOf m a).1 + 1 ≤
        levelsOf (descriptorAt m a.desc) a.node :=
      Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.desc a.node a.slot _ _ hv hL hm hk hg
    have hmeas : measure4 (descriptorAt m a.desc) (LeafCall.childOf m a).1 .root <
        measure4 (descriptorAt m a.desc) a.node .leaf :=
      Ssz.Proofs.Reference.CallSite.Measure.measure4_leaf_root m a.desc a.node a.slot _ _ hv hL hm hk hg
    have hw := workNeed_agree hv hag (LeafCall.childOf m a).1
    have hlv := levelsOf_agree hv hag (LeafCall.childOf m a).1
    have hsl := stackT_leaf_root hcl
    refine ihR mc _ (b - 96) he ?_ ?_ ?_
    · show measure4 (descriptorAt mc a.desc) (LeafCall.childOf m a).1 .root < n
      rw [measure4_congr .root hw]
      unfold muL at hmu; omega
    · show tR (levelsOf (descriptorAt mc a.desc) (LeafCall.childOf m a).1) ≤ b - 96
      rw [hlv]; omega
    · have e1 : Ssz.Contract.LevelRoot.spec.stackBound .riscv64 mc (leafRootArgs m a) =
          Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a := rfl
      rw [e1]; omega

theorem joint (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep) : ∀ n, Joint n
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => joint_succ rootS progS subS leafS n (joint rootS progS subS leafS n)

/-! The closed forms: the stack bound `b` is any value from the tight bound to the contract's. -/

theorem root_tight (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    {m : Bytes} {a : Ssz.Contract.LevelRoot.Args} {b : Nat} (ent : Ssz.Contract.LevelRoot.entry m a)
    (h1 : tR (lvR m a) ≤ b) (h2 : b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine b) m a :=
  (joint rootS progS subS leafS (muR m a + 1)).1 m a b ent (Nat.lt_succ_self _) h1 h2

theorem prog_tight (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    {m : Bytes} {a : Ssz.Contract.ProgressiveRoot.Args} {b : Nat} (ent : Ssz.Contract.ProgressiveRoot.entry m a)
    (h1 : tP (lvP m a) ≤ b) (h2 : b ≤ Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbProg (Prog.machine b) m a :=
  (joint rootS progS subS leafS (muP m a + 1)).2.1 m a b ent (Nat.lt_succ_self _) h1 h2

theorem sub_tight (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    {m : Bytes} {a : Ssz.Contract.SubtreeRoot.Args} {b : Nat} (ent : Ssz.Contract.SubtreeRoot.entry m a)
    (h1 : tS (lvS m a) ≤ b) (h2 : b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine b) m a :=
  (joint rootS progS subS leafS (muS m a + 1)).2.2.1 m a b ent (Nat.lt_succ_self _) h1 h2

theorem leaf_tight (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    {m : Bytes} {a : Ssz.Contract.LevelLeaf.Args} {b : Nat} (ent : Ssz.Contract.LevelLeaf.entry m a)
    (h1 : tL (lvL m a) ≤ b) (h2 : b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine b) m a :=
  (joint rootS progS subS leafS (muL m a + 1)).2.2.2 m a b ent (Nat.lt_succ_self _) h1 h2

/-- `ssz_level_root` against its contract (the constant bound), from the four steps. -/
theorem equal_root_of (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep) :
    Ssz.Contract.LevelRoot.spec.Equal .riscv64 sbRoot
      (Root.machine (Ssz.Contract.L0.recursiveStack .riscv64)) := by
  rw [MachineL.equal_iff]
  intro m a ent
  exact root_tight rootS progS subS leafS ent (root_stackT ent).2 (le_refl _)

theorem equal_prog_of (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep) :
    Ssz.Contract.ProgressiveRoot.spec.Equal .riscv64 sbProg
      (Prog.machine (Ssz.Contract.L0.recursiveStack .riscv64)) := by
  rw [MachineL.equal_iff]
  intro m a ent
  exact prog_tight rootS progS subS leafS ent (prog_stackT ent).2 (le_refl _)

theorem equal_sub_of (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep) :
    Ssz.Contract.SubtreeRoot.spec.Equal .riscv64 sbSub
      (Sub.machine (Ssz.Contract.L0.recursiveStack .riscv64)) := by
  rw [MachineL.equal_iff]
  intro m a ent
  exact sub_tight rootS progS subS leafS ent (sub_stackT ent).2 (le_refl _)

theorem equal_leaf_of (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep) :
    Ssz.Contract.LevelLeaf.spec.Equal .riscv64 sbLeaf
      (Leaf.machine (Ssz.Contract.L0.recursiveStack .riscv64)) := by
  rw [MachineL.equal_iff]
  intro m a ent
  exact leaf_tight rootS progS subS leafS ent (leaf_stackT ent).2 (le_refl _)

end Ssz.RISCV64.MerkleRec
