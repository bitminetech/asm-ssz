import SszProofs.RISCV64.MerkleRec
import SszProofs.RISCV64.ssz_level_root.StepP
import SszProofs.RISCV64.ssz_progressive_root.StepP
import SszProofs.RISCV64.ssz_subtree_root.Main
import SszProofs.RISCV64.ssz_level_leaf.Main

/-! The four recursive Merkle functions against their contracts on RISC-V, with no hypothesis: the joint
induction of `MerkleRec` with the proved steps `ssz_level_root.rootStep`, `ssz_progressive_root.progStep`,
`ssz_subtree_root.subStep` (from `ssz_subtree_root.step`) and `ssz_level_leaf.leafStep` (from
`ssz_level_leaf.step`).

- `MerkleRecMain.root_tight`, `prog_tight`, `sub_tight`, `leaf_tight`: `EqualAt` at any stack bound `b` from
  the TIGHT bound of the node's nesting (`tR (lvR m a)`, `tP`, `tS`, `tL`) up to the contract's bound.
- `ssz_*.equal`: the contracts' `Equal` at the constant bound `Ssz.Contract.L0.recursiveStack`. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Ssz.Layout
open Ssz.RISCV64.Machine (Bytes)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (leafStepsP rootStepsP)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.RISCV64.MachineL (EqualAt)

/-- The step of `ssz_subtree_root` for the joint induction. -/
theorem subStep : MerkleRec.SubStep := by
  intro b m a ent hb1 hb2 eqL
  obtain ⟨hl1, -⟩ := MerkleRec.sub_stackT ent
  have hv := ent.1.1
  have hb1' : MerkleRec.tS (MerkleRec.lvS m a) ≤ b := hb1
  have hb : 128 + 576 ≤ b := by unfold MerkleRec.tS at hb1'; omega
  refine step ent hb hb2 (sbL := MerkleRec.sbLeaf) eqL
    (KL := leafStepsP MerkleRec.cst MerkleRec.KK (MerkleRec.lvS m a)) (fun mc ac hd hn hag => ?_)
    (sbS := MerkleRec.sbSub) ?_
  · have hlv := MerkleRec.levelsOf_agree hv hag a.node
    show leafStepsP MerkleRec.cst MerkleRec.KK (levelsOf (descriptorAt mc ac.desc) ac.node) ≤
      leafStepsP MerkleRec.cst MerkleRec.KK (MerkleRec.lvS m a)
    rw [hd, hn, hlv]
    exact Nat.le_refl _
  · exact Nat.le_of_eq rfl

end Ssz.RISCV64.ssz_subtree_root

namespace Ssz.RISCV64.ssz_level_leaf

open Ssz.Layout
open Ssz.RISCV64.Machine (Bytes)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (leafStepsP rootStepsP rootStepsP_mono)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

theorem rootSteps_le (c : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.StepConstsP) (K : Nat) {l₁ l₂ : Nat}
    (h : l₁ ≤ l₂) : rootStepsP c K l₁ ≤ rootStepsP c K l₂ := by
  induction l₂ with
  | zero =>
    have : l₁ = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases hn : l₁ ≤ n
    · exact Nat.le_trans (ih hn) (rootStepsP_mono c K n)
    · have : l₁ = n + 1 := by omega
      subst this; exact Nat.le_refl _

set_option maxHeartbeats 2000000 in
/-- The step of `ssz_level_leaf` for the joint induction. -/
theorem leafStep : MerkleRec.LeafStep := by
  intro b m a ent hb1 hb2 eqR
  obtain ⟨hl1, -⟩ := MerkleRec.leaf_stackT ent
  have hv := ent.1.1
  have hb1' : MerkleRec.tL (MerkleRec.lvL m a) ≤ b := hb1
  have hb : 96 + 128 ≤ b := by unfold MerkleRec.tL at hb1'; omega
  obtain ⟨l, hl⟩ : ∃ l, MerkleRec.lvL m a = l + 1 := ⟨MerkleRec.lvL m a - 1, by omega⟩
  refine step ent hb hb2 (sbR := MerkleRec.sbRoot) eqR (K := rootStepsP MerkleRec.cst MerkleRec.KK l)
    (fun hm hg mc hag => ?_) (sbL := MerkleRec.sbLeaf) ⟨?_, ?_⟩
  · have hcl : levelsOf (descriptorAt m a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 + 1 ≤
        levelsOf (descriptorAt m a.desc) a.node :=
      Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.desc a.node a.slot _ _ hv ent.2.1 hm
        ent.2.2.2.2.2.2.1 hg
    have hlv := MerkleRec.levelsOf_agree hv hag (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
    have hn : (rootArgs m a).node = (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := rfl
    have hd : (rootArgs m a).desc = a.desc := rfl
    unfold MerkleRec.sbRoot MerkleRec.lvR
    rw [hn, hd, hlv]
    refine rootSteps_le _ _ ?_
    have : MerkleRec.lvL m a = levelsOf (descriptorAt m a.desc) a.node := rfl
    omega
  · show 720 ≤ leafStepsP MerkleRec.cst MerkleRec.KK (MerkleRec.lvL m a)
    rw [hl]
    show 720 ≤ 120 + 600 + MerkleRec.cst.cl + rootStepsP MerkleRec.cst MerkleRec.KK l
    have : MerkleRec.cst.cl = 400 + 11 * 2 ^ 64 := rfl
    omega
  · show 720 + (400 + 11 * 2 ^ 64) + rootStepsP MerkleRec.cst MerkleRec.KK l ≤
      leafStepsP MerkleRec.cst MerkleRec.KK (MerkleRec.lvL m a)
    rw [hl]
    show _ ≤ 120 + 600 + MerkleRec.cst.cl + rootStepsP MerkleRec.cst MerkleRec.KK l
    have : MerkleRec.cst.cl = 400 + 11 * 2 ^ 64 := rfl
    omega

end Ssz.RISCV64.ssz_level_leaf

namespace Ssz.RISCV64.MerkleRecMain

open Ssz.RISCV64.Machine (Bytes)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.MerkleRec

theorem root_tight {m : Bytes} {a : Ssz.Contract.LevelRoot.Args} {b : Nat} (ent : Ssz.Contract.LevelRoot.entry m a)
    (h1 : tR (lvR m a) ≤ b) (h2 : b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine b) m a :=
  MerkleRec.root_tight Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep ent h1 h2

theorem prog_tight {m : Bytes} {a : Ssz.Contract.ProgressiveRoot.Args} {b : Nat}
    (ent : Ssz.Contract.ProgressiveRoot.entry m a) (h1 : tP (lvP m a) ≤ b)
    (h2 : b ≤ Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbProg (Prog.machine b) m a :=
  MerkleRec.prog_tight Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep ent h1 h2

theorem sub_tight {m : Bytes} {a : Ssz.Contract.SubtreeRoot.Args} {b : Nat}
    (ent : Ssz.Contract.SubtreeRoot.entry m a) (h1 : tS (lvS m a) ≤ b)
    (h2 : b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine b) m a :=
  MerkleRec.sub_tight Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep ent h1 h2

theorem leaf_tight {m : Bytes} {a : Ssz.Contract.LevelLeaf.Args} {b : Nat}
    (ent : Ssz.Contract.LevelLeaf.entry m a) (h1 : tL (lvL m a) ≤ b)
    (h2 : b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine b) m a :=
  MerkleRec.leaf_tight Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep ent h1 h2

end Ssz.RISCV64.MerkleRecMain

namespace Ssz.RISCV64.ssz_level_root
/-- `ssz_level_root` meets its contract on RISC-V. -/
theorem equal : Ssz.Contract.LevelRoot.spec.Equal .riscv64 MerkleRec.sbRoot
    (MerkleRec.Root.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.equal_root_of rootStep Ssz.RISCV64.ssz_progressive_root.progStep Ssz.RISCV64.ssz_subtree_root.subStep
    Ssz.RISCV64.ssz_level_leaf.leafStep
end Ssz.RISCV64.ssz_level_root

namespace Ssz.RISCV64.ssz_progressive_root
/-- `ssz_progressive_root` meets its contract on RISC-V. -/
theorem equal : Ssz.Contract.ProgressiveRoot.spec.Equal .riscv64 MerkleRec.sbProg
    (MerkleRec.Prog.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.equal_prog_of Ssz.RISCV64.ssz_level_root.rootStep progStep Ssz.RISCV64.ssz_subtree_root.subStep
    Ssz.RISCV64.ssz_level_leaf.leafStep
end Ssz.RISCV64.ssz_progressive_root

namespace Ssz.RISCV64.ssz_subtree_root
/-- `ssz_subtree_root` meets its contract on RISC-V. -/
theorem equal : Ssz.Contract.SubtreeRoot.spec.Equal .riscv64 MerkleRec.sbSub
    (MerkleRec.Sub.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.equal_sub_of Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep subStep
    Ssz.RISCV64.ssz_level_leaf.leafStep
end Ssz.RISCV64.ssz_subtree_root

namespace Ssz.RISCV64.ssz_level_leaf
/-- `ssz_level_leaf` meets its contract on RISC-V. -/
theorem equal : Ssz.Contract.LevelLeaf.spec.Equal .riscv64 MerkleRec.sbLeaf
    (MerkleRec.Leaf.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.equal_leaf_of Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    Ssz.RISCV64.ssz_subtree_root.subStep leafStep
end Ssz.RISCV64.ssz_level_leaf
