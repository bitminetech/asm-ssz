import SszProofs.RISCV64.MerkleRecDefs

/-! The statements of the steps of the joint induction over `ssz_level_root`, `ssz_progressive_root`,
`ssz_subtree_root` and `ssz_level_leaf` on RISC-V, at the tight stack bounds, with the stack bound `b`
as a parameter. Each step takes the `EqualAt` of its recursive callees (at `b` minus the caller's frame,
at every call memory that keeps the descriptor bytes). `MerkleRecMain` proves each from the member's
`step` theorem; `MerkleRec.joint` ties them. -/

namespace Ssz.RISCV64.MerkleRec

open Ssz.Layout
open Ssz.RISCV64.Machine (Bytes)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.Proofs.Reference.Frame (AgreeOn)

/-- `ssz_level_root` from `ssz_subtree_root` (depth below 64) and `ssz_progressive_root` (depth 64). -/
def RootStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelRoot.Args), Ssz.Contract.LevelRoot.entry m a →
    tR (lvR m a) ≤ b → b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a →
    (∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (Ssz.Proofs.Reference.CallSite.LevelRootCall.stArgs a r) →
      AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine (b - 144)) mc
        (Ssz.Proofs.Reference.CallSite.LevelRootCall.stArgs a r)) →
    (∀ mc r, Ssz.Contract.ProgressiveRoot.entry mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) →
      AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbProg (Prog.machine (b - 144)) mc
        (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r)) →
    EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine b) m a

/-- `ssz_progressive_root` from `ssz_subtree_root` on the same node. -/
def ProgStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.ProgressiveRoot.Args), Ssz.Contract.ProgressiveRoot.entry m a →
    tP (lvP m a) ≤ b → b ≤ Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 m a →
    (∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.stArgs a r t) →
      AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine (b - 144)) mc
        (Ssz.Proofs.Reference.CallSite.ProgressiveCall.stArgs a r t)) →
    EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbProg (Prog.machine b) m a

/-- `ssz_subtree_root` from `ssz_level_leaf` on the same node. -/
def SubStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args), Ssz.Contract.SubtreeRoot.entry m a →
    tS (lvS m a) ≤ b → b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine (b - 128)) mc ac) →
    EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine b) m a

/-- `ssz_level_leaf` from `ssz_level_root` on the child (a leaf that is neither packed nor a gap). -/
def LeafStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry m a →
    tL (lvL m a) ≤ b → b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a →
    ((Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked →
      Ssz.Reference.childGap (descriptorAt m a.desc) (Ssz.Contract.LevelLeaf.L m a) (Ssz.Contract.LevelLeaf.idx m a) = false →
      ∀ mc, Ssz.Contract.LevelRoot.entry mc (leafRootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine (b - 96)) mc (leafRootArgs m a)) →
    EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine b) m a

end Ssz.RISCV64.MerkleRec
