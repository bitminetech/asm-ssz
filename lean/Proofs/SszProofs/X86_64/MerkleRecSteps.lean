import SszProofs.X86_64.MerkleRecDefs

/-!
The statements of the steps of the joint induction over `ssz_level_leaf`, `ssz_subtree_root`,
`ssz_progressive_root` and `ssz_level_root` on x86-64 (MerkleRec).

Each step is generic over the machine's own stack bound `b` and step bound `sb` (any functions
with the `big` lower bound and the step inequality `hT`) and takes the `EqualAt` of its callee at
every call memory that the call site's `Setup` allows (`LeafRootOk`, `SubLeafOk`, `RootSubOk`,
`RootProgOk`, `ProgSubOk`: the callee's `EqualAt` under ITS bound functions, its stack bound plus
the caller's frame at most the caller's bound `N`, its step bound at most `T`). The ISA's
machine proof of each function proves its step (`leafStep`, `subStep`, `progStep`, `rootStep`);
`MerkleRec.joint` ties them at the tight bounds of `MerkleRecDefs`.

The step inequalities `hT` use the constants `cst` and `K` of `MerkleRecDefs` (the shape of
`ProgressiveBounds.leafStepsP/subBody/progBody/rootStepsP`); the machine proof shows its own count
`<=` that, from the u64 bounds of the counts and indices (`u64_lt`).
-/

namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Reference
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveBounds

/-- What the induction gives for the `ssz_level_root` call of a leaf that is a value (not a gap). -/
def LeafRootOk (m : Bytes) (a : LevelLeaf.Args) (N T : Nat) (bR' sbR' : Bytes → LevelRoot.Args → Nat) : Prop :=
  ∀ mc, childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false → LeafCall.RootSetup m mc a →
    LocalCall.EqualAt (withBC LevelRoot.spec bR') .x86_64 sbR' (Root.machineAt bR') mc
      (LeafCall.lrArgs a (LeafCall.childOf m a).1 (LeafCall.childOf m a).2) ∧
    bR' mc (LeafCall.lrArgs a (LeafCall.childOf m a).1 (LeafCall.childOf m a).2) + 64 ≤ N ∧
    sbR' mc (LeafCall.lrArgs a (LeafCall.childOf m a).1 (LeafCall.childOf m a).2) ≤ T

/-- What the induction gives for the `ssz_level_leaf` call of `ssz_subtree_root`. -/
def SubLeafOk (m : Bytes) (a : SubtreeRoot.Args) (N T : Nat) (bL' sbL' : Bytes → LevelLeaf.Args → Nat) : Prop :=
  ∀ mc x k, SubtreeCall.LeafSetup m mc a x k →
    LocalCall.EqualAt (withBC LevelLeaf.spec bL') .x86_64 sbL' (Leaf.machineAt bL') mc (SubtreeCall.leafArgs m a x) ∧
    bL' mc (SubtreeCall.leafArgs m a x) + 128 ≤ N ∧ sbL' mc (SubtreeCall.leafArgs m a x) ≤ T

/-- What the induction gives for the `ssz_subtree_root` call of `ssz_progressive_root`. -/
def ProgSubOk (m : Bytes) (a : ProgressiveRoot.Args) (N T : Nat) (bS' sbS' : Bytes → SubtreeRoot.Args → Nat) : Prop :=
  ∀ mc r t lo d, ProgressiveCall.SubSetup m mc a r t lo d →
    LocalCall.EqualAt (withBC SubtreeRoot.spec bS') .x86_64 sbS' (Sub.machineAt bS') mc (ProgressiveCall.stArgs a r t) ∧
    bS' mc (ProgressiveCall.stArgs a r t) + 128 ≤ N ∧ sbS' mc (ProgressiveCall.stArgs a r t) ≤ T

/-- What the induction gives for the `ssz_subtree_root` call of `ssz_level_root` (depth below 64). -/
def RootSubOk (m : Bytes) (a : LevelRoot.Args) (N T : Nat) (bS' sbS' : Bytes → SubtreeRoot.Args → Nat) : Prop :=
  ∀ mc r, LevelRootCall.RangeSetup m mc a r → (LevelRoot.L m a).depth ≠ depthSpine →
    LocalCall.EqualAt (withBC SubtreeRoot.spec bS') .x86_64 sbS' (Sub.machineAt bS') mc (LevelRootCall.stArgs a r) ∧
    bS' mc (LevelRootCall.stArgs a r) + 112 ≤ N ∧ sbS' mc (LevelRootCall.stArgs a r) ≤ T

/-- What the induction gives for the `ssz_progressive_root` call of `ssz_level_root` (depth 64). -/
def RootProgOk (m : Bytes) (a : LevelRoot.Args) (N T : Nat) (bP' sbP' : Bytes → ProgressiveRoot.Args → Nat) : Prop :=
  ∀ mc r, LevelRootCall.ProgSetup m mc a r → (LevelRoot.L m a).depth = depthSpine →
    LocalCall.EqualAt (withBC ProgressiveRoot.spec bP') .x86_64 sbP' (Prog.machineAt bP') mc (ProgressiveCall.prArgs a r) ∧
    bP' mc (ProgressiveCall.prArgs a r) + 112 ≤ N ∧ sbP' mc (ProgressiveCall.prArgs a r) ≤ T

/-- The step of `ssz_level_leaf`: `T` bounds the steps of its `ssz_level_root` call (a leaf that is a
value; a packed leaf and a gap call nothing). -/
def LeafStep : Prop :=
  ∀ (b sb : Bytes → LevelLeaf.Args → Nat) (m : Bytes) (a : LevelLeaf.Args), LevelLeaf.entry m a → 168 ≤ b m a →
    ∀ (T : Nat) (bR sbR : Bytes → LevelRoot.Args → Nat),
      ((LevelLeaf.L m a).mode ≠ modePacked → LeafRootOk m a (b m a) T bR sbR) →
      cst.leaf + cst.packed + cst.cl + T ≤ sb m a →
      LocalCall.EqualAt (withBC LevelLeaf.spec b) .x86_64 sb (Leaf.machineAt b) m a

/-- The step of `ssz_subtree_root`: `T` bounds the steps of each `ssz_level_leaf` call. -/
def SubStep : Prop :=
  ∀ (b sb : Bytes → SubtreeRoot.Args → Nat) (m : Bytes) (a : SubtreeRoot.Args), SubtreeRoot.entry m a → 704 ≤ b m a →
    ∀ (T : Nat) (bL sbL : Bytes → LevelLeaf.Args → Nat),
      SubLeafOk m a (b m a) T bL sbL →
      cst.sub + K * (T + cst.loop) + (K + 64) * (cst.hp + cst.hash) ≤ sb m a →
      LocalCall.EqualAt (withBC SubtreeRoot.spec b) .x86_64 sb (Sub.machineAt b) m a

/-- The step of `ssz_progressive_root`: `T` bounds the steps of each `ssz_subtree_root` call. -/
def ProgStep : Prop :=
  ∀ (b sb : Bytes → ProgressiveRoot.Args → Nat) (m : Bytes) (a : ProgressiveRoot.Args), ProgressiveRoot.entry m a →
    704 ≤ b m a → ∀ (T : Nat) (bS sbS : Bytes → SubtreeRoot.Args → Nat),
      ProgSubOk m a (b m a) T bS sbS →
      cst.prog + 33 * (cst.spine + T + cst.hp + cst.hash) ≤ sb m a →
      LocalCall.EqualAt (withBC ProgressiveRoot.spec b) .x86_64 sb (Prog.machineAt b) m a

/-- The step of `ssz_level_root`: `TS` and `TP` bound the steps of its `ssz_subtree_root` call (depth
below 64) and its `ssz_progressive_root` call (depth 64). -/
def RootStep : Prop :=
  ∀ (b sb : Bytes → LevelRoot.Args → Nat) (m : Bytes) (a : LevelRoot.Args), LevelRoot.entry m a → 688 ≤ b m a →
    ∀ (TS TP : Nat) (bS sbS : Bytes → SubtreeRoot.Args → Nat) (bP sbP : Bytes → ProgressiveRoot.Args → Nat),
      RootSubOk m a (b m a) TS bS sbS → RootProgOk m a (b m a) TP bP sbP →
      cst.root + cst.hp + cst.af + TS + TP ≤ sb m a →
      LocalCall.EqualAt (withBC LevelRoot.spec b) .x86_64 sb (Root.machineAt b) m a

end Ssz.X86_64.MerkleRec
