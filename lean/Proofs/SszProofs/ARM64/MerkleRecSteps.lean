import SszProofs.ARM64.MerkleRecDefs

/-!
The statements of the steps of the joint induction over `ssz_level_root`, `ssz_progressive_root`,
`ssz_subtree_root` and `ssz_level_leaf` (MerkleRec), with the measure `MeasureP.measure4` of
`CallSiteProgressiveMeasure`. Each step takes the `EqualAt` of its recursive callees at a smaller
measure; the machine proofs of each function prove its step (`rootStep`, `progStep`, `subStep`,
`leafStep`) and `MerkleRec.joint` ties them.
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract Ssz.Proofs.Reference.CallSite.MeasureP

/-- The step of `ssz_level_root`: from the `ssz_subtree_root` and `ssz_progressive_root` calls at a
smaller measure. -/
def RootStep : Prop :=
  ∀ e m a, LevelRoot.entry m a → rootM.admissible e m a →
    (∀ e' m' a', SubtreeRoot.entry m' a' →
      measure4 (SubtreeRoot.D m' a') a'.node .subtree < measure4 (LevelRoot.D m a) a.node .root →
      subM.admissible e' m' a' → EqualAt subSpec stSub subM e' m' a') →
    (∀ e' m' a', ProgressiveRoot.entry m' a' →
      measure4 (ProgressiveRoot.D m' a') a'.node .progressive < measure4 (LevelRoot.D m a) a.node .root →
      progM.admissible e' m' a' → EqualAt progSpec stProg progM e' m' a') →
    EqualAt rootSpec stRoot rootM e m a

/-- The step of `ssz_progressive_root`: from the `ssz_subtree_root` calls at a smaller measure. -/
def ProgStep : Prop :=
  ∀ e m a, ProgressiveRoot.entry m a → progM.admissible e m a →
    (∀ e' m' a', SubtreeRoot.entry m' a' →
      measure4 (SubtreeRoot.D m' a') a'.node .subtree < measure4 (ProgressiveRoot.D m a) a.node .progressive →
      subM.admissible e' m' a' → EqualAt subSpec stSub subM e' m' a') →
    EqualAt progSpec stProg progM e m a

/-- The step of `ssz_subtree_root`: from the leaf calls at a smaller measure. -/
def SubStep : Prop :=
  ∀ e m a, SubtreeRoot.entry m a → subM.admissible e m a →
    (∀ e' m' a', LevelLeaf.entry m' a' →
      measure4 (LevelLeaf.D m' a') a'.node .leaf < measure4 (SubtreeRoot.D m a) a.node .subtree →
      leafM.admissible e' m' a' → EqualAt leafSpec stLeaf leafM e' m' a') →
    EqualAt subSpec stSub subM e m a

/-- The step of `ssz_level_leaf`: from the child root call at a smaller measure. -/
def LeafStep : Prop :=
  ∀ e m a, LevelLeaf.entry m a → leafM.admissible e m a →
    (∀ e' m' a', LevelRoot.entry m' a' →
      measure4 (LevelRoot.D m' a') a'.node .root < measure4 (LevelLeaf.D m a) a.node .leaf →
      rootM.admissible e' m' a' → EqualAt rootSpec stRoot rootM e' m' a') →
    EqualAt leafSpec stLeaf leafM e m a

end Ssz.ARM64.MerkleRec
