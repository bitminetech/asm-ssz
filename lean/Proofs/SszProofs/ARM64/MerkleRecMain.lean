import SszProofs.ARM64.MerkleRecLeaf
import SszProofs.ARM64.ssz_subtree_root.Equal

/-!
The three recursive Merkle helpers against their contracts, with no hypothesis: the
joint induction of `MerkleRec` with the steps of `ssz_level_root` (`root_step`),
`ssz_subtree_root` (`subStep`) and `ssz_level_leaf` (`leafStep`), lifted from the
cumulative stack bounds to the contracts' constant bound with `equalAt_lift`.

Step bounds: `MerkleRec.stRoot`, `stSub`, `stLeaf` (CallSiteBounds `rootSteps`,
`subSteps`, `leafSteps` over the type's nesting `levelsOf`).
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

/-- `ssz_subtree_root` against its contract, from the two other steps. -/
theorem equal_sub_of (subStep : SubStep) (leafStep : LeafStep) :
    SubtreeRoot.spec.Equal .arm64 stSub (machine SubtreeRoot.spec 5920 subArgs) := by
  intro e m a he adm
  have hB := (sub_stack .arm64 he).2
  exact equalAt_lift (B := fun m a => subStack .arm64 (subLv m a)) adm hB names_sub_sub (Nat.le_refl _)
    ((joint subStep leafStep _).2.1 _ m a he (Nat.lt_succ_self _) (adm_lift adm hB))

/-- `ssz_level_leaf` against its contract, from the two other steps. -/
theorem equal_leaf_of (subStep : SubStep) (leafStep : LeafStep) :
    LevelLeaf.spec.Equal .arm64 stLeaf (machine LevelLeaf.spec 5536 leafArgs) := by
  intro e m a he adm
  have hB := (leaf_stack .arm64 he).2
  exact equalAt_lift (B := fun m a => leafStack .arm64 (leafLv m a)) adm hB names_sub_leaf (Nat.le_refl _)
    ((joint subStep leafStep _).2.2 _ m a he (Nat.lt_succ_self _) (adm_lift adm hB))

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.ssz_level_root

open Ssz.Contract Ssz.ARM64.Contract

/-- `ssz_level_root` meets its contract on ARM64. -/
theorem equal : LevelRoot.spec.Equal .arm64 MerkleRec.stRoot (machine LevelRoot.spec 5760 MerkleRec.rootArgs) :=
  MerkleRec.equal_root_of Ssz.ARM64.ssz_subtree_root.subStep Ssz.ARM64.ssz_level_leaf.leafStep

end Ssz.ARM64.ssz_level_root

namespace Ssz.ARM64.ssz_subtree_root

open Ssz.Contract Ssz.ARM64.Contract

/-- `ssz_subtree_root` meets its contract on ARM64. -/
theorem equal : SubtreeRoot.spec.Equal .arm64 MerkleRec.stSub (machine SubtreeRoot.spec 5920 MerkleRec.subArgs) :=
  MerkleRec.equal_sub_of subStep Ssz.ARM64.ssz_level_leaf.leafStep

end Ssz.ARM64.ssz_subtree_root

namespace Ssz.ARM64.ssz_level_leaf

open Ssz.Contract Ssz.ARM64.Contract

/-- `ssz_level_leaf` meets its contract on ARM64. -/
theorem equal : LevelLeaf.spec.Equal .arm64 MerkleRec.stLeaf (machine LevelLeaf.spec 5536 MerkleRec.leafArgs) :=
  MerkleRec.equal_leaf_of Ssz.ARM64.ssz_subtree_root.subStep leafStep

end Ssz.ARM64.ssz_level_leaf
