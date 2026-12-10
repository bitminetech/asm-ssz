import SszProofs.ARM64.MerkleRec
import SszProofs.ARM64.ssz_level_root.Equal
import SszProofs.ARM64.ssz_progressive_root.Final
import SszProofs.ARM64.ssz_subtree_root.Equal
import SszProofs.ARM64.ssz_level_leaf.Equal

/-!
The four recursive Merkle functions against their contracts, with no hypothesis: the joint
induction of `MerkleRec` with the proved steps `ssz_level_root.rootStep`,
`ssz_progressive_root.progStep`, `ssz_subtree_root.subStep`, `ssz_level_leaf.leafStep`.

- `MerkleRec.root_tight`, `prog_tight`, `sub_tight`, `leaf_tight`: `EqualAt` at the TIGHT stack bounds
  `tR l`, `tP l`, `tS l`, `tL l` (`MerkleRecDefs`) for every entry whose environment is admissible for the
  tight machine (`rootM`, `progM`, `subM`, `leafM`). `ssz_hash_tree_root` and `ssz_build_proof` use these
  with `MerkleRec.adm_lift` (an entry admissible at the contract's bound is admissible at the tight one).
- `ssz_*.equal`: the contracts' `Equal` at the contracts' constant bound, by `equalAt_lift`.
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract

theorem root_tight : ∀ e m a, LevelRoot.entry m a → rootM.admissible e m a → EqualAt rootSpec stRoot rootM e m a :=
  fun e m a he adm => (joint Ssz.ARM64.ssz_level_root.rootStep Ssz.ARM64.ssz_progressive_root.progStep
    Ssz.ARM64.ssz_subtree_root.subStep Ssz.ARM64.ssz_level_leaf.leafStep _).1 e m a he (Nat.lt_succ_self _) adm

theorem prog_tight : ∀ e m a, ProgressiveRoot.entry m a → progM.admissible e m a →
    EqualAt progSpec stProg progM e m a :=
  fun e m a he adm => (joint Ssz.ARM64.ssz_level_root.rootStep Ssz.ARM64.ssz_progressive_root.progStep
    Ssz.ARM64.ssz_subtree_root.subStep Ssz.ARM64.ssz_level_leaf.leafStep _).2.1 e m a he (Nat.lt_succ_self _) adm

theorem sub_tight : ∀ e m a, SubtreeRoot.entry m a → subM.admissible e m a → EqualAt subSpec stSub subM e m a :=
  fun e m a he adm => (joint Ssz.ARM64.ssz_level_root.rootStep Ssz.ARM64.ssz_progressive_root.progStep
    Ssz.ARM64.ssz_subtree_root.subStep Ssz.ARM64.ssz_level_leaf.leafStep _).2.2.1 e m a he (Nat.lt_succ_self _) adm

theorem leaf_tight : ∀ e m a, LevelLeaf.entry m a → leafM.admissible e m a → EqualAt leafSpec stLeaf leafM e m a :=
  fun e m a he adm => (joint Ssz.ARM64.ssz_level_root.rootStep Ssz.ARM64.ssz_progressive_root.progStep
    Ssz.ARM64.ssz_subtree_root.subStep Ssz.ARM64.ssz_level_leaf.leafStep _).2.2.2 e m a he (Nat.lt_succ_self _) adm

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.ssz_level_root

open Ssz.Contract Ssz.ARM64.Contract

/-- `ssz_level_root` meets its contract on ARM64. -/
theorem equal : LevelRoot.spec.Equal .arm64 MerkleRec.stRoot (machine LevelRoot.spec 1216 MerkleRec.rootArgs) :=
  MerkleRec.equal_root_of rootStep Ssz.ARM64.ssz_progressive_root.progStep Ssz.ARM64.ssz_subtree_root.subStep
    Ssz.ARM64.ssz_level_leaf.leafStep

end Ssz.ARM64.ssz_level_root

namespace Ssz.ARM64.ssz_progressive_root

open Ssz.Contract Ssz.ARM64.Contract

/-- `ssz_progressive_root` meets its contract on ARM64. -/
theorem equal : ProgressiveRoot.spec.Equal .arm64 MerkleRec.stProg
    (machine ProgressiveRoot.spec 1920 MerkleRec.progArgs) :=
  MerkleRec.equal_prog_of Ssz.ARM64.ssz_level_root.rootStep progStep Ssz.ARM64.ssz_subtree_root.subStep
    Ssz.ARM64.ssz_level_leaf.leafStep

end Ssz.ARM64.ssz_progressive_root

namespace Ssz.ARM64.ssz_subtree_root

open Ssz.Contract Ssz.ARM64.Contract

/-- `ssz_subtree_root` meets its contract on ARM64. -/
theorem equal : SubtreeRoot.spec.Equal .arm64 MerkleRec.stSub (machine SubtreeRoot.spec 1424 MerkleRec.subArgs) :=
  MerkleRec.equal_sub_of Ssz.ARM64.ssz_level_root.rootStep Ssz.ARM64.ssz_progressive_root.progStep subStep
    Ssz.ARM64.ssz_level_leaf.leafStep

end Ssz.ARM64.ssz_subtree_root

namespace Ssz.ARM64.ssz_level_leaf

open Ssz.Contract Ssz.ARM64.Contract

/-- `ssz_level_leaf` meets its contract on ARM64. -/
theorem equal : LevelLeaf.spec.Equal .arm64 MerkleRec.stLeaf (machine LevelLeaf.spec 976 MerkleRec.leafArgs) :=
  MerkleRec.equal_leaf_of Ssz.ARM64.ssz_level_root.rootStep Ssz.ARM64.ssz_progressive_root.progStep
    Ssz.ARM64.ssz_subtree_root.subStep leafStep

end Ssz.ARM64.ssz_level_leaf
