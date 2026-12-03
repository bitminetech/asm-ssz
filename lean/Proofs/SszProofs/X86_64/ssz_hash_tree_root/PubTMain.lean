import SszProofs.X86_64.ssz_hash_tree_root.PubTRoot
import SszProofs.X86_64.ssz_hash_tree_root.PubTLeaf
import SszProofs.X86_64.ssz_hash_tree_root.PubTSub4

/-! The two-run joint induction at the tight bounds, closed: `ssz_level_root` at
`MerkleTight.bR` has the same trace for two memories that agree on `RdR` (`rootPubT`). -/
namespace Ssz.X86_64.MerkleTight
open X86 Ssz.X86_64 Machine Ssz.Contract MerkleRec

theorem jointT : ∀ n, QPT n := jointPubT leaf_pubT sub_pubT root_pubT

/-- `ssz_level_root` at the tight bound: two runs from memories that agree on `RdR` have the
same reads, writes, calls and step count. -/
theorem rootPubT (m : Bytes) (a : LevelRoot.Args) (ent : LevelRoot.entry m a) :
    PubAt level_root Root.args bR LevelRoot.readable LevelRoot.writable LevelRoot.entry RdR m a :=
  (jointT _).2.2 m a ent (Nat.lt_succ_self _)

end Ssz.X86_64.MerkleTight
