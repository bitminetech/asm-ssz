import SszProofs.Reference.ValueLevelWalk
import SszProofs.Reference.SubtreeContract
import SszProofs.Reference.LevelWalk
import SszProofs.Reference.HashTreeRootWalk
import SszProofs.Reference.BuildProofWalk
import SszProofs.Reference.BuildProofWalkPasses
import SszProofs.Reference.MerkleWalkBounds
import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.LevelBelow
import SszProofs.Reference.MerkleWalkBits

/-!
Axioms of the loop-level references of the merkleization functions. Each theorem
must depend on at most `propext`, `Classical.choice` and `Quot.sound`.
-/

-- ssz_value_level, ssz_child_level
#print axioms Ssz.Proofs.Reference.ValueLevelWalk.levelDepth_eq
#print axioms Ssz.Proofs.Reference.ValueLevelWalk.kind_ne_zero
#print axioms Ssz.Proofs.Reference.ValueLevelWalk.valueLevelWalk_eq
#print axioms Ssz.Proofs.Reference.ValueLevelWalk.walkScan_eq
#print axioms Ssz.Proofs.Reference.ValueLevelWalk.childLevelWalk_eq
#print axioms Ssz.Proofs.Reference.ValueLevelWalk.ValueLevel.result_iff_walk
#print axioms Ssz.Proofs.Reference.ValueLevelWalk.ChildLevel.result_iff_walk

-- ssz_subtree_root
#print axioms Ssz.Proofs.Reference.SubtreeWalk.merge_spec
#print axioms Ssz.Proofs.Reference.SubtreeWalk.loop_inv
#print axioms Ssz.Proofs.Reference.SubtreeWalk.close_spec
#print axioms Ssz.Proofs.Reference.SubtreeWalk.subtreeWalk_eq
#print axioms Ssz.Proofs.Reference.SubtreeContract.info_work_ge
#print axioms Ssz.Proofs.Reference.SubtreeContract.own_le_need
#print axioms Ssz.Proofs.Reference.SubtreeContract.corr_count
#print axioms Ssz.Proofs.Reference.SubtreeContract.leafRoot_walkOf
#print axioms Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.subtree_work
#print axioms Ssz.Proofs.Reference.SubtreeWalk.subtreeWalk_eq_u64
#print axioms Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.status_ok
#print axioms Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.result_iff_walk

-- ssz_level_leaf, ssz_level_root
#print axioms Ssz.Proofs.Reference.LevelWalk.packedLeafWalk_eq
#print axioms Ssz.Proofs.Reference.LevelWalk.mixinBytes_eq
#print axioms Ssz.Proofs.Reference.LevelWalk.leafWalk_eq
#print axioms Ssz.Proofs.Reference.LevelWalk.levelRootWalk_eq
#print axioms Ssz.Proofs.Reference.LevelWalk.level_mixin
#print axioms Ssz.Proofs.Reference.LevelWalk.LevelLeaf.leaf_work
#print axioms Ssz.Proofs.Reference.LevelWalk.LevelLeaf.status_ok
#print axioms Ssz.Proofs.Reference.LevelWalk.LevelLeaf.result_iff_walk
#print axioms Ssz.Proofs.Reference.LevelWalk.LevelRoot.result_iff_walk

-- ssz_hash_tree_root
#print axioms Ssz.Proofs.Reference.HashTreeRootWalk.scratchNeed_eq
#print axioms Ssz.Proofs.Reference.HashTreeRootWalk.scratch_work
#print axioms Ssz.Proofs.Reference.HashTreeRootWalk.HashTreeRoot.result_iff_walk

-- ssz_build_proof
#print axioms Ssz.Proofs.Reference.BuildProofWalk.idxBit_one
#print axioms Ssz.Proofs.Reference.BuildProofWalk.xor_even
#print axioms Ssz.Proofs.Reference.BuildProofWalk.xor_odd
#print axioms Ssz.Proofs.Reference.BuildProofWalk.tree_eq
#print axioms Ssz.Proofs.Reference.BuildProofWalk.treePart_eq
#print axioms Ssz.Proofs.Reference.BuildProofWalk.levels_eq
#print axioms Ssz.Proofs.Reference.BuildProofWalk.buildProofWalk_eq
#print axioms Ssz.Proofs.Reference.BuildProofWalk.walk_length
#print axioms Ssz.Proofs.Reference.BuildProofWalk.BuildProof.result_iff_walk
#print axioms Ssz.Proofs.Reference.BuildProofWalk.qLoop_eq
#print axioms Ssz.Proofs.Reference.BuildProofWalk.check_eq
#print axioms Ssz.Proofs.Reference.BuildProofWalk.write_pass_ok
#print axioms Ssz.Proofs.Reference.BuildProofWalk.passes_eq

-- no-wrap facts
#print axioms Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.levelAt_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.node_chunks_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.bitLength_spec
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.bitLength_le
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.levelDepth_le
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.subtreeLeaves_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.subtree_index_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.merge_j_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.merge_k_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.subtree_work_fits
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.packed_index_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.packed_copy_le
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.gindex_bits_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.q_step_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.sib_lo_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.branch_slot_fits
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.info_mem_pos
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.info_vf_ge
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.flat_ssz_le_mem
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.slot_p_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.apart_bound
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.elements_packed
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.part_packed
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.packed_cover
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.packed_cover_lt
#print axioms Ssz.Proofs.Reference.LevelBounds.addrBelow
#print axioms Ssz.Proofs.Reference.LevelBounds.packed_below
#print axioms Ssz.Proofs.Reference.LevelBounds.fields_below
#print axioms Ssz.Proofs.Reference.LevelBounds.elements_below
#print axioms Ssz.Proofs.Reference.LevelBounds.part_below
#print axioms Ssz.Proofs.Reference.LevelBounds.valueLevel_below
#print axioms Ssz.Proofs.Reference.LevelBounds.value_level_below
#print axioms Ssz.Proofs.Reference.LevelBounds.value_level_walk_below
#print axioms Ssz.Proofs.Reference.LevelBounds.value_level_partBelow
#print axioms Ssz.Proofs.Reference.LevelBounds.childLevel_walkV
#print axioms Ssz.Proofs.Reference.LevelBounds.walk_fields
#print axioms Ssz.Proofs.Reference.LevelBounds.child_level_below
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.child_p_lt
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.ValueLevel.packed_nowrap
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.LevelLeaf.copy_nowrap
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.ChildLevel.child_nowrap
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.bitLengthFits_of_valid
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.bits_nowrap
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.bitList_count_le
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.bitList_ssz_zero
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.bitList_level_le
#print axioms Ssz.Proofs.Reference.MerkleWalkBounds.ValueLevel.bitList_nowrap
