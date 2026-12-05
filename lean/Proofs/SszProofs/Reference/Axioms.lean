import SszProofs.Reference.Adapters
import SszProofs.Reference.V010EncodeAgree
import SszProofs.Reference.Composition
import SszReference.Contract.ssz_hash_pair
import SszReference.Contract.ssz_verify_merkle_proof
import SszReference.Contract.ssz_get_generalized_index
import SszReference.Contract.ssz_value_level
import SszReference.Contract.ssz_child_level
import SszReference.Contract.ssz_level_leaf
import SszReference.Contract.ssz_subtree_root
import SszReference.Contract.ssz_level_root
import SszReference.Contract.ssz_hash_tree_root
import SszReference.Contract.ssz_build_proof
import SszReference.Contract.ssz_encode_value
import SszReference.Contract.ssz_serialize
import SszReference.Contract.ssz_serialize_size
import SszReference.Contract.ssz_decode_value
import SszReference.Contract.ssz_deserialize
import SszReference.Contract.ssz_deserialize_size
import SszProofs.Reference.Decode
import SszProofs.Reference.Findings
import SszProofs.Reference.MerkleLinks
import SszProofs.Reference.DecodeScope
import SszProofs.Reference.ProofBuild
import SszProofs.Reference.ReadMono
import SszProofs.Reference.ProofRange
import SszProofs.Reference.ChildShape
import SszProofs.Reference.GindexWalk
import SszProofs.Reference.VerifyWalk

/-! Axiom audit of the reference-layer theorems. Each must use only `propext`,
`Classical.choice` and `Quot.sound`. -/

#print axioms Ssz.Status.statusOfErr_reason
#print axioms Ssz.Reference.codeOf_ne_bufferTooSmall
#print axioms Ssz.Proofs.Reference.status_names_fault
#print axioms Ssz.Proofs.Reference.verifyMerkleProof_ok
#print axioms Ssz.Proofs.Reference.verifyMerkleProof_error
#print axioms Ssz.Proofs.Reference.getGeneralizedIndex_ok
#print axioms Ssz.Proofs.Reference.getGeneralizedIndex_tooLarge
#print axioms Ssz.Proofs.Reference.serialize_agrees
#print axioms Ssz.Proofs.Reference.serializeSize_agrees
#print axioms Ssz.Proofs.Reference.hashTreeRoot_ok
#print axioms Ssz.Proofs.Reference.hashTreeRoot_error
#print axioms Ssz.Proofs.Reference.buildProof_preserves
#print axioms Ssz.Proofs.Reference.deserialize_accepts
#print axioms Ssz.Proofs.Reference.hashPair_is_node_hash
#print axioms Ssz.Proofs.Reference.subtreeWith_eq_subtreeAt
#print axioms Ssz.Proofs.Reference.subtreeRoot_eq_subtreeAt
#print axioms Ssz.Proofs.Reference.levelRoot_mixin
#print axioms Ssz.Proofs.Reference.levelRoot_plain
#print axioms Ssz.Proofs.Reference.encode_composes
#print axioms Ssz.Reference.levelRoot_succ
#print axioms Ssz.Reference.subtreeRoot_succ
#print axioms Ssz.Reference.leafRoot_eq
#print axioms Ssz.Reference.buildProof_length
#print axioms Ssz.Reference.packBytes_hash32
#print axioms Ssz.Contract.HashPair.capacity
#print axioms Ssz.Contract.VerifyMerkleProof.capacity
#print axioms Ssz.Contract.GetGeneralizedIndex.capacity
#print axioms Ssz.Contract.ValueLevel.capacity
#print axioms Ssz.Contract.ChildLevel.capacity
#print axioms Ssz.Contract.LevelLeaf.capacity
#print axioms Ssz.Contract.SubtreeRoot.capacity
#print axioms Ssz.Contract.LevelRoot.capacity
#print axioms Ssz.Contract.HashTreeRoot.capacity
#print axioms Ssz.Contract.BuildProof.capacity
#print axioms Ssz.Contract.EncodeValue.capacity
#print axioms Ssz.Contract.Serialize.capacity
#print axioms Ssz.Contract.SerializeSize.capacity
#print axioms Ssz.Layout.byteListHeader_wellFormed
#print axioms Ssz.Contract.DecodeValue.capacity
#print axioms Ssz.Contract.Deserialize.capacity
#print axioms Ssz.Contract.DeserializeSize.capacity
#print axioms Ssz.Reference.V010.deser_error_ne
#print axioms Ssz.Reference.V010.decodeBytes_error_ne
#print axioms Ssz.Reference.decodeValue_value
#print axioms Ssz.Proofs.Reference.Decode.deser_eqn
#print axioms Ssz.Proofs.Reference.Decode.decodeBytes_agrees
#print axioms Ssz.Proofs.Reference.Decode.accepts_iff
#print axioms Ssz.Proofs.Reference.Decode.same_value
#print axioms Ssz.Proofs.Reference.Decode.refuses_iff
#print axioms Ssz.Proofs.Reference.Decode.code_uint
#print axioms Ssz.Proofs.Reference.Decode.code_bool
#print axioms Ssz.Proofs.Reference.Decode.code_byteVector
#print axioms Ssz.Proofs.Reference.Decode.code_bitVector
#print axioms Ssz.Proofs.Reference.Decode.decodeBytes_composite
#print axioms Ssz.Proofs.Reference.Decode.decodeValue_stream
#print axioms Ssz.Proofs.Reference.Findings.limit0_depth
#print axioms Ssz.Proofs.Reference.Findings.empty_level_root
#print axioms Ssz.Proofs.Reference.Findings.overflow_serialize
#print axioms Ssz.Proofs.Reference.Findings.overflow_no_code
#print axioms Ssz.Proofs.Reference.Findings.overflow_decode
#print axioms Ssz.Proofs.Reference.Findings.callerGap_hashPair
#print axioms Ssz.Proofs.Reference.MerkleBase.hashTreeRootAt_succ
#print axioms Ssz.Proofs.Reference.MerkleBase.levelRoot_bounded
#print axioms Ssz.Proofs.Reference.MerkleBits.packBits_unpack
#print axioms Ssz.Proofs.Reference.MerklePacked.uintBytes_readLE
#print axioms Ssz.Proofs.Reference.MerkleLevels.root_nested
#print axioms Ssz.Proofs.Reference.MerkleLevels.corr_root
#print axioms Ssz.Proofs.Reference.MerkleFixed.fixed_step
#print axioms Ssz.Proofs.Reference.MerklePart.part_step
#print axioms Ssz.Proofs.Reference.MerkleVar.var_step
#print axioms Ssz.Proofs.Reference.MerkleVar.all_ok
#print axioms Ssz.Proofs.Reference.MerkleComposes.desc_nesting
#print axioms Ssz.Proofs.Reference.MerkleComposes.root_of_corr
#print axioms Ssz.Proofs.Reference.MerkleComposes.merkleComposes
#print axioms Ssz.Proofs.Reference.MerkleLinks.corr_leaf_stable
#print axioms Ssz.Proofs.Reference.MerkleLinks.corr_subtree_stable
#print axioms Ssz.Proofs.Reference.MerkleLinks.desc_exists
#print axioms Ssz.Proofs.Reference.MerkleLinks.corr_walk
#print axioms Ssz.Proofs.Reference.MerkleLinks.corr_of_levelOf
#print axioms Ssz.Proofs.Reference.MerkleLinks.levelRoot_contract
#print axioms Ssz.Proofs.Reference.MerkleLinks.slotValid_root
#print axioms Ssz.Proofs.Reference.MerkleLinks.hashTreeRoot_composes
#print axioms Ssz.Proofs.Reference.DecodeScope.desc_inScope
#print axioms Ssz.Proofs.Reference.DecodeScope.rootDesc_inScope
#print axioms Ssz.Proofs.Reference.DecodeScope.accepts_iff_valid
#print axioms Ssz.Proofs.Reference.DecodeScope.same_value_valid
#print axioms Ssz.Proofs.Reference.DecodeScope.refuses_iff_valid
#print axioms Ssz.Proofs.Reference.ProofNode.nodeTree_inside
#print axioms Ssz.Proofs.Reference.ProofNode.nodeTree_below
#print axioms Ssz.Proofs.Reference.ProofEth.subtreeAt_extract
#print axioms Ssz.Proofs.Reference.ProofEth.layoutChunksAt_nested_range
#print axioms Ssz.Proofs.Reference.ProofEth.node_bits
#print axioms Ssz.Proofs.Reference.ProofCorr.level_step
#print axioms Ssz.Proofs.Reference.ProofCorr.node_corr
#print axioms Ssz.Proofs.Reference.ProofWalk.walk_ok
#print axioms Ssz.Proofs.Reference.ProofBuild.corr_top
#print axioms Ssz.Proofs.Reference.ProofBuild.walk_eq_buildProof
#print axioms Ssz.Proofs.Reference.ProofBuild.buildProof_composes
#print axioms Ssz.Proofs.Reference.DecodeScope.desc_inScope_all
#print axioms Ssz.Proofs.Reference.DecodeScope.descOf_inScope
#print axioms Ssz.Proofs.Reference.ReadMono.mono_all
#print axioms Ssz.Proofs.Reference.ReadMono.part_mono
#print axioms Ssz.Proofs.Reference.ReadMono.fixed_mono
#print axioms Ssz.Proofs.Reference.ReadMono.var_mono
#print axioms Ssz.Proofs.Reference.ChildBuild.info_mono
#print axioms Ssz.Proofs.Reference.ChildBuild.info_le
#print axioms Ssz.Proofs.Reference.ChildBuild.cf_fold
#print axioms Ssz.Proofs.Reference.ChildBuild.align_pos
#print axioms Ssz.Proofs.Reference.ChildBuild.child_info
#print axioms Ssz.Proofs.Reference.ChildBuild.container_field
#print axioms Ssz.Proofs.Reference.ChildBuild.var_node
#print axioms Ssz.Proofs.Reference.ChildBuild.vector_fixed
#print axioms Ssz.Proofs.Reference.ChildRead.nested_facts
#print axioms Ssz.Proofs.Reference.ChildRead.seq_facts
#print axioms Ssz.Proofs.Reference.ChildRead.part_used
#print axioms Ssz.Proofs.Reference.ChildRead.fixed_lift
#print axioms Ssz.Proofs.Reference.ChildRead.part_lift
#print axioms Ssz.Proofs.Reference.ChildRead.var_lift
#print axioms Ssz.Proofs.Reference.ChildRead.slot_placeFixed
#print axioms Ssz.Proofs.Reference.ChildRead.slot_placeVar
#print axioms Ssz.Proofs.Reference.ChildRead.slot_nested
#print axioms Ssz.Proofs.Reference.ChildSlot.childOk_mono
#print axioms Ssz.Proofs.Reference.ChildSlot.fixed_child
#print axioms Ssz.Proofs.Reference.ChildSlot.chain_le
#print axioms Ssz.Proofs.Reference.ChildSlot.partCapacities_bound
#print axioms Ssz.Proofs.Reference.ChildFields.part_kind
#print axioms Ssz.Proofs.Reference.ChildFields.fields_child
#print axioms Ssz.Proofs.Reference.ChildFields.walk_ge
#print axioms Ssz.Proofs.Reference.ChildFields.walk_succ_le
#print axioms Ssz.Proofs.Reference.ChildFields.elems_child
#print axioms Ssz.Proofs.Reference.ChildMain.part_child
#print axioms Ssz.Proofs.Reference.ChildMain.var_child
#print axioms Ssz.Proofs.Reference.ChildMain.childLevel_slot
#print axioms Ssz.Proofs.Reference.ChildMain.child_slot
#print axioms Ssz.Proofs.Reference.ChildMain.child_levelOf
#print axioms Ssz.Proofs.Reference.ChildMain.child_apart
#print axioms Ssz.Proofs.Reference.ProofRange.range_top
#print axioms Ssz.Proofs.Reference.ProofRange.range_left
#print axioms Ssz.Proofs.Reference.ProofRange.range_right
#print axioms Ssz.Proofs.Reference.ProofRange.range_turn
#print axioms Ssz.Proofs.Reference.GindexArith.depthFor_eq_treeDepth
#print axioms Ssz.Proofs.Reference.GindexArith.le_pow_depth
#print axioms Ssz.Proofs.Reference.GindexArith.concat_eq
#print axioms Ssz.Proofs.Reference.GindexArith.cat_assoc
#print axioms Ssz.Proofs.Reference.GindexArith.rel_shift
#print axioms Ssz.Proofs.Reference.GindexArith.rel_double
#print axioms Ssz.Proofs.Reference.GindexArith.rel_double_one
#print axioms Ssz.Proofs.Reference.GindexEth.container_pos
#print axioms Ssz.Proofs.Reference.GindexEth.byteVector_pos
#print axioms Ssz.Proofs.Reference.GindexEth.byteList_pos
#print axioms Ssz.Proofs.Reference.GindexEth.bitVector_pos
#print axioms Ssz.Proofs.Reference.GindexEth.bitList_pos
#print axioms Ssz.Proofs.Reference.GindexEth.vector_pos
#print axioms Ssz.Proofs.Reference.GindexEth.list_pos
#print axioms Ssz.Proofs.Reference.GindexStep.finish_pos
#print axioms Ssz.Proofs.Reference.GindexStep.len_list
#print axioms Ssz.Proofs.Reference.GindexStep.len_other
#print axioms Ssz.Proofs.Reference.GindexStep.err_pos
#print axioms Ssz.Proofs.Reference.GindexKinds.elem_size
#print axioms Ssz.Proofs.Reference.GindexTurn.seq_turn
#print axioms Ssz.Proofs.Reference.GindexTurn.packed_turn
#print axioms Ssz.Proofs.Reference.GindexRel.step_rel
#print axioms Ssz.Proofs.Reference.GindexWalk.run_eq
#print axioms Ssz.Proofs.Reference.GindexWalk.gindexWalk_eq
#print axioms Ssz.Proofs.Reference.GindexWalk.result_iff_walk
#print axioms Ssz.Proofs.Reference.VerifyWalk.climb_eq
#print axioms Ssz.Proofs.Reference.VerifyWalk.verifyWalk_eq
#print axioms Ssz.Proofs.Reference.VerifyWalk.result_iff_walk
#print axioms Ssz.Proofs.Reference.ChildMain.child_of_slot
#print axioms Ssz.Proofs.Reference.ChildShape.elements_shape
#print axioms Ssz.Proofs.Reference.ChildShape.part_shape
#print axioms Ssz.Proofs.Reference.ChildShape.var_part
#print axioms Ssz.Proofs.Reference.ChildShape.level_shape
#print axioms Ssz.Proofs.Reference.ChildShape.child_isNodeAddr
#print axioms Ssz.Proofs.Reference.ChildShape.foldl_max_ge
#print axioms Ssz.Proofs.Reference.ChildShape.workNeed_of
#print axioms Ssz.Proofs.Reference.ChildShape.leaf_need
#print axioms Ssz.Proofs.Reference.ChildShape.child_work
