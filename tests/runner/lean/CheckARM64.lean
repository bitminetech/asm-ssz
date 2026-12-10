import SszProofs.ARM64.ssz_encode_value.PubFinal
import SszProofs.ARM64.ssz_serialize.Closing
import SszProofs.ARM64.ssz_serialize_size.Closing
import SszModels.ARM64.Decode
import SszModels.ARM64.FrameCheck
import SszProofs.ARM64.ssz_hash_pair.Run
import SszProofs.ARM64.ssz_hash_pair.Equal
import SszProofs.ARM64.ssz_hash_pair.Public
import SszProofs.ARM64.ssz_hash_pair.Example
import SszProofs.ARM64.ssz_verify_merkle_proof.Public
import SszProofs.ARM64.ssz_verify_merkle_proof.Example
import SszProofs.ARM64.ssz_get_generalized_index.Equal
import SszProofs.ARM64.ssz_get_generalized_index.Public
import SszProofs.ARM64.ssz_get_generalized_index.Example
import SszProofs.ARM64.LocalCall
import SszProofs.ARM64.ssz_value_level.Public
import SszProofs.ARM64.ssz_child_level.Public
import SszProofs.ARM64.ssz_value_level.Example
import SszProofs.ARM64.ssz_child_level.Example
import SszProofs.ARM64.MerkleRec
import SszProofs.ARM64.MerkleRecMain
import SszProofs.ARM64.ssz_level_root.Pub
import SszProofs.ARM64.ssz_subtree_root.PubMain
import SszProofs.ARM64.MerkleRecPubMain
import SszProofs.ARM64.ssz_level_root.Witness
import SszProofs.ARM64.ssz_subtree_root.Witness
import SszProofs.ARM64.ssz_level_leaf.Witness
import SszProofs.ARM64.ssz_hash_tree_root.TMain
import SszProofs.ARM64.ssz_hash_tree_root.Run
import SszProofs.ARM64.ssz_hash_tree_root.Witness
import SszProofs.ARM64.ssz_hash_tree_root.Pub
import SszProofs.ARM64.ssz_hash_tree_root.Final
import SszProofs.ARM64.ssz_hash_tree_root.PubFinal
import SszProofs.ARM64.ssz_encode_value.Equal
import SszProofs.ARM64.ssz_encode_value.Witness
import SszProofs.ARM64.ssz_encode_value.PubMain
import SszProofs.ARM64.ssz_build_proof.Equal
import SszProofs.ARM64.ssz_build_proof.PubLevels
import SszProofs.ARM64.ssz_build_proof.Witness
import SszProofs.ARM64.ssz_decode_value.Equal
import SszProofs.ARM64.ssz_decode_value.Witness
import SszProofs.ARM64.ssz_decode_value.Pub
import SszProofs.ARM64.ssz_serialize_size.Witness
import SszProofs.ARM64.ssz_serialize.Witness
import SszProofs.ARM64.ssz_deserialize.Equal
import SszProofs.ARM64.ssz_deserialize.PubComplete
import SszProofs.ARM64.ssz_deserialize.Witness
import SszProofs.ARM64.ssz_deserialize_size.Closing
import SszProofs.ARM64.ssz_deserialize_size.Pub
import SszProofs.ARM64.ssz_deserialize_size.Witness
import SszProofs.ARM64.MerkleRecMain
import SszProofs.ARM64.MerkleRecPubMain
import SszProofs.ARM64.ssz_progressive_root.Witness
import SszProofs.ARM64.ssz_active_fields_word.Equal
import SszProofs.ARM64.ssz_active_fields_word.Public
import SszProofs.ARM64.ssz_active_fields_word.Example

/-!
Axiom audit of the ARM64 asm-ssz proofs. Each `Ssz.ARM64.<function>.equal`
that exists has its `#print axioms` line here. Every line must report only
propext, Classical.choice and Quot.sound.

Run: lake env lean tests/runner/lean/CheckARM64.lean
-/

-- Image, decode coverage, layout, call graph and frame discipline.
#print axioms Ssz.ARM64.all_functions_checked
#print axioms Ssz.ARM64.calls_allowed
#print axioms Ssz.ARM64.image_decodes
#print axioms Ssz.ARM64.functions_disjoint
#print axioms Ssz.ARM64.relocations_inside
#print axioms Ssz.ARM64.all_disciplined
#print axioms Ssz.ARM64.decode_call

-- Shared execution lemmas.
#print axioms Ssz.ARM64.step_transfer
#print axioms Ssz.ARM64.runToReturn_run
#print axioms Ssz.ARM64.step_plain
#print axioms Ssz.ARM64.step_call
#print axioms Ssz.ARM64.enter_run
#print axioms Ssz.ARM64.enter_regs
#print axioms Ssz.ARM64.enter_slots
#print axioms Ssz.ARM64.leave_run
#print axioms Ssz.ARM64.leave_regs
#print axioms Ssz.ARM64.frame_restores
#print axioms Ssz.ARM64.copy32_run
#print axioms Ssz.ARM64.copyMem_bytes
#print axioms Ssz.ARM64.sha_call

-- ssz_hash_pair.
#print axioms Ssz.ARM64.ssz_hash_pair.body_run
#print axioms Ssz.ARM64.ssz_hash_pair.call_entry
#print axioms Ssz.ARM64.ssz_hash_pair.hash_pair_run
#print axioms Ssz.ARM64.hash_pair_stack

-- Contract machine and traces.
#print axioms Ssz.ARM64.Walk.unique
#print axioms Ssz.ARM64.DWalk.unique
#print axioms Ssz.ARM64.DWalk.dseg
#print axioms Ssz.ARM64.DWalk.retSeg
#print axioms Ssz.ARM64.Seg.call
#print axioms Ssz.ARM64.Contract.local_call
#print axioms Ssz.ARM64.Contract.equal_of_induction
#print axioms Ssz.ARM64.Contract.local_call_ret
#print axioms Ssz.ARM64.Contract.local_call_pc
#print axioms Ssz.ARM64.Contract.exec_unique
#print axioms Ssz.ARM64.sha_seg
#print axioms Ssz.ARM64.enter_seg
#print axioms Ssz.ARM64.copy32_seg
#print axioms Ssz.ARM64.leave_walk
#print axioms Ssz.ARM64.ssz_hash_pair.hash_pair_walk
#print axioms Ssz.ARM64.ssz_hash_pair.entry_of
#print axioms Ssz.ARM64.ssz_hash_pair.result_bridge

-- ssz_hash_pair against its contract.
#print axioms Ssz.ARM64.ssz_hash_pair.equal
#print axioms Ssz.ARM64.ssz_hash_pair.public_trace
#print axioms Ssz.ARM64.ssz_hash_pair.Example.nonvacuous

-- ssz_verify_merkle_proof against its contract.
#print axioms Ssz.ARM64.ssz_verify_merkle_proof.sha_seg_keep
#print axioms Ssz.ARM64.ssz_verify_merkle_proof.iteration
#print axioms Ssz.ARM64.ssz_verify_merkle_proof.loop_run
#print axioms Ssz.ARM64.ssz_verify_merkle_proof.run_all
#print axioms Ssz.ARM64.ssz_verify_merkle_proof.entry_of
#print axioms Ssz.ARM64.ssz_verify_merkle_proof.result_of
#print axioms Ssz.ARM64.ssz_verify_merkle_proof.equal
#print axioms Ssz.ARM64.ssz_verify_merkle_proof.public_trace
#print axioms Ssz.ARM64.ssz_verify_merkle_proof.Example.nonvacuous

-- ssz_get_generalized_index.
#print axioms Ssz.ARM64.ssz_get_generalized_index.iter_lands
#print axioms Ssz.ARM64.ssz_get_generalized_index.iter_sim
#print axioms Ssz.ARM64.ssz_get_generalized_index.loop_sim
#print axioms Ssz.ARM64.ssz_get_generalized_index.call
#print axioms Ssz.ARM64.ssz_get_generalized_index.equal
#print axioms Ssz.ARM64.ssz_get_generalized_index.public_trace
#print axioms Ssz.ARM64.ssz_get_generalized_index.Example.nonvacuous

-- ssz_value_level.
#print axioms Ssz.ARM64.ssz_value_level.vrun
#print axioms Ssz.ARM64.ssz_value_level.equal_of
#print axioms Ssz.ARM64.ssz_value_level.level_fits
#print axioms Ssz.ARM64.ssz_value_level.equal
#print axioms Ssz.ARM64.ssz_value_level.public_trace

-- ssz_child_level.
#print axioms Ssz.ARM64.ssz_child_level.call_value
#print axioms Ssz.ARM64.ssz_child_level.enter_code
#print axioms Ssz.ARM64.ssz_child_level.leave_code
#print axioms Ssz.ARM64.ssz_child_level.step_str_sp
#print axioms Ssz.ARM64.ssz_child_level.pro
#print axioms Ssz.ARM64.ssz_child_level.fields
#print axioms Ssz.ARM64.ssz_child_level.args_run
#print axioms Ssz.ARM64.ssz_child_level.bl_run
#print axioms Ssz.ARM64.ssz_child_level.loop
#print axioms Ssz.ARM64.ssz_child_level.var
#print axioms Ssz.ARM64.ssz_child_level.cont
#print axioms Ssz.ARM64.ssz_child_level.to_bl
#print axioms Ssz.ARM64.ssz_child_level.from_bl
#print axioms Ssz.ARM64.ssz_child_level.mentry
#print axioms Ssz.ARM64.ssz_child_level.slot_vals
#print axioms Ssz.ARM64.ssz_child_level.callee_frame
#print axioms Ssz.ARM64.ssz_child_level.callee_adm
#print axioms Ssz.ARM64.ssz_child_level.run_of
#print axioms Ssz.ARM64.ssz_child_level.trC_good
#print axioms Ssz.ARM64.ssz_child_level.walk_result
#print axioms Ssz.ARM64.ssz_child_level.equal
#print axioms Ssz.ARM64.ssz_value_level.okR24
#print axioms Ssz.ARM64.ssz_child_level.p24_class
#print axioms Ssz.ARM64.ssz_child_level.vals_same
#print axioms Ssz.ARM64.ssz_child_level.public_trace
#print axioms Ssz.ARM64.ssz_value_level.Example.nonvacuous
#print axioms Ssz.ARM64.ssz_child_level.Example.nonvacuous
#print axioms Ssz.ARM64.permInv_exec
#print axioms Ssz.ARM64.Contract.equalAt_lift
#print axioms Ssz.ARM64.MerkleRec.step_lcall
#print axioms Ssz.ARM64.MerkleRec.callee_adm
#print axioms Ssz.ARM64.ssz_level_root.call_sub
#print axioms Ssz.ARM64.ssz_level_root.call_hash
#print axioms Ssz.ARM64.MerkleRec.joint
#print axioms Ssz.ARM64.MerkleRec.equal_root_of
#print axioms Ssz.ARM64.ssz_level_leaf.packed_path
#print axioms Ssz.ARM64.ssz_level_leaf.child_call
#print axioms Ssz.ARM64.ssz_level_leaf.child_mid
#print axioms Ssz.ARM64.ssz_level_leaf.child_root
#print axioms Ssz.ARM64.ssz_level_leaf.leaf_step
#print axioms Ssz.ARM64.ssz_level_leaf.leafStep
#print axioms Ssz.ARM64.ssz_subtree_root.zero_path
#print axioms Ssz.ARM64.ssz_subtree_root.leaf_call
#print axioms Ssz.ARM64.ssz_subtree_root.hash_call
#print axioms Ssz.ARM64.ssz_subtree_root.merge_loop
#print axioms Ssz.ARM64.ssz_subtree_root.leaf_loop
#print axioms Ssz.ARM64.ssz_subtree_root.close_loop
#print axioms Ssz.ARM64.ssz_subtree_root.fin_part
#print axioms Ssz.ARM64.ssz_subtree_root.sub_step
#print axioms Ssz.ARM64.ssz_subtree_root.subStep
#print axioms Ssz.ARM64.ssz_level_root.equal
#print axioms Ssz.ARM64.ssz_subtree_root.equal
#print axioms Ssz.ARM64.ssz_level_leaf.equal

-- MerkleRec two-run publicTrace frame, ssz_level_root step, witnesses of the three.
#print axioms Ssz.ARM64.MerkleRec.jointPub
#print axioms Ssz.ARM64.MerkleRec.publicTrace_root_of
#print axioms Ssz.ARM64.MerkleRec.publicTrace_sub_of
#print axioms Ssz.ARM64.MerkleRec.publicTrace_leaf_of
#print axioms Ssz.ARM64.MerkleRec.hash_same
#print axioms Ssz.ARM64.ssz_level_root.rdS_call
#print axioms Ssz.ARM64.MerkleRec.sub_pub
#print axioms Ssz.ARM64.ssz_child_level.public_narrow
#print axioms Ssz.ARM64.MerkleRec.leaf_pub
#print axioms Ssz.ARM64.ssz_level_root.publicTrace
#print axioms Ssz.ARM64.ssz_subtree_root.publicTrace
#print axioms Ssz.ARM64.ssz_level_leaf.publicTrace
#print axioms Ssz.ARM64.ssz_level_root.Witness.nonvacuous
#print axioms Ssz.ARM64.ssz_subtree_root.Witness.nonvacuous
#print axioms Ssz.ARM64.ssz_level_leaf.Witness.nonvacuous

-- ssz_hash_tree_root on machineA (shared machine with base % 8 = 0): ssz_level_root under the tight
-- stack bound (joint induction at rootT/subT/leafT), the run, equal and its witness.
#print axioms Ssz.ARM64.ssz_hash_tree_root.rootTight
#print axioms Ssz.ARM64.ssz_hash_tree_root.call_r
#print axioms Ssz.ARM64.ssz_hash_tree_root.head_all
#print axioms Ssz.ARM64.ssz_hash_tree_root.run_all
#print axioms Ssz.ARM64.ssz_hash_tree_root.equal
#print axioms Ssz.ARM64.ssz_hash_tree_root.Witness.nonvacuous
#print axioms Ssz.ARM64.ssz_hash_tree_root.publicTrace

-- ssz_encode_value: equal by strong induction on the node's levels (stack bound 144 × levels,
-- step bound 128 × (2 × levels × encoded length + 1)); the step and its paths.
-- After the hardening: the accepted case is proved (step_ok); the refusal case is open
-- (RefusalStep), so `equal_of_refusal` is the contract's Equal under that hypothesis.
#print axioms Ssz.ARM64.ssz_encode_value.equal_of_refusal
#print axioms Ssz.ARM64.ssz_encode_value.step_ok
#print axioms Ssz.ARM64.ssz_encode_value.equalAt_of_done
#print axioms Ssz.ARM64.ssz_encode_value.equal_of_step
#print axioms Ssz.ARM64.ssz_encode_value.call_at
#print axioms Ssz.ARM64.ssz_encode_value.body
#print axioms Ssz.ARM64.ssz_encode_value.leaf_done
#print axioms Ssz.ARM64.ssz_encode_value.part_done
#print axioms Ssz.ARM64.ssz_encode_value.bits_done
#print axioms Ssz.ARM64.ssz_encode_value.elems_done
#print axioms Ssz.ARM64.ssz_encode_value.comp_jc
#print axioms Ssz.ARM64.ssz_encode_value.var_jv
#print axioms Ssz.ARM64.ssz_encode_value.cont_j40
#print axioms Ssz.ARM64.ssz_encode_value.Witness.nonvacuous

-- ssz_build_proof on machineA, the shared machine with base % 8 = 0.
#print axioms Ssz.ARM64.ssz_build_proof.equal
#print axioms Ssz.ARM64.ssz_build_proof.publicTrace
#print axioms Ssz.ARM64.ssz_build_proof.Witness.nonvacuous
#print axioms Ssz.ARM64.ssz_build_proof.early
#print axioms Ssz.ARM64.ssz_build_proof.refusals
#print axioms Ssz.ARM64.ssz_build_proof.start
#print axioms Ssz.ARM64.ssz_build_proof.setup_keep
#print axioms Ssz.ARM64.ssz_build_proof.setup_c
#print axioms Ssz.ARM64.ssz_build_proof.setup_v
#print axioms Ssz.ARM64.ssz_build_proof.slot_steps
#print axioms Ssz.ARM64.ssz_build_proof.call_v
#print axioms Ssz.ARM64.ssz_build_proof.work_steps
-- The encoder equality and public trace cover accepted calls and cursor rollback after a refusal.
#print axioms Ssz.ARM64.ssz_encode_value.k420_two
#print axioms Ssz.ARM64.ssz_encode_value.comp_two
#print axioms Ssz.ARM64.ssz_encode_value.var_two
#print axioms Ssz.ARM64.ssz_encode_value.publicTraceN_of_refusal
#print axioms Ssz.ARM64.ssz_encode_value.publicTrace_of_refusal

-- ssz_decode_value: the shared self call facts, the path groups (A to G, no open hypothesis), the
-- closing theorems (equal and the bounded equalB for ssz_deserialize), the witness; the public trace
-- is reduced to the path groups for two runs (PubDef: publicTrace_of_paths, pieces open).
#print axioms Ssz.ARM64.ssz_decode_value.errNZ
#print axioms Ssz.ARM64.ssz_decode_value.callStores
#print axioms Ssz.ARM64.ssz_decode_value.baseLeI
#print axioms Ssz.ARM64.ssz_decode_value.path_pro
#print axioms Ssz.ARM64.ssz_decode_value.path_c
#print axioms Ssz.ARM64.ssz_decode_value.path_d
#print axioms Ssz.ARM64.ssz_decode_value.path_dN
#print axioms Ssz.ARM64.ssz_decode_value.path_e'
#print axioms Ssz.ARM64.ssz_decode_value.path_g
#print axioms Ssz.ARM64.ssz_decode_value.an_of_a
#print axioms Ssz.ARM64.ssz_decode_value.equal_of_pathsN
#print axioms Ssz.ARM64.ssz_decode_value.equalB_of_paths
#print axioms Ssz.ARM64.ssz_decode_value.equalB_of_pathsN
#print axioms Ssz.ARM64.ssz_decode_value.equal_of_ABF
#print axioms Ssz.ARM64.ssz_decode_value.equalB_of_ABF
#print axioms Ssz.ARM64.ssz_decode_value.path_a
#print axioms Ssz.ARM64.ssz_decode_value.path_b_delim
#print axioms Ssz.ARM64.ssz_decode_value.path_f47
#print axioms Ssz.ARM64.ssz_decode_value.path_b
#print axioms Ssz.ARM64.ssz_decode_value.path_f_closed
#print axioms Ssz.ARM64.ssz_decode_value.equal
#print axioms Ssz.ARM64.ssz_decode_value.equalB
#print axioms Ssz.ARM64.ssz_decode_value.Witness.nonvacuous
#print axioms Ssz.ARM64.ssz_decode_value.publicTrace
#print axioms Ssz.ARM64.ssz_decode_value.publicTraceNarrow

-- ssz_serialize_size and ssz_serialize: the shared entry words (o0 = 928 or 1184) to the first BL, the
-- calls of ssz_encode_value through its equal (callee stack 1728 = 1872 - 144), equal and the witnesses.
#print axioms Ssz.ARM64.ssz_serialize_size.call_enc
#print axioms Ssz.ARM64.ssz_serialize_size.call1
#print axioms Ssz.ARM64.ssz_serialize_size.ok_path
#print axioms Ssz.ARM64.ssz_serialize_size.equal
#print axioms Ssz.ARM64.ssz_serialize_size.Witness.nonvacuous
#print axioms Ssz.ARM64.ssz_serialize.call2
#print axioms Ssz.ARM64.ssz_serialize.ok_path
#print axioms Ssz.ARM64.ssz_serialize.equal
#print axioms Ssz.ARM64.ssz_serialize.Witness.nonvacuous

-- ssz_deserialize_size: equal (equal_of applied to ssz_decode_value.equalB and errNZ) and the witness.
#print axioms Ssz.ARM64.ssz_deserialize_size.equal
#print axioms Ssz.ARM64.ssz_deserialize_size.publicTrace
#print axioms Ssz.ARM64.ssz_deserialize_size.Witness.nonvacuous
#print axioms Ssz.ARM64.ssz_encode_value.equal
#print axioms Ssz.ARM64.ssz_encode_value.publicTrace
#print axioms Ssz.ARM64.ssz_serialize.publicTrace
#print axioms Ssz.ARM64.ssz_serialize_size.publicTrace

#print axioms Ssz.ARM64.ssz_deserialize.equal
#print axioms Ssz.ARM64.ssz_deserialize.publicTrace
#print axioms Ssz.ARM64.ssz_deserialize.Witness.nonvacuous

-- ssz_progressive_root and ssz_active_fields_word
#print axioms Ssz.ARM64.ssz_progressive_root.equal
#print axioms Ssz.ARM64.ssz_progressive_root.publicTrace
#print axioms Ssz.ARM64.ssz_progressive_root.Witness.nonvacuous
#print axioms Ssz.ARM64.ssz_active_fields_word.equal
#print axioms Ssz.ARM64.ssz_active_fields_word.public_trace
#print axioms Ssz.ARM64.ssz_active_fields_word.Example.nonvacuous
