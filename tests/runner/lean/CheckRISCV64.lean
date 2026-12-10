-- Axiom audit of the RISC-V asm-ssz proofs. Run: lake env lean tests/runner/lean/CheckRISCV64.lean
-- Audits every checked RISC-V theorem. Each finished function has `#print axioms Ssz.RISCV64.<function>.equal`.
import SszProofs.RISCV64.ssz_encode_value.Static
import SszProofs.RISCV64.ssz_serialize_size.Static
import SszProofs.RISCV64.ssz_serialize.Static
import SszProofs.RISCV64.ssz_decode_value.Static
import SszProofs.RISCV64.ssz_deserialize_size.Static
import SszProofs.RISCV64.ssz_deserialize.Static
import SszProofs.RISCV64.ssz_hash_pair.Static
import SszProofs.RISCV64.ssz_value_level.Static
import SszProofs.RISCV64.ssz_child_level.Static
import SszProofs.RISCV64.ssz_level_leaf.Static
import SszProofs.RISCV64.ssz_level_root.Static
import SszProofs.RISCV64.ssz_subtree_root.Static
import SszProofs.RISCV64.ssz_hash_tree_root.Static
import SszProofs.RISCV64.ssz_get_generalized_index.Static
import SszProofs.RISCV64.ssz_build_proof.Static
import SszProofs.RISCV64.ssz_verify_merkle_proof.Static
import SszProofs.RISCV64.ssz_verify_merkle_proof.Main
import SszProofs.RISCV64.ssz_verify_merkle_proof.Example
import SszProofs.RISCV64.SailProjection
import SszProofs.RISCV64.SailRun
import SszProofs.RISCV64.Machine
import SszProofs.RISCV64.Steps
import SszProofs.RISCV64.Block
import SszProofs.RISCV64.ContractBridge
import SszProofs.RISCV64.ssz_hash_pair.Listed
import SszProofs.RISCV64.Execution
import SszProofs.RISCV64.ssz_hash_pair.Main
import SszProofs.RISCV64.LocalCallL
import SszProofs.RISCV64.ssz_value_level.Main
import SszProofs.RISCV64.ssz_hash_pair.Example
import SszProofs.RISCV64.ssz_get_generalized_index.Main
import SszProofs.RISCV64.ssz_get_generalized_index.Example
import SszProofs.RISCV64.ssz_child_level.Main
import SszProofs.RISCV64.ssz_child_level.Frame
import SszProofs.RISCV64.ssz_value_level.Example
import SszProofs.RISCV64.ssz_child_level.Example
import SszProofs.RISCV64.ssz_serialize_size.Main
import SszProofs.RISCV64.ssz_encode_value.Spec
import SszProofs.RISCV64.ssz_subtree_root.Main
import SszProofs.RISCV64.ssz_level_root.Witness
import SszProofs.RISCV64.ssz_subtree_root.Witness
import SszProofs.RISCV64.ssz_level_leaf.Witness
import SszProofs.RISCV64.ssz_level_root.Pub
import SszProofs.RISCV64.ssz_level_leaf.Pub
import SszProofs.RISCV64.MerkleRecPubMain
import SszProofs.RISCV64.ssz_hash_tree_root.Main
import SszProofs.RISCV64.ssz_hash_tree_root.Witness
import SszProofs.RISCV64.ssz_hash_tree_root.PubB
import SszProofs.RISCV64.ssz_hash_tree_root.PubH
import SszProofs.RISCV64.ssz_hash_tree_root.Final
import SszProofs.RISCV64.ssz_hash_tree_root.PubFinal
import SszProofs.RISCV64.ssz_encode_value.Main
import SszProofs.RISCV64.ssz_serialize_size.Equal
import SszProofs.RISCV64.ssz_build_proof.Main
import SszProofs.RISCV64.ssz_build_proof.Witness
import SszProofs.RISCV64.ssz_build_proof.PubLevels
import SszProofs.RISCV64.ssz_serialize.Equal
import SszProofs.RISCV64.ssz_serialize.PubTrace
import SszProofs.RISCV64.ssz_serialize_size.PubMain
import SszProofs.RISCV64.ssz_serialize_size.PubTrace
import SszProofs.RISCV64.ssz_serialize_size.Witness
import SszProofs.RISCV64.ssz_serialize.Witness
import SszProofs.RISCV64.ssz_encode_value.Witness
import SszProofs.RISCV64.ssz_decode_value.Witness
import SszProofs.RISCV64.ssz_decode_value.PubFinal
import SszProofs.RISCV64.ssz_deserialize_size.PubFinal
import SszProofs.RISCV64.ssz_deserialize_size.Witness
import SszProofs.RISCV64.ssz_deserialize.PubFinal
import SszProofs.RISCV64.ssz_deserialize.Witness
import SszProofs.RISCV64.MerkleRecMain
import SszProofs.RISCV64.MerkleRecPubMain
import SszProofs.RISCV64.ssz_progressive_root.Witness
import SszProofs.RISCV64.ssz_active_fields_word.Main
import SszProofs.RISCV64.ssz_active_fields_word.Example

#print axioms Ssz.RISCV64.SailPort.retireSsz_of_retireScalar
#print axioms Ssz.RISCV64.SailPort.ssz_retires
#print axioms Ssz.RISCV64.SailRun.local_sail_step
#print axioms Ssz.RISCV64.SailRun.sha_sail_step
#print axioms Ssz.RISCV64.SailRun.step_sail
#print axioms Ssz.RISCV64.SailRun.sail_of_runCall
#print axioms Ssz.RISCV64.SailRun.Placed.store
#print axioms Ssz.RISCV64.Machine.exec_of_runCall
#print axioms Ssz.RISCV64.Machine.exec_unique
#print axioms Ssz.RISCV64.Steps.runCall_local
#print axioms Ssz.RISCV64.Steps.runCall_sha
#print axioms Ssz.RISCV64.Steps.localAt_none
#print axioms Ssz.RISCV64.Block.runCall_block
#print axioms Ssz.RISCV64.Block.ready_of
#print axioms Ssz.RISCV64.Bytes.read8_write64
#print axioms Ssz.RISCV64.Bytes.read64_write64
#print axioms Ssz.RISCV64.ContractBridge.u64At_read64
#print axioms Ssz.RISCV64.runWith_unique
#print axioms Ssz.RISCV64.runWith_length
#print axioms Ssz.RISCV64.ssz_encode_value.decodes
#print axioms Ssz.RISCV64.ssz_encode_value.closed
#print axioms Ssz.RISCV64.ssz_encode_value.frame
#print axioms Ssz.RISCV64.ssz_serialize_size.decodes
#print axioms Ssz.RISCV64.ssz_serialize_size.closed
#print axioms Ssz.RISCV64.ssz_serialize_size.frame
#print axioms Ssz.RISCV64.ssz_serialize_size.callees_declared
#print axioms Ssz.RISCV64.ssz_serialize.decodes
#print axioms Ssz.RISCV64.ssz_serialize.closed
#print axioms Ssz.RISCV64.ssz_serialize.frame
#print axioms Ssz.RISCV64.ssz_serialize.callees_declared
#print axioms Ssz.RISCV64.ssz_decode_value.decodes
#print axioms Ssz.RISCV64.ssz_decode_value.closed
#print axioms Ssz.RISCV64.ssz_decode_value.frame
#print axioms Ssz.RISCV64.ssz_deserialize_size.decodes
#print axioms Ssz.RISCV64.ssz_deserialize_size.closed
#print axioms Ssz.RISCV64.ssz_deserialize_size.frame
#print axioms Ssz.RISCV64.ssz_deserialize.decodes
#print axioms Ssz.RISCV64.ssz_deserialize.closed
#print axioms Ssz.RISCV64.ssz_deserialize.frame
#print axioms Ssz.RISCV64.ssz_hash_pair.decodes
#print axioms Ssz.RISCV64.ssz_hash_pair.closed
#print axioms Ssz.RISCV64.ssz_hash_pair.frame
#print axioms Ssz.RISCV64.ssz_hash_pair.callees_declared
#print axioms Ssz.RISCV64.ssz_hash_pair.stack_budget
#print axioms Ssz.RISCV64.ssz_value_level.decodes
#print axioms Ssz.RISCV64.ssz_value_level.closed
#print axioms Ssz.RISCV64.ssz_value_level.frame
#print axioms Ssz.RISCV64.ssz_value_level.callees_declared
#print axioms Ssz.RISCV64.ssz_value_level.stack_budget
#print axioms Ssz.RISCV64.ssz_child_level.decodes
#print axioms Ssz.RISCV64.ssz_child_level.closed
#print axioms Ssz.RISCV64.ssz_child_level.frame
#print axioms Ssz.RISCV64.ssz_child_level.callees_declared
#print axioms Ssz.RISCV64.ssz_child_level.stack_budget
#print axioms Ssz.RISCV64.ssz_level_leaf.decodes
#print axioms Ssz.RISCV64.ssz_level_leaf.closed
#print axioms Ssz.RISCV64.ssz_level_leaf.frame
#print axioms Ssz.RISCV64.ssz_level_leaf.callees_declared
#print axioms Ssz.RISCV64.ssz_level_root.decodes
#print axioms Ssz.RISCV64.ssz_level_root.closed
#print axioms Ssz.RISCV64.ssz_level_root.frame
#print axioms Ssz.RISCV64.ssz_level_root.callees_declared
#print axioms Ssz.RISCV64.ssz_subtree_root.decodes
#print axioms Ssz.RISCV64.ssz_subtree_root.closed
#print axioms Ssz.RISCV64.ssz_subtree_root.frame
#print axioms Ssz.RISCV64.ssz_subtree_root.callees_declared
#print axioms Ssz.RISCV64.ssz_hash_tree_root.decodes
#print axioms Ssz.RISCV64.ssz_hash_tree_root.closed
#print axioms Ssz.RISCV64.ssz_hash_tree_root.frame
#print axioms Ssz.RISCV64.ssz_hash_tree_root.callees_declared
#print axioms Ssz.RISCV64.ssz_get_generalized_index.decodes
#print axioms Ssz.RISCV64.ssz_get_generalized_index.closed
#print axioms Ssz.RISCV64.ssz_get_generalized_index.frame
#print axioms Ssz.RISCV64.ssz_get_generalized_index.callees_declared
#print axioms Ssz.RISCV64.ssz_get_generalized_index.stack_budget
#print axioms Ssz.RISCV64.ssz_build_proof.decodes
#print axioms Ssz.RISCV64.ssz_build_proof.closed
#print axioms Ssz.RISCV64.ssz_build_proof.frame
#print axioms Ssz.RISCV64.ssz_build_proof.callees_declared
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.decodes
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.closed
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.frame
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.callees_declared
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.stack_budget
#print axioms Ssz.RISCV64.Seg.Seg.trans
#print axioms Ssz.RISCV64.Seg.sha_path
#print axioms Ssz.RISCV64.FrameMacros.enter
#print axioms Ssz.RISCV64.FrameMacros.leave
#print axioms Ssz.RISCV64.Copy32.copy32
#print axioms Ssz.RISCV64.Machine.stackUse_le
#print axioms Ssz.RISCV64.ssz_hash_pair.run
#print axioms Ssz.RISCV64.ssz_hash_pair.equal
#print axioms Ssz.RISCV64.ssz_hash_pair.public_trace
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.run
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.equal
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.public_trace
#print axioms Ssz.RISCV64.MachineL.exec_of_runCall
#print axioms Ssz.RISCV64.MachineL.equal_of_induction
#print axioms Ssz.RISCV64.MachineL.equal_restrict
#print axioms Ssz.RISCV64.LocalCallL.call
#print axioms Ssz.RISCV64.LocalCallL.sailAt
#print axioms Ssz.RISCV64.ssz_hash_pair.equal_machine0
#print axioms Ssz.RISCV64.ssz_hash_pair.Example.nonvacuous
#print axioms Ssz.RISCV64.ssz_value_level.equal
#print axioms Ssz.RISCV64.ssz_value_level.public_trace
#print axioms Ssz.RISCV64.ssz_get_generalized_index.equal
#print axioms Ssz.RISCV64.ssz_get_generalized_index.public_trace
#print axioms Ssz.RISCV64.ssz_get_generalized_index.Example.nonvacuous
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.equal_machine0
#print axioms Ssz.RISCV64.ssz_verify_merkle_proof.Example.nonvacuous
#print axioms Ssz.RISCV64.ssz_get_generalized_index.equal_machine0
#print axioms Ssz.RISCV64.ssz_child_level.calleeFrame_holds
#print axioms Ssz.RISCV64.ssz_child_level.equal
#print axioms Ssz.RISCV64.ssz_child_level.public_trace
#print axioms Ssz.RISCV64.ssz_child_level.equal_machine0
#print axioms Ssz.RISCV64.ssz_value_level.Example.nonvacuous
#print axioms Ssz.RISCV64.ssz_child_level.Example.nonvacuous
#print axioms Ssz.RISCV64.ssz_serialize_size.equal_of
#print axioms Ssz.RISCV64.ssz_serialize_size.runOk
#print axioms Ssz.RISCV64.ssz_serialize_size.callee_adm
#print axioms Ssz.RISCV64.ssz_level_leaf.equal
#print axioms Ssz.RISCV64.ssz_subtree_root.equal
#print axioms Ssz.RISCV64.ssz_level_root.equal
#print axioms Ssz.RISCV64.ssz_level_root.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_subtree_root.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_level_leaf.Witness.nonvacuous
#print axioms Ssz.RISCV64.MerkleRec.callTrace
#print axioms Ssz.RISCV64.ssz_hash_pair.hash_same
#print axioms Ssz.RISCV64.ssz_child_level.pubN
#print axioms Ssz.RISCV64.MerkleRec.leaf_pub
#print axioms Ssz.RISCV64.MerkleRec.publicTrace_root_of
#print axioms Ssz.RISCV64.MerkleRec.publicTrace_sub_of
#print axioms Ssz.RISCV64.MerkleRec.publicTrace_leaf_of
#print axioms Ssz.RISCV64.MerkleRec.sub_pub
#print axioms Ssz.RISCV64.ssz_level_root.publicTrace
#print axioms Ssz.RISCV64.ssz_subtree_root.publicTrace
#print axioms Ssz.RISCV64.ssz_level_leaf.publicTrace
#print axioms Ssz.RISCV64.ssz_hash_tree_root.equal
#print axioms Ssz.RISCV64.ssz_hash_tree_root.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_hash_tree_root.call1T
#print axioms Ssz.RISCV64.ssz_hash_tree_root.call2T
#print axioms Ssz.RISCV64.ssz_hash_tree_root.publicTrace
#print axioms Ssz.RISCV64.ssz_encode_value.equal
#print axioms Ssz.RISCV64.ssz_encode_value.public_trace
#print axioms Ssz.RISCV64.ssz_encode_value.encAll
#print axioms Ssz.RISCV64.ssz_serialize_size.equal
#print axioms Ssz.RISCV64.ssz_build_proof.equal
#print axioms Ssz.RISCV64.ssz_build_proof.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_build_proof.publicTrace
#print axioms Ssz.RISCV64.ssz_serialize.equal_of
#print axioms Ssz.RISCV64.ssz_serialize.equal
#print axioms Ssz.RISCV64.ssz_serialize.public_trace_of
#print axioms Ssz.RISCV64.ssz_serialize.public_trace
#print axioms Ssz.RISCV64.ssz_serialize_size.public_trace_of
#print axioms Ssz.RISCV64.ssz_serialize_size.public_trace
#print axioms Ssz.RISCV64.ssz_encode_value.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_serialize_size.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_serialize.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_decode_value.equal
#print axioms Ssz.RISCV64.ssz_decode_value.publicTrace
#print axioms Ssz.RISCV64.ssz_decode_value.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_deserialize_size.equal
#print axioms Ssz.RISCV64.ssz_deserialize_size.publicTrace
#print axioms Ssz.RISCV64.ssz_deserialize_size.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_deserialize.equal
#print axioms Ssz.RISCV64.ssz_deserialize.publicTrace
#print axioms Ssz.RISCV64.ssz_deserialize.Witness.nonvacuous

-- ssz_progressive_root and ssz_active_fields_word
#print axioms Ssz.RISCV64.ssz_progressive_root.equal
#print axioms Ssz.RISCV64.ssz_progressive_root.publicTrace
#print axioms Ssz.RISCV64.ssz_progressive_root.Witness.nonvacuous
#print axioms Ssz.RISCV64.ssz_active_fields_word.equal
#print axioms Ssz.RISCV64.ssz_active_fields_word.public_trace
#print axioms Ssz.RISCV64.ssz_active_fields_word.Example.nonvacuous
