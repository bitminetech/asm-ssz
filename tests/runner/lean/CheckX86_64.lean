-- Axiom audit of the x86-64 asm-ssz proofs. Run: lake env lean tests/runner/lean/CheckX86_64.lean
-- When an `equal` lands, add `#print axioms Ssz.X86_64.<function>.equal` here.
-- Allowed: propext, Classical.choice, Quot.sound.
import SszModels.X86_64.Coverage
import SszProofs.X86_64.Memory
import SszProofs.X86_64.Step
import SszProofs.X86_64.ShaCall
import SszProofs.X86_64.Block
import SszProofs.X86_64.Enter
import SszProofs.X86_64.hash_pair.Code
import SszProofs.X86_64.ssz_hash_pair.Witness
import SszProofs.X86_64.ssz_verify_merkle_proof.Witness
import SszProofs.X86_64.ssz_get_generalized_index.Witness
import SszProofs.X86_64.ssz_value_level.Witness
import SszProofs.X86_64.LocalCall
import SszProofs.X86_64.ssz_child_level.Witness
import SszProofs.X86_64.ssz_child_level.Public
import SszProofs.X86_64.ssz_encode_value.Copy
import SszProofs.X86_64.ssz_encode_value.Shrink
import SszProofs.X86_64.ssz_encode_value.VarB
import SszProofs.X86_64.ssz_level_root.Step
import SszProofs.X86_64.Df
import SszProofs.X86_64.MerkleRecCall
import SszProofs.X86_64.ssz_level_leaf.Final
import SszProofs.X86_64.ssz_subtree_root.Code
import SszProofs.X86_64.ssz_level_leaf.Step
import SszProofs.X86_64.ssz_subtree_root.CallL2
import SszProofs.X86_64.MerkleRec
import SszProofs.X86_64.ssz_level_root.Witness

#print axioms Ssz.X86_64.image_decodes_fully
#print axioms Ssz.X86_64.routines_cert
#print axioms Ssz.X86_64.text_tiled
#print axioms Ssz.X86_64.sha_fields_are_calls
#print axioms Ssz.X86_64.fetch_at
#print axioms Ssz.X86_64.Run.local
#print axioms Ssz.X86_64.lift_sha
#print axioms Ssz.X86_64.run_block
#print axioms Ssz.X86_64.TextLoaded.store
#print axioms Ssz.X86_64.store_apart
#print axioms Ssz.X86_64.store_load_byte
#print axioms Ssz.X86_64.load_store
#print axioms Ssz.X86_64.push_step
#print axioms Ssz.X86_64.pop_step
#print axioms Ssz.X86_64.call_step
#print axioms Ssz.X86_64.ret_step
#print axioms Ssz.X86_64.subRsp_step
#print axioms Ssz.X86_64.addRsp_step
#print axioms Ssz.X86_64.zeroEax_step
#print axioms Ssz.X86_64.enter_run
#print axioms Ssz.X86_64.hash_pair.pre_decodes
#print axioms Ssz.X86_64.hash_pair.post_decodes
#print axioms Ssz.X86_64.hash_pair.call_field
#print axioms Ssz.X86_64.hash_pair.plain
#print axioms Ssz.X86_64.ssz_hash_pair.equal
#print axioms Ssz.X86_64.ssz_hash_pair.publicTrace
#print axioms Ssz.X86_64.ssz_hash_pair.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_verify_merkle_proof.equal
#print axioms Ssz.X86_64.ssz_verify_merkle_proof.publicTrace
#print axioms Ssz.X86_64.ssz_verify_merkle_proof.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_get_generalized_index.equal
#print axioms Ssz.X86_64.ssz_get_generalized_index.publicTrace
#print axioms Ssz.X86_64.ssz_get_generalized_index.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_value_level.equal
#print axioms Ssz.X86_64.ssz_value_level.publicTrace
#print axioms Ssz.X86_64.ssz_value_level.Witness.nonvacuous
#print axioms Ssz.X86_64.LocalCall.call
#print axioms Ssz.X86_64.LocalCall.equal_of_induction
#print axioms Ssz.X86_64.ssz_child_level.equal
#print axioms Ssz.X86_64.ssz_child_level.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_child_level.publicTrace
#print axioms Ssz.X86_64.ssz_encode_value.copy_run
#print axioms Ssz.X86_64.ssz_encode_value.movsb_step
#print axioms Ssz.X86_64.MerkleRec.equalAt_mono
#print axioms Ssz.X86_64.ssz_level_root.step
-- Direction flag: no asm-ssz or crypto_sha256 instruction changes it (Machine.Returned clause).
#print axioms Ssz.X86_64.Run.df
#print axioms Ssz.X86_64.Machine.Exec.df
-- Merkle helpers, building blocks (no `equal` yet): generic call piece, ssz_level_leaf head and exit.
#print axioms Ssz.X86_64.MerkleRec.call_piece
#print axioms Ssz.X86_64.ssz_level_leaf.Setup.dispatch
#print axioms Ssz.X86_64.ssz_level_leaf.Setup.post
#print axioms Ssz.X86_64.ssz_level_leaf.copy_run
-- ssz_level_leaf induction step (EqualAt from the ssz_level_root callee's EqualAt).
#print axioms Ssz.X86_64.ssz_level_leaf.step
-- ssz_subtree_root, building blocks and induction step (EqualAt from the ssz_level_leaf callee's EqualAt).
#print axioms Ssz.X86_64.ssz_subtree_root.Setup.head
#print axioms Ssz.X86_64.ssz_subtree_root.Setup.zero_path
#print axioms Ssz.X86_64.ssz_subtree_root.Setup.count_part
#print axioms Ssz.X86_64.ssz_subtree_root.Setup.work_part
#print axioms Ssz.X86_64.ssz_subtree_root.Setup.hash_call
#print axioms Ssz.X86_64.ssz_subtree_root.Setup.leaf_call
#print axioms Ssz.X86_64.ssz_subtree_root.Setup.leaf_loop
#print axioms Ssz.X86_64.ssz_subtree_root.Setup.close_loop
#print axioms Ssz.X86_64.ssz_subtree_root.step
-- The joint induction of ssz_level_leaf, ssz_subtree_root, ssz_level_root on the measure, and the three `equal`
-- theorems against the contracts (stack bound recursiveStack, step bounds leafS, subS, rootS of the nesting).
#print axioms Ssz.X86_64.MerkleRec.joint
#print axioms Ssz.X86_64.ssz_level_leaf.equal
#print axioms Ssz.X86_64.ssz_subtree_root.equal
#print axioms Ssz.X86_64.ssz_level_root.equal
#print axioms Ssz.X86_64.ssz_level_root.Witness.nonvacuous
-- ssz_encode_value, building blocks (no `equal` yet): `equal_of_body` reduces `equal` to `BodyOK` (the body of one
-- call to label 90); the induction on levels (`equalL_of_body`), the shrink to 12 x 144 bytes, the recursive call
-- (`call_run`), COPY_OUT, the leaf path, the composite element loop and the tail are proved.
#print axioms Ssz.X86_64.ssz_encode_value.equal_of_body
#print axioms Ssz.X86_64.ssz_encode_value.equalL_of_body
#print axioms Ssz.X86_64.ssz_encode_value.Setup.call_run
#print axioms Ssz.X86_64.ssz_encode_value.Setup.copy_out
#print axioms Ssz.X86_64.ssz_encode_value.Setup.leaf_run
#print axioms Ssz.X86_64.ssz_encode_value.Setup.elem_loop
#print axioms Ssz.X86_64.ssz_encode_value.Setup.dispatch
#print axioms Ssz.X86_64.ssz_encode_value.Setup.post
-- `body_partial`: every call reaches label 90 with the walk's bytes within the step bound, or stops at label 40
-- (container) or label 70 (variable size elements); leaf, vector, PartRef, ByteList, BitList with its delimiter,
-- label 60 with fixed-size elements are proved.
#print axioms Ssz.X86_64.ssz_encode_value.Setup.body_partial
#print axioms Ssz.X86_64.ssz_encode_value.Setup.part_run
#print axioms Ssz.X86_64.ssz_encode_value.Setup.bits_run
#print axioms Ssz.X86_64.ssz_encode_value.Setup.run60
#print axioms Ssz.X86_64.ssz_encode_value.Setup.outH_patch
#print axioms Ssz.X86_64.ssz_encode_value.Setup.var_entry
