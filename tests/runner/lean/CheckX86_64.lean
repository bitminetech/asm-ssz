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
import SszProofs.X86_64.ssz_encode_value.Body
import SszProofs.X86_64.ssz_encode_value.Witness
import SszProofs.X86_64.ssz_encode_value.PubNarrow
import SszProofs.X86_64.ssz_level_root.Step
import SszProofs.X86_64.Df
import SszProofs.X86_64.MerkleRecCall
import SszProofs.X86_64.ssz_level_leaf.Final
import SszProofs.X86_64.ssz_subtree_root.Code
import SszProofs.X86_64.ssz_level_leaf.Step
import SszProofs.X86_64.ssz_subtree_root.CallL2
import SszProofs.X86_64.MerkleRec
import SszProofs.X86_64.ssz_level_root.Witness
import SszProofs.X86_64.ssz_level_leaf.Witness
import SszProofs.X86_64.ssz_subtree_root.Witness
import SszProofs.X86_64.ssz_level_root.PubMix
import SszProofs.X86_64.ssz_level_root.Pub
import SszProofs.X86_64.ssz_child_level.PublicNarrow
import SszProofs.X86_64.ssz_level_leaf.Pub
import SszProofs.X86_64.MerkleRecPubMain
import SszProofs.X86_64.ssz_hash_tree_root.Witness
import SszProofs.X86_64.ssz_hash_tree_root.Pub
import SszProofs.X86_64.ssz_hash_tree_root.PubFinal
import SszProofs.X86_64.ssz_decode_value.Axioms
import SszProofs.X86_64.ssz_decode_value.Public
import SszProofs.X86_64.ssz_decode_value.Witness
import SszProofs.X86_64.ssz_deserialize.Main
import SszProofs.X86_64.ssz_deserialize.PublicClosing
import SszProofs.X86_64.ssz_deserialize.Witness
import SszProofs.X86_64.ssz_deserialize_size.PublicClosing
import SszProofs.X86_64.ssz_build_proof.Witness
import SszProofs.X86_64.ssz_build_proof.PubLevels
import SszProofs.X86_64.ssz_serialize_size.Axioms
import SszProofs.X86_64.ssz_serialize_size.PubMain
import SszProofs.X86_64.ssz_serialize.Axioms
import SszProofs.X86_64.ssz_serialize.PubMain
import SszProofs.X86_64.ssz_encode_value.PubFinal
import SszProofs.X86_64.ssz_serialize.Public
import SszProofs.X86_64.ssz_serialize_size.Public
import SszProofs.X86_64.MerkleRecMain
import SszProofs.X86_64.MerkleRecPubMain
import SszProofs.X86_64.ssz_progressive_root.Witness
import SszProofs.X86_64.ssz_active_fields_word.Equal
import SszProofs.X86_64.ssz_active_fields_word.Public
import SszProofs.X86_64.ssz_active_fields_word.Witness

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
#print axioms Ssz.X86_64.ssz_level_leaf.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_subtree_root.Witness.nonvacuous
-- Merkle helpers publicTrace, building blocks (not yet the three publicTrace): the two-run joint statement QP and its
-- induction from three step Props, the lift to the contracts (publicTrace_of, conditional on ∀ n, QP n), the call-site
-- lemma, ssz_hash_pair's trace from ctx.sha only, and ssz_level_root's local parts with exact access lists.
#print axioms Ssz.X86_64.MerkleRec.pub_lift
#print axioms Ssz.X86_64.MerkleRec.jointPub
#print axioms Ssz.X86_64.ssz_level_leaf.publicTrace_of
#print axioms Ssz.X86_64.ssz_subtree_root.publicTrace_of
#print axioms Ssz.X86_64.ssz_level_root.publicTrace_of
#print axioms Ssz.X86_64.MerkleRec.call_same
#print axioms Ssz.X86_64.ssz_hash_pair.publicTrace_ctx
#print axioms Ssz.X86_64.ssz_level_root.head_same
#print axioms Ssz.X86_64.ssz_level_root.Setup.post_acc
-- RootPubStep (the two-run induction step of ssz_level_root) and the narrow trace of ssz_child_level.
#print axioms Ssz.X86_64.MerkleRec.root_pub
#print axioms Ssz.X86_64.ssz_child_level.publicTraceN
-- LeafPubStep (the two-run induction step of ssz_level_leaf).
#print axioms Ssz.X86_64.MerkleRec.leaf_pub
-- SubPubStep (the two-run induction step of ssz_subtree_root) and the three publicTrace from jointPub.
#print axioms Ssz.X86_64.MerkleRec.sub_pub
#print axioms Ssz.X86_64.ssz_level_leaf.publicTrace
#print axioms Ssz.X86_64.ssz_subtree_root.publicTrace
#print axioms Ssz.X86_64.ssz_level_root.publicTrace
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
#print axioms Ssz.X86_64.ssz_encode_value.Setup.post_ref
#print axioms Ssz.X86_64.ssz_encode_value.eq_finish
-- `body_partial`: every call reaches label 90 with the walk's bytes within the step bound, or stops at label 40
-- (container) or label 70 (variable size elements); leaf, vector, PartRef, ByteList, BitList with its delimiter,
-- label 60 with fixed-size elements are proved.
#print axioms Ssz.X86_64.ssz_encode_value.Setup.body_partial
#print axioms Ssz.X86_64.ssz_encode_value.Setup.part_run
#print axioms Ssz.X86_64.ssz_encode_value.Setup.bits_run
#print axioms Ssz.X86_64.ssz_encode_value.Setup.run60
#print axioms Ssz.X86_64.ssz_encode_value.Setup.outH_patch
#print axioms Ssz.X86_64.ssz_encode_value.Setup.var_entry
-- ssz_encode_value: `equal` (spec.Equal .x86_64 stepB machine, stepB = 128 * (2 * levels * length + 1)) from
-- `body_ok : BodyOK`: `body_partial` plus label 70/71 (`var_run`: offset table of holes, dword patch, nested calls)
-- and label 40 (`fields_run`: pass 1 with holes for variable fields, pass 2 patch then call).
#print axioms Ssz.X86_64.ssz_encode_value.equal
#print axioms Ssz.X86_64.ssz_encode_value.body_ok
#print axioms Ssz.X86_64.ssz_encode_value.Setup.var_run
#print axioms Ssz.X86_64.ssz_encode_value.Setup.fields_run
-- ssz_encode_value non-vacuity: a container with one Boolean field, measure mode (write 0), 1728-byte stack.
#print axioms Ssz.X86_64.ssz_encode_value.Witness.nonvacuous
-- The two-run proof includes refusal, cursor rollback, both field passes and bounds on recursive calls.
#print axioms Ssz.X86_64.ssz_encode_value.publicTrace
#print axioms Ssz.X86_64.ssz_encode_value.publicTraceN
#print axioms Ssz.X86_64.ssz_encode_value.traceN_of_step
#print axioms Ssz.X86_64.ssz_encode_value.publicTrace_of_traceN
-- ssz_hash_tree_root: `equal` proves `spec.Equal .x86_64 stepBound alignedMachine`, where `alignedMachine` is the
-- shared machine with `link.base % 8 = 0` added to `admissible` (`.p2align 3` before the zero hash table; the
-- artifact check checks the section alignment). The descriptor end of the contract entry gives
-- type + fieldsOffset < 2^64. `equal_of_edge` is the same proof on the shared machine with both facts as a hypothesis.
-- The level_root call uses the tight-bound joint induction `MerkleTight` (root l*304+512).
#print axioms Ssz.X86_64.ssz_hash_tree_root.equal
#print axioms Ssz.X86_64.ssz_hash_tree_root.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_hash_tree_root.equal_of_edge
-- publicTrace: the level_root call uses the two-run induction at the tight bounds with the narrow agreement sets
-- (pubSh: the Ctx fields read, not Ctx bytes 24..32 nor 48..64) `MerkleTight.jointT`, `MerkleTight.rootPubT`.
#print axioms Ssz.X86_64.ssz_hash_tree_root.publicTrace
-- ssz_decode_value: exact baseline, public trace and witness, followed by decoder lemmas.
#print axioms Ssz.X86_64.ssz_decode_value.equal
#print axioms Ssz.X86_64.ssz_decode_value.publicTrace
#print axioms Ssz.X86_64.ssz_decode_value.equal_of_body
#print axioms Ssz.X86_64.ssz_decode_value.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_decode_value.equal_lift
#print axioms Ssz.X86_64.ssz_decode_value.Setup.enter
#print axioms Ssz.X86_64.ssz_decode_value.Setup.post
#print axioms Ssz.X86_64.ssz_decode_value.Setup.refuse
#print axioms Ssz.X86_64.ssz_decode_value.holds_append
#print axioms Ssz.X86_64.ssz_decode_value.storesIn
#print axioms Ssz.X86_64.ssz_decode_value.selfCallOK
#print axioms Ssz.X86_64.ssz_decode_value.path_pro
#print axioms Ssz.X86_64.ssz_decode_value.path_d
#print axioms Ssz.X86_64.ssz_decode_value.path_g
#print axioms Ssz.X86_64.ssz_decode_value.equal_of_open
#print axioms Ssz.X86_64.ssz_deserialize.equal
#print axioms Ssz.X86_64.ssz_deserialize.publicTrace
#print axioms Ssz.X86_64.ssz_deserialize.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_deserialize_size.equal
#print axioms Ssz.X86_64.ssz_deserialize_size.publicTrace
#print axioms Ssz.X86_64.ssz_deserialize_size.Witness.nonvacuous
-- ssz_build_proof: `equal` proves `spec.Equal .x86_64 stepBound machine`, where `machine` is the shared machine
-- with `link.base % 8 = 0` added to `admissible` (`Aligned.alignedMachine`: SETUP_CTX points ctx.zero at
-- `link.base + 0x2170`, and the `ssz_subtree_root` entry asks `ctxZero % 8 = 0`). `fields_fit` takes
-- `type + fieldsOffset < 2^64` from the entry's last conjunct. `Witness.nonvacuous` is one concrete entry that meets
-- `spec.entry` and `machine.admissible`. publicTrace is not proved yet. The building blocks follow: the head, the
-- level induction `levels`, the mixin turn, the tree loop, label 70 and the exits.
#print axioms Ssz.X86_64.ssz_build_proof.equal
#print axioms Ssz.X86_64.ssz_build_proof.publicTrace
#print axioms Ssz.X86_64.ssz_build_proof.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_build_proof.Setup.head
#print axioms Ssz.X86_64.ssz_build_proof.Setup.ctx_part
#print axioms Ssz.X86_64.ssz_build_proof.Setup.slot_part
#print axioms Ssz.X86_64.ssz_build_proof.Setup.bp_setup
#print axioms Ssz.X86_64.ssz_build_proof.Setup.zero_aligned
#print axioms Ssz.X86_64.ssz_build_proof.Setup.refuse
#print axioms Ssz.X86_64.ssz_build_proof.Setup.post
#print axioms Ssz.X86_64.ssz_build_proof.Setup.inv_frame
#print axioms Ssz.X86_64.ssz_build_proof.Setup.call_value
#print axioms Ssz.X86_64.ssz_build_proof.Setup.work_part
#print axioms Ssz.X86_64.ssz_build_proof.Setup.seg31
#print axioms Ssz.X86_64.ssz_build_proof.Setup.seg38
#print axioms Ssz.X86_64.ssz_build_proof.Setup.call_child
#print axioms Ssz.X86_64.ssz_build_proof.Setup.seg_next
#print axioms Ssz.X86_64.ssz_build_proof.Setup.seg70_one
#print axioms Ssz.X86_64.ssz_build_proof.Setup.seg70_zero
-- the mixin turn (left node = lengthWord, right node = ssz_subtree_root at the tight bound, PATH_INTO_MIXIN) and the
-- tree loop of a level (labels 35/36 against `treeLoop`, with the ssz_subtree_root calls of pass 1).
#print axioms Ssz.X86_64.ssz_build_proof.Setup.call_sub
#print axioms Ssz.X86_64.ssz_build_proof.Setup.seg_mix
#print axioms Ssz.X86_64.ssz_build_proof.Setup.tree_turn
#print axioms Ssz.X86_64.ssz_build_proof.Setup.tree_loop
-- The native serialization callers compose the encoder equality and public trace.
#print axioms Ssz.X86_64.ssz_serialize_size.equal
#print axioms Ssz.X86_64.ssz_serialize_size.publicTrace
#print axioms Ssz.X86_64.ssz_serialize_size.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_serialize_size.public_trace_of_callee
#print axioms Ssz.X86_64.ssz_serialize.equal
#print axioms Ssz.X86_64.ssz_serialize.publicTrace
#print axioms Ssz.X86_64.ssz_serialize.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_serialize.public_trace_of_callee

-- ssz_progressive_root and ssz_active_fields_word
#print axioms Ssz.X86_64.ssz_progressive_root.equal
#print axioms Ssz.X86_64.ssz_progressive_root.publicTrace
#print axioms Ssz.X86_64.ssz_progressive_root.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_active_fields_word.equal
#print axioms Ssz.X86_64.ssz_active_fields_word.publicTrace
#print axioms Ssz.X86_64.ssz_active_fields_word.Witness.nonvacuous
