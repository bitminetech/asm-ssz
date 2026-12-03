import SszModels.ARM64.Frame
import SszModels.ARM64.Decode

/-!
Kernel checks of the static frame discipline (`disciplineChecked`) and the own
stack bytes of each function. With the call graph of `SszModels.ARM64.Decode`
these give the stack bound of each function: its own frame plus the largest
bound among its callees, with 416 bytes for `crypto_sha256`.
-/

namespace Ssz.ARM64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_encode_value : disciplineChecked ⟨"ssz_encode_value", 0, 920, false⟩ = true ∧
    ownStack ⟨"ssz_encode_value", 0, 920, false⟩ = 144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_serialize_size : disciplineChecked ⟨"ssz_serialize_size", 928, 256, true⟩ = true ∧
    ownStack ⟨"ssz_serialize_size", 928, 256, true⟩ = 144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_serialize : disciplineChecked ⟨"ssz_serialize", 1184, 312, true⟩ = true ∧
    ownStack ⟨"ssz_serialize", 1184, 312, true⟩ = 144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_decode_value : disciplineChecked ⟨"ssz_decode_value", 1504, 2036, false⟩ = true ∧
    ownStack ⟨"ssz_decode_value", 1504, 2036, false⟩ = 192 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_deserialize_size : disciplineChecked ⟨"ssz_deserialize_size", 3552, 424, true⟩ = true ∧
    ownStack ⟨"ssz_deserialize_size", 3552, 424, true⟩ = 160 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_deserialize : disciplineChecked ⟨"ssz_deserialize", 3984, 716, true⟩ = true ∧
    ownStack ⟨"ssz_deserialize", 3984, 716, true⟩ = 160 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_hash_pair : disciplineChecked ⟨"ssz_hash_pair", 4704, 116, false⟩ = true ∧
    ownStack ⟨"ssz_hash_pair", 4704, 116, false⟩ = 96 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_value_level : disciplineChecked ⟨"ssz_value_level", 4832, 404, false⟩ = true ∧
    ownStack ⟨"ssz_value_level", 4832, 404, false⟩ = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_child_level : disciplineChecked ⟨"ssz_child_level", 5248, 284, false⟩ = true ∧
    ownStack ⟨"ssz_child_level", 5248, 284, false⟩ = 128 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_level_leaf : disciplineChecked ⟨"ssz_level_leaf", 5536, 216, false⟩ = true ∧
    ownStack ⟨"ssz_level_leaf", 5536, 216, false⟩ = 96 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_level_root : disciplineChecked ⟨"ssz_level_root", 5760, 156, false⟩ = true ∧
    ownStack ⟨"ssz_level_root", 5760, 156, false⟩ = 144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_subtree_root : disciplineChecked ⟨"ssz_subtree_root", 5920, 488, false⟩ = true ∧
    ownStack ⟨"ssz_subtree_root", 5920, 488, false⟩ = 128 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_hash_tree_root : disciplineChecked ⟨"ssz_hash_tree_root", 6416, 280, true⟩ = true ∧
    ownStack ⟨"ssz_hash_tree_root", 6416, 280, true⟩ = 128 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_get_generalized_index : disciplineChecked ⟨"ssz_get_generalized_index", 6704, 484, true⟩ = true ∧
    ownStack ⟨"ssz_get_generalized_index", 6704, 484, true⟩ = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_build_proof : disciplineChecked ⟨"ssz_build_proof", 7200, 764, true⟩ = true ∧
    ownStack ⟨"ssz_build_proof", 7200, 764, true⟩ = 192 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_verify_merkle_proof : disciplineChecked ⟨"ssz_verify_merkle_proof", 7968, 364, true⟩ = true ∧
    ownStack ⟨"ssz_verify_merkle_proof", 7968, 364, true⟩ = 224 := by decide +kernel

theorem all_disciplined : functions.all disciplineChecked = true := by
  simp only [functions, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨disciplined_encode_value.1, disciplined_serialize_size.1, disciplined_serialize.1, disciplined_decode_value.1, disciplined_deserialize_size.1, disciplined_deserialize.1, disciplined_hash_pair.1, disciplined_value_level.1, disciplined_child_level.1, disciplined_level_leaf.1, disciplined_level_root.1, disciplined_subtree_root.1, disciplined_hash_tree_root.1, disciplined_get_generalized_index.1, disciplined_build_proof.1, disciplined_verify_merkle_proof.1⟩

/-- Stack bytes of `crypto_sha256`: its SP is lowered by 416 and it calls nothing
(asm-crypto `callerStack`). -/
def shaStack : Nat := 416

/-- Stack bound of the functions that are not recursive, from their frames and
their callees. -/
theorem hash_pair_stack : ownStack ⟨"ssz_hash_pair", 4704, 116, false⟩ + shaStack = 512 := by
  rw [disciplined_hash_pair.2]; rfl

theorem verify_merkle_proof_stack :
    ownStack ⟨"ssz_verify_merkle_proof", 7968, 364, true⟩ + shaStack = 640 := by
  rw [disciplined_verify_merkle_proof.2]; rfl

theorem child_level_stack :
    ownStack ⟨"ssz_child_level", 5248, 284, false⟩ + ownStack ⟨"ssz_value_level", 4832, 404, false⟩ = 128 := by
  rw [disciplined_child_level.2, disciplined_value_level.2]

/-- Each turn of the merkleization recursion ssz_level_root, ssz_subtree_root,
ssz_level_leaf adds these bytes; ssz_encode_value adds 144 per nesting level and
ssz_decode_value 192. -/
theorem merkle_turn_stack :
    ownStack ⟨"ssz_level_root", 5760, 156, false⟩ + ownStack ⟨"ssz_subtree_root", 5920, 488, false⟩ +
      ownStack ⟨"ssz_level_leaf", 5536, 216, false⟩ = 368 := by
  rw [disciplined_level_root.2, disciplined_subtree_root.2, disciplined_level_leaf.2]

end Ssz.ARM64
