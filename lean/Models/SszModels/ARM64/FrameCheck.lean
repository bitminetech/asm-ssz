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
theorem disciplined_encode_value : disciplineChecked ⟨"ssz_encode_value", 4880, 976, false⟩ = true ∧
    ownStack ⟨"ssz_encode_value", 4880, 976, false⟩ = 144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_serialize_size : disciplineChecked ⟨"ssz_serialize_size", 5856, 260, true⟩ = true ∧
    ownStack ⟨"ssz_serialize_size", 5856, 260, true⟩ = 144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_serialize : disciplineChecked ⟨"ssz_serialize", 6128, 316, true⟩ = true ∧
    ownStack ⟨"ssz_serialize", 6128, 316, true⟩ = 144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_decode_value : disciplineChecked ⟨"ssz_decode_value", 6448, 2048, false⟩ = true ∧
    ownStack ⟨"ssz_decode_value", 6448, 2048, false⟩ = 192 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_deserialize_size : disciplineChecked ⟨"ssz_deserialize_size", 8496, 424, true⟩ = true ∧
    ownStack ⟨"ssz_deserialize_size", 8496, 424, true⟩ = 160 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_deserialize : disciplineChecked ⟨"ssz_deserialize", 8928, 716, true⟩ = true ∧
    ownStack ⟨"ssz_deserialize", 8928, 716, true⟩ = 160 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_hash_pair : disciplineChecked ⟨"ssz_hash_pair", 0, 116, false⟩ = true ∧
    ownStack ⟨"ssz_hash_pair", 0, 116, false⟩ = 96 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_value_level : disciplineChecked ⟨"ssz_value_level", 128, 484, false⟩ = true ∧
    ownStack ⟨"ssz_value_level", 128, 484, false⟩ = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_child_level : disciplineChecked ⟨"ssz_child_level", 624, 344, false⟩ = true ∧
    ownStack ⟨"ssz_child_level", 624, 344, false⟩ = 128 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_level_leaf : disciplineChecked ⟨"ssz_level_leaf", 976, 232, false⟩ = true ∧
    ownStack ⟨"ssz_level_leaf", 976, 232, false⟩ = 96 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_level_root : disciplineChecked ⟨"ssz_level_root", 1216, 204, false⟩ = true ∧
    ownStack ⟨"ssz_level_root", 1216, 204, false⟩ = 144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_subtree_root : disciplineChecked ⟨"ssz_subtree_root", 1424, 488, false⟩ = true ∧
    ownStack ⟨"ssz_subtree_root", 1424, 488, false⟩ = 128 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_progressive_root : disciplineChecked ⟨"ssz_progressive_root", 1920, 236, false⟩ = true ∧
    ownStack ⟨"ssz_progressive_root", 1920, 236, false⟩ = 144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_active_fields_word : disciplineChecked ⟨"ssz_active_fields_word", 2160, 84, false⟩ = true ∧
    ownStack ⟨"ssz_active_fields_word", 2160, 84, false⟩ = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_hash_tree_root : disciplineChecked ⟨"ssz_hash_tree_root", 2256, 280, true⟩ = true ∧
    ownStack ⟨"ssz_hash_tree_root", 2256, 280, true⟩ = 128 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_get_generalized_index : disciplineChecked ⟨"ssz_get_generalized_index", 2544, 824, true⟩ = true ∧
    ownStack ⟨"ssz_get_generalized_index", 2544, 824, true⟩ = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_build_proof : disciplineChecked ⟨"ssz_build_proof", 3376, 1128, true⟩ = true ∧
    ownStack ⟨"ssz_build_proof", 3376, 1128, true⟩ = 208 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_verify_merkle_proof : disciplineChecked ⟨"ssz_verify_merkle_proof", 4512, 364, true⟩ = true ∧
    ownStack ⟨"ssz_verify_merkle_proof", 4512, 364, true⟩ = 224 := by decide +kernel

theorem all_disciplined : functions.all disciplineChecked = true := by
  simp only [functions, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨disciplined_hash_pair.1, disciplined_value_level.1, disciplined_child_level.1, disciplined_level_leaf.1, disciplined_level_root.1, disciplined_subtree_root.1, disciplined_progressive_root.1, disciplined_active_fields_word.1, disciplined_hash_tree_root.1, disciplined_get_generalized_index.1, disciplined_build_proof.1, disciplined_verify_merkle_proof.1, disciplined_encode_value.1, disciplined_serialize_size.1, disciplined_serialize.1, disciplined_decode_value.1, disciplined_deserialize_size.1, disciplined_deserialize.1⟩

/-- Stack bytes of `crypto_sha256`: its SP is lowered by 416 and it calls nothing
(asm-crypto `callerStack`). -/
def shaStack : Nat := 416

/-- Stack bound of the functions that are not recursive, from their frames and
their callees. -/
theorem hash_pair_stack : ownStack ⟨"ssz_hash_pair", 0, 116, false⟩ + shaStack = 512 := by
  rw [disciplined_hash_pair.2]; rfl

theorem verify_merkle_proof_stack :
    ownStack ⟨"ssz_verify_merkle_proof", 4512, 364, true⟩ + shaStack = 640 := by
  rw [disciplined_verify_merkle_proof.2]; rfl

theorem child_level_stack :
    ownStack ⟨"ssz_child_level", 624, 344, false⟩ + ownStack ⟨"ssz_value_level", 128, 484, false⟩ = 128 := by
  rw [disciplined_child_level.2, disciplined_value_level.2]

/-- Each turn of the merkleization recursion ssz_level_root, ssz_subtree_root,
ssz_level_leaf adds these bytes; ssz_encode_value adds 144 per nesting level and
ssz_decode_value 192. -/
theorem merkle_turn_stack :
    ownStack ⟨"ssz_level_root", 1216, 204, false⟩ + ownStack ⟨"ssz_subtree_root", 1424, 488, false⟩ +
      ownStack ⟨"ssz_level_leaf", 976, 232, false⟩ = 368 := by
  rw [disciplined_level_root.2, disciplined_subtree_root.2, disciplined_level_leaf.2]

end Ssz.ARM64
