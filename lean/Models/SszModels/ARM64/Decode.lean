import SszModels.ARM64.Layout

/-!
Closed kernel computations over the unchanged imported decoder. They establish
decode coverage, the permitted instruction vocabulary, the absence of X18, the
local control-flow layout and the call graph of the whole asm-ssz ARM64 image.
They do not establish termination or functional behaviour.
-/

namespace Ssz.ARM64

set_option maxRecDepth 100000 in
/-- The recorded functions are in order, do not overlap, are 16-byte aligned and
end before the zero hash table. -/
theorem functions_disjoint : functionsDisjoint functions = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem relocations_inside : relocationsInside = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_encode_value_0 : checkRange ⟨"ssz_encode_value", 4880, 976, false⟩ 0 61 = true ∧
    calleesRange ⟨"ssz_encode_value", 4880, 976, false⟩ 0 61 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_encode_value_1 : checkRange ⟨"ssz_encode_value", 4880, 976, false⟩ 61 61 = true ∧
    calleesRange ⟨"ssz_encode_value", 4880, 976, false⟩ 61 61 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_encode_value_2 : checkRange ⟨"ssz_encode_value", 4880, 976, false⟩ 122 61 = true ∧
    calleesRange ⟨"ssz_encode_value", 4880, 976, false⟩ 122 61 = ["ssz_encode_value", "ssz_encode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_encode_value_3 : checkRange ⟨"ssz_encode_value", 4880, 976, false⟩ 183 61 = true ∧
    calleesRange ⟨"ssz_encode_value", 4880, 976, false⟩ 183 61 = ["ssz_encode_value", "ssz_encode_value"] := by decide +kernel

/-- `ssz_encode_value` passes the layout check and calls exactly these functions, in order.
The check runs in ranges of at most 61 instructions, one kernel check each. -/
theorem checked_encode_value : checkFunction ⟨"ssz_encode_value", 4880, 976, false⟩ = true ∧
    calleesOf ⟨"ssz_encode_value", 4880, 976, false⟩ = ["ssz_encode_value", "ssz_encode_value", "ssz_encode_value", "ssz_encode_value"] := by
  have hb : (⟨"ssz_encode_value", 4880, 976, false⟩ : FunctionEntry).bytes / 4 = [61, 61, 61, 61].sum := by decide
  refine ⟨checkFunction_blocks _ [61, 61, 61, 61] hb (by decide) ?_, ?_⟩
  · simp only [checkBlocks, Nat.reduceAdd, checked_encode_value_0.1, checked_encode_value_1.1, checked_encode_value_2.1, checked_encode_value_3.1, Bool.and_self]
  · rw [calleesOf_blocks _ [61, 61, 61, 61] hb]
    simp only [calleesBlocks, Nat.reduceAdd, checked_encode_value_0.2, checked_encode_value_1.2, checked_encode_value_2.2, checked_encode_value_3.2]
    <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_serialize_size` passes the layout check and calls exactly these functions, in order. -/
theorem checked_serialize_size : checkFunction ⟨"ssz_serialize_size", 5856, 260, true⟩ = true ∧
    calleesOf ⟨"ssz_serialize_size", 5856, 260, true⟩ = ["ssz_encode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_serialize` passes the layout check and calls exactly these functions, in order. -/
theorem checked_serialize : checkFunction ⟨"ssz_serialize", 6128, 316, true⟩ = true ∧
    calleesOf ⟨"ssz_serialize", 6128, 316, true⟩ = ["ssz_encode_value", "ssz_encode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_decode_value_0 : checkRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 0 64 = true ∧
    calleesRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 0 64 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_decode_value_1 : checkRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 64 64 = true ∧
    calleesRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 64 64 = ["ssz_decode_value", "ssz_decode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_decode_value_2 : checkRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 128 64 = true ∧
    calleesRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 128 64 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_decode_value_3 : checkRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 64 = true ∧
    calleesRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 64 = ["ssz_decode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_decode_value_4 : checkRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 256 64 = true ∧
    calleesRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 256 64 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_decode_value_5 : checkRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 320 64 = true ∧
    calleesRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 320 64 = ["ssz_decode_value", "ssz_decode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_decode_value_6 : checkRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 384 64 = true ∧
    calleesRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 384 64 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_decode_value_7 : checkRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 448 64 = true ∧
    calleesRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 448 64 = ["ssz_decode_value"] := by decide +kernel

/-- `ssz_decode_value` passes the layout check and calls exactly these functions, in order.
The check runs in ranges of at most 64 instructions, one kernel check each. -/
theorem checked_decode_value : checkFunction ⟨"ssz_decode_value", 6448, 2048, false⟩ = true ∧
    calleesOf ⟨"ssz_decode_value", 6448, 2048, false⟩ = ["ssz_decode_value", "ssz_decode_value", "ssz_decode_value", "ssz_decode_value", "ssz_decode_value", "ssz_decode_value"] := by
  have hb : (⟨"ssz_decode_value", 6448, 2048, false⟩ : FunctionEntry).bytes / 4 = [64, 64, 64, 64, 64, 64, 64, 64].sum := by decide
  refine ⟨checkFunction_blocks _ [64, 64, 64, 64, 64, 64, 64, 64] hb (by decide) ?_, ?_⟩
  · simp only [checkBlocks, Nat.reduceAdd, checked_decode_value_0.1, checked_decode_value_1.1, checked_decode_value_2.1, checked_decode_value_3.1, checked_decode_value_4.1, checked_decode_value_5.1, checked_decode_value_6.1, checked_decode_value_7.1, Bool.and_self]
  · rw [calleesOf_blocks _ [64, 64, 64, 64, 64, 64, 64, 64] hb]
    simp only [calleesBlocks, Nat.reduceAdd, checked_decode_value_0.2, checked_decode_value_1.2, checked_decode_value_2.2, checked_decode_value_3.2, checked_decode_value_4.2, checked_decode_value_5.2, checked_decode_value_6.2, checked_decode_value_7.2]
    <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_deserialize_size_0 : checkRange ⟨"ssz_deserialize_size", 8496, 424, true⟩ 0 53 = true ∧
    calleesRange ⟨"ssz_deserialize_size", 8496, 424, true⟩ 0 53 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_deserialize_size_1 : checkRange ⟨"ssz_deserialize_size", 8496, 424, true⟩ 53 53 = true ∧
    calleesRange ⟨"ssz_deserialize_size", 8496, 424, true⟩ 53 53 = ["ssz_decode_value", "ssz_decode_value"] := by decide +kernel

/-- `ssz_deserialize_size` passes the layout check and calls exactly these functions, in order.
The check runs in ranges of at most 53 instructions, one kernel check each. -/
theorem checked_deserialize_size : checkFunction ⟨"ssz_deserialize_size", 8496, 424, true⟩ = true ∧
    calleesOf ⟨"ssz_deserialize_size", 8496, 424, true⟩ = ["ssz_decode_value", "ssz_decode_value"] := by
  have hb : (⟨"ssz_deserialize_size", 8496, 424, true⟩ : FunctionEntry).bytes / 4 = [53, 53].sum := by decide
  refine ⟨checkFunction_blocks _ [53, 53] hb (by decide) ?_, ?_⟩
  · simp only [checkBlocks, Nat.reduceAdd, checked_deserialize_size_0.1, checked_deserialize_size_1.1, Bool.and_self]
  · rw [calleesOf_blocks _ [53, 53] hb]
    simp only [calleesBlocks, Nat.reduceAdd, checked_deserialize_size_0.2, checked_deserialize_size_1.2]
    <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_deserialize_0 : checkRange ⟨"ssz_deserialize", 8928, 716, true⟩ 0 60 = true ∧
    calleesRange ⟨"ssz_deserialize", 8928, 716, true⟩ 0 60 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_deserialize_1 : checkRange ⟨"ssz_deserialize", 8928, 716, true⟩ 60 60 = true ∧
    calleesRange ⟨"ssz_deserialize", 8928, 716, true⟩ 60 60 = ["ssz_decode_value", "ssz_decode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_deserialize_2 : checkRange ⟨"ssz_deserialize", 8928, 716, true⟩ 120 59 = true ∧
    calleesRange ⟨"ssz_deserialize", 8928, 716, true⟩ 120 59 = ["ssz_decode_value", "ssz_decode_value"] := by decide +kernel

/-- `ssz_deserialize` passes the layout check and calls exactly these functions, in order.
The check runs in ranges of at most 60 instructions, one kernel check each. -/
theorem checked_deserialize : checkFunction ⟨"ssz_deserialize", 8928, 716, true⟩ = true ∧
    calleesOf ⟨"ssz_deserialize", 8928, 716, true⟩ = ["ssz_decode_value", "ssz_decode_value", "ssz_decode_value", "ssz_decode_value"] := by
  have hb : (⟨"ssz_deserialize", 8928, 716, true⟩ : FunctionEntry).bytes / 4 = [60, 60, 59].sum := by decide
  refine ⟨checkFunction_blocks _ [60, 60, 59] hb (by decide) ?_, ?_⟩
  · simp only [checkBlocks, Nat.reduceAdd, checked_deserialize_0.1, checked_deserialize_1.1, checked_deserialize_2.1, Bool.and_self]
  · rw [calleesOf_blocks _ [60, 60, 59] hb]
    simp only [calleesBlocks, Nat.reduceAdd, checked_deserialize_0.2, checked_deserialize_1.2, checked_deserialize_2.2]
    <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_hash_pair` passes the layout check and calls exactly these functions, in order. -/
theorem checked_hash_pair : checkFunction ⟨"ssz_hash_pair", 0, 116, false⟩ = true ∧
    calleesOf ⟨"ssz_hash_pair", 0, 116, false⟩ = ["crypto_sha256"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_value_level_0 : checkRange ⟨"ssz_value_level", 128, 484, false⟩ 0 61 = true ∧
    calleesRange ⟨"ssz_value_level", 128, 484, false⟩ 0 61 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_value_level_1 : checkRange ⟨"ssz_value_level", 128, 484, false⟩ 61 60 = true ∧
    calleesRange ⟨"ssz_value_level", 128, 484, false⟩ 61 60 = [] := by decide +kernel

/-- `ssz_value_level` passes the layout check and calls exactly these functions, in order.
The check runs in ranges of at most 61 instructions, one kernel check each. -/
theorem checked_value_level : checkFunction ⟨"ssz_value_level", 128, 484, false⟩ = true ∧
    calleesOf ⟨"ssz_value_level", 128, 484, false⟩ = [] := by
  have hb : (⟨"ssz_value_level", 128, 484, false⟩ : FunctionEntry).bytes / 4 = [61, 60].sum := by decide
  refine ⟨checkFunction_blocks _ [61, 60] hb (by decide) ?_, ?_⟩
  · simp only [checkBlocks, Nat.reduceAdd, checked_value_level_0.1, checked_value_level_1.1, Bool.and_self]
  · rw [calleesOf_blocks _ [61, 60] hb]
    simp only [calleesBlocks, Nat.reduceAdd, checked_value_level_0.2, checked_value_level_1.2]
    <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_child_level` passes the layout check and calls exactly these functions, in order. -/
theorem checked_child_level : checkFunction ⟨"ssz_child_level", 624, 344, false⟩ = true ∧
    calleesOf ⟨"ssz_child_level", 624, 344, false⟩ = ["ssz_value_level"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_level_leaf` passes the layout check and calls exactly these functions, in order. -/
theorem checked_level_leaf : checkFunction ⟨"ssz_level_leaf", 976, 232, false⟩ = true ∧
    calleesOf ⟨"ssz_level_leaf", 976, 232, false⟩ = ["ssz_child_level", "ssz_level_root"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_level_root` passes the layout check and calls exactly these functions, in order. -/
theorem checked_level_root : checkFunction ⟨"ssz_level_root", 1216, 204, false⟩ = true ∧
    calleesOf ⟨"ssz_level_root", 1216, 204, false⟩ = ["ssz_subtree_root", "ssz_progressive_root", "ssz_active_fields_word", "ssz_hash_pair"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_subtree_root_0 : checkRange ⟨"ssz_subtree_root", 1424, 488, false⟩ 0 61 = true ∧
    calleesRange ⟨"ssz_subtree_root", 1424, 488, false⟩ 0 61 = ["ssz_level_leaf", "ssz_hash_pair"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_subtree_root_1 : checkRange ⟨"ssz_subtree_root", 1424, 488, false⟩ 61 61 = true ∧
    calleesRange ⟨"ssz_subtree_root", 1424, 488, false⟩ 61 61 = ["ssz_hash_pair", "ssz_hash_pair"] := by decide +kernel

/-- `ssz_subtree_root` passes the layout check and calls exactly these functions, in order.
The check runs in ranges of at most 61 instructions, one kernel check each. -/
theorem checked_subtree_root : checkFunction ⟨"ssz_subtree_root", 1424, 488, false⟩ = true ∧
    calleesOf ⟨"ssz_subtree_root", 1424, 488, false⟩ = ["ssz_level_leaf", "ssz_hash_pair", "ssz_hash_pair", "ssz_hash_pair"] := by
  have hb : (⟨"ssz_subtree_root", 1424, 488, false⟩ : FunctionEntry).bytes / 4 = [61, 61].sum := by decide
  refine ⟨checkFunction_blocks _ [61, 61] hb (by decide) ?_, ?_⟩
  · simp only [checkBlocks, Nat.reduceAdd, checked_subtree_root_0.1, checked_subtree_root_1.1, Bool.and_self]
  · rw [calleesOf_blocks _ [61, 61] hb]
    simp only [calleesBlocks, Nat.reduceAdd, checked_subtree_root_0.2, checked_subtree_root_1.2]
    <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_progressive_root` passes the layout check and calls exactly these functions, in order. -/
theorem checked_progressive_root : checkFunction ⟨"ssz_progressive_root", 1920, 236, false⟩ = true ∧
    calleesOf ⟨"ssz_progressive_root", 1920, 236, false⟩ = ["ssz_subtree_root", "ssz_hash_pair"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_active_fields_word` passes the layout check and calls exactly these functions, in order. -/
theorem checked_active_fields_word : checkFunction ⟨"ssz_active_fields_word", 2160, 84, false⟩ = true ∧
    calleesOf ⟨"ssz_active_fields_word", 2160, 84, false⟩ = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_hash_tree_root` passes the layout check and calls exactly these functions, in order. -/
theorem checked_hash_tree_root : checkFunction ⟨"ssz_hash_tree_root", 2256, 280, true⟩ = true ∧
    calleesOf ⟨"ssz_hash_tree_root", 2256, 280, true⟩ = ["ssz_value_level", "ssz_level_root"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_get_generalized_index_0 : checkRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 0 52 = true ∧
    calleesRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 0 52 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_get_generalized_index_1 : checkRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 52 52 = true ∧
    calleesRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 52 52 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_get_generalized_index_2 : checkRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 104 51 = true ∧
    calleesRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 104 51 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_get_generalized_index_3 : checkRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 155 51 = true ∧
    calleesRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 155 51 = [] := by decide +kernel

/-- `ssz_get_generalized_index` passes the layout check and calls exactly these functions, in order.
The check runs in ranges of at most 52 instructions, one kernel check each. -/
theorem checked_get_generalized_index : checkFunction ⟨"ssz_get_generalized_index", 2544, 824, true⟩ = true ∧
    calleesOf ⟨"ssz_get_generalized_index", 2544, 824, true⟩ = [] := by
  have hb : (⟨"ssz_get_generalized_index", 2544, 824, true⟩ : FunctionEntry).bytes / 4 = [52, 52, 51, 51].sum := by decide
  refine ⟨checkFunction_blocks _ [52, 52, 51, 51] hb (by decide) ?_, ?_⟩
  · simp only [checkBlocks, Nat.reduceAdd, checked_get_generalized_index_0.1, checked_get_generalized_index_1.1, checked_get_generalized_index_2.1, checked_get_generalized_index_3.1, Bool.and_self]
  · rw [calleesOf_blocks _ [52, 52, 51, 51] hb]
    simp only [calleesBlocks, Nat.reduceAdd, checked_get_generalized_index_0.2, checked_get_generalized_index_1.2, checked_get_generalized_index_2.2, checked_get_generalized_index_3.2]
    <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_build_proof_0 : checkRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 0 57 = true ∧
    calleesRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 0 57 = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_build_proof_1 : checkRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 57 57 = true ∧
    calleesRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 57 57 = ["ssz_value_level", "ssz_active_fields_word", "ssz_subtree_root", "ssz_progressive_root"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_build_proof_2 : checkRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 114 56 = true ∧
    calleesRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 114 56 = ["ssz_subtree_root"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_build_proof_3 : checkRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 170 56 = true ∧
    calleesRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 170 56 = ["ssz_child_level", "ssz_progressive_root"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_build_proof_4 : checkRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 226 56 = true ∧
    calleesRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 226 56 = ["ssz_subtree_root"] := by decide +kernel

/-- `ssz_build_proof` passes the layout check and calls exactly these functions, in order.
The check runs in ranges of at most 57 instructions, one kernel check each. -/
theorem checked_build_proof : checkFunction ⟨"ssz_build_proof", 3376, 1128, true⟩ = true ∧
    calleesOf ⟨"ssz_build_proof", 3376, 1128, true⟩ = ["ssz_value_level", "ssz_active_fields_word", "ssz_subtree_root", "ssz_progressive_root", "ssz_subtree_root", "ssz_child_level", "ssz_progressive_root", "ssz_subtree_root"] := by
  have hb : (⟨"ssz_build_proof", 3376, 1128, true⟩ : FunctionEntry).bytes / 4 = [57, 57, 56, 56, 56].sum := by decide
  refine ⟨checkFunction_blocks _ [57, 57, 56, 56, 56] hb (by decide) ?_, ?_⟩
  · simp only [checkBlocks, Nat.reduceAdd, checked_build_proof_0.1, checked_build_proof_1.1, checked_build_proof_2.1, checked_build_proof_3.1, checked_build_proof_4.1, Bool.and_self]
  · rw [calleesOf_blocks _ [57, 57, 56, 56, 56] hb]
    simp only [calleesBlocks, Nat.reduceAdd, checked_build_proof_0.2, checked_build_proof_1.2, checked_build_proof_2.2, checked_build_proof_3.2, checked_build_proof_4.2]
    <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_verify_merkle_proof` passes the layout check and calls exactly these functions, in order. -/
theorem checked_verify_merkle_proof : checkFunction ⟨"ssz_verify_merkle_proof", 4512, 364, true⟩ = true ∧
    calleesOf ⟨"ssz_verify_merkle_proof", 4512, 364, true⟩ = ["crypto_sha256"] := by decide +kernel

/-- Every instruction of every function decodes, is permitted, avoids X18 and
keeps control inside its function, or calls a function start or a relocated
`crypto_sha256`. -/
theorem all_functions_checked : functions.all checkFunction = true := by
  simp only [functions, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨checked_hash_pair.1, checked_value_level.1, checked_child_level.1, checked_level_leaf.1, checked_level_root.1, checked_subtree_root.1, checked_progressive_root.1, checked_active_fields_word.1, checked_hash_tree_root.1, checked_get_generalized_index.1, checked_build_proof.1, checked_verify_merkle_proof.1, checked_encode_value.1, checked_serialize_size.1, checked_serialize.1, checked_decode_value.1, checked_deserialize_size.1, checked_deserialize.1⟩

/-- Every call in the image is an allowed call of include/ssz.inc. -/
theorem calls_allowed : callsAllowed = true := by
  simp only [callsAllowed, functions, List.all_cons, List.all_nil, checked_hash_pair.2, checked_value_level.2, checked_child_level.2, checked_level_leaf.2, checked_level_root.2, checked_subtree_root.2, checked_progressive_root.2, checked_active_fields_word.2, checked_hash_tree_root.2, checked_get_generalized_index.2, checked_build_proof.2, checked_verify_merkle_proof.2, checked_encode_value.2, checked_serialize_size.2, checked_serialize.2, checked_decode_value.2, checked_deserialize_size.2, checked_deserialize.2]
  decide

/-- The image decodes fully: each instruction word of each function decodes. -/
theorem image_decodes (f : FunctionEntry) (member : f ∈ functions) (offset : Nat)
    (hit : offset ∈ offsetsOf f) : ∃ instr, instrAt offset = some instr := by
  have all := List.all_eq_true.mp all_functions_checked f member
  simp only [checkFunction, Bool.and_eq_true, List.all_eq_true] at all
  have h := all.2 offset hit
  cases hf : flowAt offset with
  | none =>
    have h' : checkOffset f offset = false := by unfold checkOffset; rw [hf]
    rw [h'] at h; exact absurd h Bool.false_ne_true
  | some flow =>
    simp only [flowAt, Option.bind_eq_bind] at hf
    cases hi : instrAt offset with
    | none => rw [hi] at hf; simp at hf
    | some instr => exact ⟨instr, rfl⟩

end Ssz.ARM64
