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
/-- `ssz_encode_value` passes the layout check and calls exactly these functions, in order. -/
theorem checked_encode_value : checkFunction ⟨"ssz_encode_value", 0, 920, false⟩ = true ∧
    calleesOf ⟨"ssz_encode_value", 0, 920, false⟩ = ["ssz_encode_value", "ssz_encode_value", "ssz_encode_value", "ssz_encode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_serialize_size` passes the layout check and calls exactly these functions, in order. -/
theorem checked_serialize_size : checkFunction ⟨"ssz_serialize_size", 928, 256, true⟩ = true ∧
    calleesOf ⟨"ssz_serialize_size", 928, 256, true⟩ = ["ssz_encode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_serialize` passes the layout check and calls exactly these functions, in order. -/
theorem checked_serialize : checkFunction ⟨"ssz_serialize", 1184, 312, true⟩ = true ∧
    calleesOf ⟨"ssz_serialize", 1184, 312, true⟩ = ["ssz_encode_value", "ssz_encode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_decode_value` passes the layout check and calls exactly these functions, in order. -/
theorem checked_decode_value : checkFunction ⟨"ssz_decode_value", 1504, 2036, false⟩ = true ∧
    calleesOf ⟨"ssz_decode_value", 1504, 2036, false⟩ = ["ssz_decode_value", "ssz_decode_value", "ssz_decode_value", "ssz_decode_value", "ssz_decode_value", "ssz_decode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_deserialize_size` passes the layout check and calls exactly these functions, in order. -/
theorem checked_deserialize_size : checkFunction ⟨"ssz_deserialize_size", 3552, 424, true⟩ = true ∧
    calleesOf ⟨"ssz_deserialize_size", 3552, 424, true⟩ = ["ssz_decode_value", "ssz_decode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_deserialize` passes the layout check and calls exactly these functions, in order. -/
theorem checked_deserialize : checkFunction ⟨"ssz_deserialize", 3984, 716, true⟩ = true ∧
    calleesOf ⟨"ssz_deserialize", 3984, 716, true⟩ = ["ssz_decode_value", "ssz_decode_value", "ssz_decode_value", "ssz_decode_value"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_hash_pair` passes the layout check and calls exactly these functions, in order. -/
theorem checked_hash_pair : checkFunction ⟨"ssz_hash_pair", 4704, 116, false⟩ = true ∧
    calleesOf ⟨"ssz_hash_pair", 4704, 116, false⟩ = ["crypto_sha256"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_value_level` passes the layout check and calls exactly these functions, in order. -/
theorem checked_value_level : checkFunction ⟨"ssz_value_level", 4832, 404, false⟩ = true ∧
    calleesOf ⟨"ssz_value_level", 4832, 404, false⟩ = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_child_level` passes the layout check and calls exactly these functions, in order. -/
theorem checked_child_level : checkFunction ⟨"ssz_child_level", 5248, 284, false⟩ = true ∧
    calleesOf ⟨"ssz_child_level", 5248, 284, false⟩ = ["ssz_value_level"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_level_leaf` passes the layout check and calls exactly these functions, in order. -/
theorem checked_level_leaf : checkFunction ⟨"ssz_level_leaf", 5536, 216, false⟩ = true ∧
    calleesOf ⟨"ssz_level_leaf", 5536, 216, false⟩ = ["ssz_child_level", "ssz_level_root"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_level_root` passes the layout check and calls exactly these functions, in order. -/
theorem checked_level_root : checkFunction ⟨"ssz_level_root", 5760, 156, false⟩ = true ∧
    calleesOf ⟨"ssz_level_root", 5760, 156, false⟩ = ["ssz_subtree_root", "ssz_hash_pair"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_subtree_root` passes the layout check and calls exactly these functions, in order. -/
theorem checked_subtree_root : checkFunction ⟨"ssz_subtree_root", 5920, 488, false⟩ = true ∧
    calleesOf ⟨"ssz_subtree_root", 5920, 488, false⟩ = ["ssz_level_leaf", "ssz_hash_pair", "ssz_hash_pair", "ssz_hash_pair"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_hash_tree_root` passes the layout check and calls exactly these functions, in order. -/
theorem checked_hash_tree_root : checkFunction ⟨"ssz_hash_tree_root", 6416, 280, true⟩ = true ∧
    calleesOf ⟨"ssz_hash_tree_root", 6416, 280, true⟩ = ["ssz_value_level", "ssz_level_root"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_get_generalized_index` passes the layout check and calls exactly these functions, in order. -/
theorem checked_get_generalized_index : checkFunction ⟨"ssz_get_generalized_index", 6704, 484, true⟩ = true ∧
    calleesOf ⟨"ssz_get_generalized_index", 6704, 484, true⟩ = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_build_proof` passes the layout check and calls exactly these functions, in order. -/
theorem checked_build_proof : checkFunction ⟨"ssz_build_proof", 7200, 764, true⟩ = true ∧
    calleesOf ⟨"ssz_build_proof", 7200, 764, true⟩ = ["ssz_value_level", "ssz_subtree_root", "ssz_subtree_root", "ssz_child_level"] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ssz_verify_merkle_proof` passes the layout check and calls exactly these functions, in order. -/
theorem checked_verify_merkle_proof : checkFunction ⟨"ssz_verify_merkle_proof", 7968, 364, true⟩ = true ∧
    calleesOf ⟨"ssz_verify_merkle_proof", 7968, 364, true⟩ = ["crypto_sha256"] := by decide +kernel

/-- Every instruction of every function decodes, is permitted, avoids X18 and
keeps control inside its function, or calls a function start or a relocated
`crypto_sha256`. -/
theorem all_functions_checked : functions.all checkFunction = true := by
  simp only [functions, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨checked_encode_value.1, checked_serialize_size.1, checked_serialize.1, checked_decode_value.1, checked_deserialize_size.1, checked_deserialize.1, checked_hash_pair.1, checked_value_level.1, checked_child_level.1, checked_level_leaf.1, checked_level_root.1, checked_subtree_root.1, checked_hash_tree_root.1, checked_get_generalized_index.1, checked_build_proof.1, checked_verify_merkle_proof.1⟩

/-- Every call in the image is an allowed call of include/ssz.inc. -/
theorem calls_allowed : callsAllowed = true := by
  simp only [callsAllowed, functions, List.all_cons, List.all_nil, checked_encode_value.2, checked_serialize_size.2, checked_serialize.2, checked_decode_value.2, checked_deserialize_size.2, checked_deserialize.2, checked_hash_pair.2, checked_value_level.2, checked_child_level.2, checked_level_leaf.2, checked_level_root.2, checked_subtree_root.2, checked_hash_tree_root.2, checked_get_generalized_index.2, checked_build_proof.2, checked_verify_merkle_proof.2]
  decide

/-- The image decodes fully: each instruction word of each function decodes. -/
theorem image_decodes (f : FunctionEntry) (member : f ∈ functions) (offset : Nat)
    (hit : offset ∈ offsetsOf f) : ∃ instr, instrAt offset = some instr := by
  have all := List.all_eq_true.mp all_functions_checked f member
  simp only [checkFunction, Bool.and_eq_true, List.all_eq_true] at all
  have h := all.2 offset hit
  cases hf : flowAt offset with
  | none => rw [hf] at h; simp at h
  | some flow =>
    simp only [flowAt, Option.bind_eq_bind] at hf
    cases hi : instrAt offset with
    | none => rw [hi] at hf; simp at hf
    | some instr => exact ⟨instr, rfl⟩

end Ssz.ARM64
