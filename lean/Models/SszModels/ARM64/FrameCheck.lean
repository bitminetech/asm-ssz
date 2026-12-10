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
theorem frame_encode_value_0 : retRange ⟨"ssz_encode_value", 4880, 976, false⟩ 0 61 = [] ∧
    frameRange ⟨"ssz_encode_value", 4880, 976, false⟩ 144 (frameOffsetsOf ⟨"ssz_encode_value", 4880, 976, false⟩ [5852]) 0 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_encode_value_1 : retRange ⟨"ssz_encode_value", 4880, 976, false⟩ 61 61 = [] ∧
    frameRange ⟨"ssz_encode_value", 4880, 976, false⟩ 144 (frameOffsetsOf ⟨"ssz_encode_value", 4880, 976, false⟩ [5852]) 61 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_encode_value_2 : retRange ⟨"ssz_encode_value", 4880, 976, false⟩ 122 61 = [] ∧
    frameRange ⟨"ssz_encode_value", 4880, 976, false⟩ 144 (frameOffsetsOf ⟨"ssz_encode_value", 4880, 976, false⟩ [5852]) 122 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_encode_value_3 : retRange ⟨"ssz_encode_value", 4880, 976, false⟩ 183 61 = [5852] ∧
    frameRange ⟨"ssz_encode_value", 4880, 976, false⟩ 144 (frameOffsetsOf ⟨"ssz_encode_value", 4880, 976, false⟩ [5852]) 183 61 = true := by decide +kernel

theorem disciplined_encode_value : disciplineChecked ⟨"ssz_encode_value", 4880, 976, false⟩ = true ∧
    ownStack ⟨"ssz_encode_value", 4880, 976, false⟩ = 144 := by
  have hc : (calleesOf ⟨"ssz_encode_value", 4880, 976, false⟩).isEmpty = false := by rw [checked_encode_value.2]; rfl
  have hb : (⟨"ssz_encode_value", 4880, 976, false⟩ : FunctionEntry).bytes / 4 = [61, 61, 61, 61].sum := by decide
  have hs : frameSizeOf ⟨"ssz_encode_value", 4880, 976, false⟩ = 144 := by decide +kernel
  have hr : retOffsets ⟨"ssz_encode_value", 4880, 976, false⟩ = [5852] := by
    rw [retOffsets_blocks _ [61, 61, 61, 61] hb]
    simp only [retBlocks, Nat.reduceAdd, frame_encode_value_0.1, frame_encode_value_1.1, frame_encode_value_2.1, frame_encode_value_3.1]
    <;> rfl
  have hh : frameHead ⟨"ssz_encode_value", 4880, 976, false⟩ 144 [5852] = true := by decide +kernel
  have hf : frameChecked ⟨"ssz_encode_value", 4880, 976, false⟩ = true := frameChecked_blocks _ 144 [5852] [61, 61, 61, 61] hs hr hb hh
    (by simp only [frameBlocks, Nat.reduceAdd, frame_encode_value_0.2, frame_encode_value_1.2, frame_encode_value_2.2, frame_encode_value_3.2, Bool.and_self])
  exact ⟨by simp only [disciplineChecked, hc, Bool.false_eq_true, ↓reduceIte, hf],
    by simp only [ownStack, hc, Bool.false_eq_true, ↓reduceIte, hs]⟩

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
theorem frame_decode_value_0 : retRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 0 64 = [] ∧
    frameRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 (frameOffsetsOf ⟨"ssz_decode_value", 6448, 2048, false⟩ [8492]) 0 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_decode_value_1 : retRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 64 64 = [] ∧
    frameRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 (frameOffsetsOf ⟨"ssz_decode_value", 6448, 2048, false⟩ [8492]) 64 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_decode_value_2 : retRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 128 64 = [] ∧
    frameRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 (frameOffsetsOf ⟨"ssz_decode_value", 6448, 2048, false⟩ [8492]) 128 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_decode_value_3 : retRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 64 = [] ∧
    frameRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 (frameOffsetsOf ⟨"ssz_decode_value", 6448, 2048, false⟩ [8492]) 192 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_decode_value_4 : retRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 256 64 = [] ∧
    frameRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 (frameOffsetsOf ⟨"ssz_decode_value", 6448, 2048, false⟩ [8492]) 256 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_decode_value_5 : retRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 320 64 = [] ∧
    frameRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 (frameOffsetsOf ⟨"ssz_decode_value", 6448, 2048, false⟩ [8492]) 320 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_decode_value_6 : retRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 384 64 = [] ∧
    frameRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 (frameOffsetsOf ⟨"ssz_decode_value", 6448, 2048, false⟩ [8492]) 384 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_decode_value_7 : retRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 448 64 = [8492] ∧
    frameRange ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 (frameOffsetsOf ⟨"ssz_decode_value", 6448, 2048, false⟩ [8492]) 448 64 = true := by decide +kernel

theorem disciplined_decode_value : disciplineChecked ⟨"ssz_decode_value", 6448, 2048, false⟩ = true ∧
    ownStack ⟨"ssz_decode_value", 6448, 2048, false⟩ = 192 := by
  have hc : (calleesOf ⟨"ssz_decode_value", 6448, 2048, false⟩).isEmpty = false := by rw [checked_decode_value.2]; rfl
  have hb : (⟨"ssz_decode_value", 6448, 2048, false⟩ : FunctionEntry).bytes / 4 = [64, 64, 64, 64, 64, 64, 64, 64].sum := by decide
  have hs : frameSizeOf ⟨"ssz_decode_value", 6448, 2048, false⟩ = 192 := by decide +kernel
  have hr : retOffsets ⟨"ssz_decode_value", 6448, 2048, false⟩ = [8492] := by
    rw [retOffsets_blocks _ [64, 64, 64, 64, 64, 64, 64, 64] hb]
    simp only [retBlocks, Nat.reduceAdd, frame_decode_value_0.1, frame_decode_value_1.1, frame_decode_value_2.1, frame_decode_value_3.1, frame_decode_value_4.1, frame_decode_value_5.1, frame_decode_value_6.1, frame_decode_value_7.1]
    <;> rfl
  have hh : frameHead ⟨"ssz_decode_value", 6448, 2048, false⟩ 192 [8492] = true := by decide +kernel
  have hf : frameChecked ⟨"ssz_decode_value", 6448, 2048, false⟩ = true := frameChecked_blocks _ 192 [8492] [64, 64, 64, 64, 64, 64, 64, 64] hs hr hb hh
    (by simp only [frameBlocks, Nat.reduceAdd, frame_decode_value_0.2, frame_decode_value_1.2, frame_decode_value_2.2, frame_decode_value_3.2, frame_decode_value_4.2, frame_decode_value_5.2, frame_decode_value_6.2, frame_decode_value_7.2, Bool.and_self])
  exact ⟨by simp only [disciplineChecked, hc, Bool.false_eq_true, ↓reduceIte, hf],
    by simp only [ownStack, hc, Bool.false_eq_true, ↓reduceIte, hs]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_deserialize_size_0 : retRange ⟨"ssz_deserialize_size", 8496, 424, true⟩ 0 53 = [] ∧
    frameRange ⟨"ssz_deserialize_size", 8496, 424, true⟩ 160 (frameOffsetsOf ⟨"ssz_deserialize_size", 8496, 424, true⟩ [8916]) 0 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_deserialize_size_1 : retRange ⟨"ssz_deserialize_size", 8496, 424, true⟩ 53 53 = [8916] ∧
    frameRange ⟨"ssz_deserialize_size", 8496, 424, true⟩ 160 (frameOffsetsOf ⟨"ssz_deserialize_size", 8496, 424, true⟩ [8916]) 53 53 = true := by decide +kernel

theorem disciplined_deserialize_size : disciplineChecked ⟨"ssz_deserialize_size", 8496, 424, true⟩ = true ∧
    ownStack ⟨"ssz_deserialize_size", 8496, 424, true⟩ = 160 := by
  have hc : (calleesOf ⟨"ssz_deserialize_size", 8496, 424, true⟩).isEmpty = false := by rw [checked_deserialize_size.2]; rfl
  have hb : (⟨"ssz_deserialize_size", 8496, 424, true⟩ : FunctionEntry).bytes / 4 = [53, 53].sum := by decide
  have hs : frameSizeOf ⟨"ssz_deserialize_size", 8496, 424, true⟩ = 160 := by decide +kernel
  have hr : retOffsets ⟨"ssz_deserialize_size", 8496, 424, true⟩ = [8916] := by
    rw [retOffsets_blocks _ [53, 53] hb]
    simp only [retBlocks, Nat.reduceAdd, frame_deserialize_size_0.1, frame_deserialize_size_1.1]
    <;> rfl
  have hh : frameHead ⟨"ssz_deserialize_size", 8496, 424, true⟩ 160 [8916] = true := by decide +kernel
  have hf : frameChecked ⟨"ssz_deserialize_size", 8496, 424, true⟩ = true := frameChecked_blocks _ 160 [8916] [53, 53] hs hr hb hh
    (by simp only [frameBlocks, Nat.reduceAdd, frame_deserialize_size_0.2, frame_deserialize_size_1.2, Bool.and_self])
  exact ⟨by simp only [disciplineChecked, hc, Bool.false_eq_true, ↓reduceIte, hf],
    by simp only [ownStack, hc, Bool.false_eq_true, ↓reduceIte, hs]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_deserialize_0 : retRange ⟨"ssz_deserialize", 8928, 716, true⟩ 0 60 = [] ∧
    frameRange ⟨"ssz_deserialize", 8928, 716, true⟩ 160 (frameOffsetsOf ⟨"ssz_deserialize", 8928, 716, true⟩ [9640]) 0 60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_deserialize_1 : retRange ⟨"ssz_deserialize", 8928, 716, true⟩ 60 60 = [] ∧
    frameRange ⟨"ssz_deserialize", 8928, 716, true⟩ 160 (frameOffsetsOf ⟨"ssz_deserialize", 8928, 716, true⟩ [9640]) 60 60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_deserialize_2 : retRange ⟨"ssz_deserialize", 8928, 716, true⟩ 120 59 = [9640] ∧
    frameRange ⟨"ssz_deserialize", 8928, 716, true⟩ 160 (frameOffsetsOf ⟨"ssz_deserialize", 8928, 716, true⟩ [9640]) 120 59 = true := by decide +kernel

theorem disciplined_deserialize : disciplineChecked ⟨"ssz_deserialize", 8928, 716, true⟩ = true ∧
    ownStack ⟨"ssz_deserialize", 8928, 716, true⟩ = 160 := by
  have hc : (calleesOf ⟨"ssz_deserialize", 8928, 716, true⟩).isEmpty = false := by rw [checked_deserialize.2]; rfl
  have hb : (⟨"ssz_deserialize", 8928, 716, true⟩ : FunctionEntry).bytes / 4 = [60, 60, 59].sum := by decide
  have hs : frameSizeOf ⟨"ssz_deserialize", 8928, 716, true⟩ = 160 := by decide +kernel
  have hr : retOffsets ⟨"ssz_deserialize", 8928, 716, true⟩ = [9640] := by
    rw [retOffsets_blocks _ [60, 60, 59] hb]
    simp only [retBlocks, Nat.reduceAdd, frame_deserialize_0.1, frame_deserialize_1.1, frame_deserialize_2.1]
    <;> rfl
  have hh : frameHead ⟨"ssz_deserialize", 8928, 716, true⟩ 160 [9640] = true := by decide +kernel
  have hf : frameChecked ⟨"ssz_deserialize", 8928, 716, true⟩ = true := frameChecked_blocks _ 160 [9640] [60, 60, 59] hs hr hb hh
    (by simp only [frameBlocks, Nat.reduceAdd, frame_deserialize_0.2, frame_deserialize_1.2, frame_deserialize_2.2, Bool.and_self])
  exact ⟨by simp only [disciplineChecked, hc, Bool.false_eq_true, ↓reduceIte, hf],
    by simp only [ownStack, hc, Bool.false_eq_true, ↓reduceIte, hs]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disciplined_hash_pair : disciplineChecked ⟨"ssz_hash_pair", 0, 116, false⟩ = true ∧
    ownStack ⟨"ssz_hash_pair", 0, 116, false⟩ = 96 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf_value_level_0 : leafRange ⟨"ssz_value_level", 128, 484, false⟩ 0 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf_value_level_1 : leafRange ⟨"ssz_value_level", 128, 484, false⟩ 61 60 = true := by decide +kernel

theorem disciplined_value_level : disciplineChecked ⟨"ssz_value_level", 128, 484, false⟩ = true ∧
    ownStack ⟨"ssz_value_level", 128, 484, false⟩ = 0 := by
  have hc : (calleesOf ⟨"ssz_value_level", 128, 484, false⟩).isEmpty = true := by rw [checked_value_level.2]; rfl
  have hb : (⟨"ssz_value_level", 128, 484, false⟩ : FunctionEntry).bytes / 4 = [61, 60].sum := by decide
  have hl : leafChecked ⟨"ssz_value_level", 128, 484, false⟩ = true := leafChecked_blocks _ [61, 60] hb
    (by simp only [leafBlocks, Nat.reduceAdd, leaf_value_level_0, leaf_value_level_1, Bool.and_self])
  exact ⟨by simp only [disciplineChecked, hc, ↓reduceIte, hl], by simp only [ownStack, hc, ↓reduceIte]⟩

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
theorem frame_subtree_root_0 : retRange ⟨"ssz_subtree_root", 1424, 488, false⟩ 0 61 = [] ∧
    frameRange ⟨"ssz_subtree_root", 1424, 488, false⟩ 128 (frameOffsetsOf ⟨"ssz_subtree_root", 1424, 488, false⟩ [1908]) 0 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_subtree_root_1 : retRange ⟨"ssz_subtree_root", 1424, 488, false⟩ 61 61 = [1908] ∧
    frameRange ⟨"ssz_subtree_root", 1424, 488, false⟩ 128 (frameOffsetsOf ⟨"ssz_subtree_root", 1424, 488, false⟩ [1908]) 61 61 = true := by decide +kernel

theorem disciplined_subtree_root : disciplineChecked ⟨"ssz_subtree_root", 1424, 488, false⟩ = true ∧
    ownStack ⟨"ssz_subtree_root", 1424, 488, false⟩ = 128 := by
  have hc : (calleesOf ⟨"ssz_subtree_root", 1424, 488, false⟩).isEmpty = false := by rw [checked_subtree_root.2]; rfl
  have hb : (⟨"ssz_subtree_root", 1424, 488, false⟩ : FunctionEntry).bytes / 4 = [61, 61].sum := by decide
  have hs : frameSizeOf ⟨"ssz_subtree_root", 1424, 488, false⟩ = 128 := by decide +kernel
  have hr : retOffsets ⟨"ssz_subtree_root", 1424, 488, false⟩ = [1908] := by
    rw [retOffsets_blocks _ [61, 61] hb]
    simp only [retBlocks, Nat.reduceAdd, frame_subtree_root_0.1, frame_subtree_root_1.1]
    <;> rfl
  have hh : frameHead ⟨"ssz_subtree_root", 1424, 488, false⟩ 128 [1908] = true := by decide +kernel
  have hf : frameChecked ⟨"ssz_subtree_root", 1424, 488, false⟩ = true := frameChecked_blocks _ 128 [1908] [61, 61] hs hr hb hh
    (by simp only [frameBlocks, Nat.reduceAdd, frame_subtree_root_0.2, frame_subtree_root_1.2, Bool.and_self])
  exact ⟨by simp only [disciplineChecked, hc, Bool.false_eq_true, ↓reduceIte, hf],
    by simp only [ownStack, hc, Bool.false_eq_true, ↓reduceIte, hs]⟩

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
theorem leaf_get_generalized_index_0 : leafRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 0 52 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf_get_generalized_index_1 : leafRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 52 52 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf_get_generalized_index_2 : leafRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 104 51 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf_get_generalized_index_3 : leafRange ⟨"ssz_get_generalized_index", 2544, 824, true⟩ 155 51 = true := by decide +kernel

theorem disciplined_get_generalized_index : disciplineChecked ⟨"ssz_get_generalized_index", 2544, 824, true⟩ = true ∧
    ownStack ⟨"ssz_get_generalized_index", 2544, 824, true⟩ = 0 := by
  have hc : (calleesOf ⟨"ssz_get_generalized_index", 2544, 824, true⟩).isEmpty = true := by rw [checked_get_generalized_index.2]; rfl
  have hb : (⟨"ssz_get_generalized_index", 2544, 824, true⟩ : FunctionEntry).bytes / 4 = [52, 52, 51, 51].sum := by decide
  have hl : leafChecked ⟨"ssz_get_generalized_index", 2544, 824, true⟩ = true := leafChecked_blocks _ [52, 52, 51, 51] hb
    (by simp only [leafBlocks, Nat.reduceAdd, leaf_get_generalized_index_0, leaf_get_generalized_index_1, leaf_get_generalized_index_2, leaf_get_generalized_index_3, Bool.and_self])
  exact ⟨by simp only [disciplineChecked, hc, ↓reduceIte, hl], by simp only [ownStack, hc, ↓reduceIte]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_build_proof_0 : retRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 0 57 = [] ∧
    frameRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 208 (frameOffsetsOf ⟨"ssz_build_proof", 3376, 1128, true⟩ [4500]) 0 57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_build_proof_1 : retRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 57 57 = [] ∧
    frameRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 208 (frameOffsetsOf ⟨"ssz_build_proof", 3376, 1128, true⟩ [4500]) 57 57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_build_proof_2 : retRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 114 56 = [] ∧
    frameRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 208 (frameOffsetsOf ⟨"ssz_build_proof", 3376, 1128, true⟩ [4500]) 114 56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_build_proof_3 : retRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 170 56 = [] ∧
    frameRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 208 (frameOffsetsOf ⟨"ssz_build_proof", 3376, 1128, true⟩ [4500]) 170 56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_build_proof_4 : retRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 226 56 = [4500] ∧
    frameRange ⟨"ssz_build_proof", 3376, 1128, true⟩ 208 (frameOffsetsOf ⟨"ssz_build_proof", 3376, 1128, true⟩ [4500]) 226 56 = true := by decide +kernel

theorem disciplined_build_proof : disciplineChecked ⟨"ssz_build_proof", 3376, 1128, true⟩ = true ∧
    ownStack ⟨"ssz_build_proof", 3376, 1128, true⟩ = 208 := by
  have hc : (calleesOf ⟨"ssz_build_proof", 3376, 1128, true⟩).isEmpty = false := by rw [checked_build_proof.2]; rfl
  have hb : (⟨"ssz_build_proof", 3376, 1128, true⟩ : FunctionEntry).bytes / 4 = [57, 57, 56, 56, 56].sum := by decide
  have hs : frameSizeOf ⟨"ssz_build_proof", 3376, 1128, true⟩ = 208 := by decide +kernel
  have hr : retOffsets ⟨"ssz_build_proof", 3376, 1128, true⟩ = [4500] := by
    rw [retOffsets_blocks _ [57, 57, 56, 56, 56] hb]
    simp only [retBlocks, Nat.reduceAdd, frame_build_proof_0.1, frame_build_proof_1.1, frame_build_proof_2.1, frame_build_proof_3.1, frame_build_proof_4.1]
    <;> rfl
  have hh : frameHead ⟨"ssz_build_proof", 3376, 1128, true⟩ 208 [4500] = true := by decide +kernel
  have hf : frameChecked ⟨"ssz_build_proof", 3376, 1128, true⟩ = true := frameChecked_blocks _ 208 [4500] [57, 57, 56, 56, 56] hs hr hb hh
    (by simp only [frameBlocks, Nat.reduceAdd, frame_build_proof_0.2, frame_build_proof_1.2, frame_build_proof_2.2, frame_build_proof_3.2, frame_build_proof_4.2, Bool.and_self])
  exact ⟨by simp only [disciplineChecked, hc, Bool.false_eq_true, ↓reduceIte, hf],
    by simp only [ownStack, hc, Bool.false_eq_true, ↓reduceIte, hs]⟩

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
