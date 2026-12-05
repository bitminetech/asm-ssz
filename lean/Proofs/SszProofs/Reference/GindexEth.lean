import SszProofs.Reference.GindexArith

/-!
EthLib's `Desc.resolveStep` on each shape a descriptor node describes.
-/
namespace Ssz.Proofs.Reference.GindexEth

open Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Reference.GindexArith

theorem basic_bool (st : PathStep) : Desc.resolveStep .bool st = .error .noParts := rfl
theorem basic_uint (w : Nat) (st : PathStep) : Desc.resolveStep (.uint w) st = .error .noParts := rfl

theorem container_len (names : List String) (ds : List Desc) :
    Desc.resolveStep (.container names ds) .length = .error .noMixin := rfl
theorem vector_len (e : Desc) (n : Nat) : Desc.resolveStep (.vector e n) .length = .error .noMixin := rfl
theorem byteVector_len (n : Nat) : Desc.resolveStep (.byteVector n) .length = .error .noMixin := rfl
theorem bitVector_len (n : Nat) : Desc.resolveStep (.bitVector n) .length = .error .noMixin := rfl
theorem list_len (e : Desc) (n : Nat) : Desc.resolveStep (.list e n) .length = .ok (3, none) := rfl
theorem byteList_len (n : Nat) : Desc.resolveStep (.byteList n) .length = .ok (3, none) := rfl
theorem bitList_len (n : Nat) : Desc.resolveStep (.bitList n) .length = .ok (3, none) := rfl

theorem container_pos (names : List String) (ds : List Desc) (s : Nat) :
    Desc.resolveStep (.container names ds) (.position s) =
      if h : s < ds.length then .ok (2 ^ depthFor ds.length + s, some ds[s]) else .error (.noSuchField s) := by
  by_cases h : s < ds.length
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.chunkCount, nextPow2, h, bind,
      Except.bind, pure, Except.pure]
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, h, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]

theorem byteVector_pos (n s : Nat) :
    Desc.resolveStep (.byteVector n) (.position s) =
      if n ≤ s then .error (.noSuchPosition s)
      else .ok (2 ^ depthFor ((n + 31) / 32) + s / 32, some (.uint 1)) := by
  by_cases h : n ≤ s
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, h, bind,
      Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, Desc.chunkCount,
      Desc.itemLength, nextPow2, bytesPerChunk, h, bind, Except.bind, pure, Except.pure]

theorem byteList_pos (n s : Nat) :
    Desc.resolveStep (.byteList n) (.position s) =
      if n ≤ s then .error (.noSuchPosition s)
      else .ok (2 ^ (depthFor ((n + 31) / 32) + 1) + s / 32, some (.uint 1)) := by
  by_cases h : n ≤ s
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, h, bind,
      Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · have hc : s / 32 < 2 ^ depthFor ((n + 31) / 32) := by
      have := le_pow_depth ((n + 31) / 32); omega
    have hcat := concat_eq 2 (2 ^ depthFor ((n + 31) / 32) + s / 32) (by decide) (by omega)
    rw [cat_pow 2 _ _ hc] at hcat
    simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, Desc.chunkCount,
      Desc.itemLength, nextPow2, bytesPerChunk, h, bind, Except.bind, pure, Except.pure, hcat]
    rw [Nat.pow_succ]; omega

theorem bitVector_pos (n s : Nat) :
    Desc.resolveStep (.bitVector n) (.position s) =
      if n ≤ s then .error (.noSuchPosition s)
      else .ok (2 ^ depthFor ((n + 255) / 256) + s / 256, some .bool) := by
  by_cases h : n ≤ s
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, h, bind,
      Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, Desc.chunkCount,
      Desc.itemLength, nextPow2, bytesPerChunk, h, bind, Except.bind, pure, Except.pure]

theorem bitList_pos (n s : Nat) :
    Desc.resolveStep (.bitList n) (.position s) =
      if n ≤ s then .error (.noSuchPosition s)
      else .ok (2 ^ (depthFor ((n + 255) / 256) + 1) + s / 256, some .bool) := by
  by_cases h : n ≤ s
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, h, bind,
      Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · have hc : s / 256 < 2 ^ depthFor ((n + 255) / 256) := by
      have := le_pow_depth ((n + 255) / 256); omega
    have hcat := concat_eq 2 (2 ^ depthFor ((n + 255) / 256) + s / 256) (by decide) (by omega)
    rw [cat_pow 2 _ _ hc] at hcat
    simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, Desc.chunkCount,
      Desc.itemLength, nextPow2, bytesPerChunk, h, bind, Except.bind, pure, Except.pure, hcat]
    rw [Nat.pow_succ]; omega

theorem chunk_lt (s n w : Nat) (hs : s < n) (hw : 1 ≤ w) : s * w / 32 < 2 ^ depthFor ((n * w + 31) / 32) := by
  have h1 := Nat.mul_le_mul_right w (show s + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have := le_pow_depth ((n * w + 31) / 32)
  omega

theorem vector_pos (e : Desc) (n s : Nat) :
    Desc.resolveStep (.vector e n) (.position s) =
      if n ≤ s then .error (.noSuchPosition s)
      else .ok (2 ^ depthFor ((n * e.itemLength + 31) / 32) + s * e.itemLength / 32, some e) := by
  by_cases h : n ≤ s
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, h, bind,
      Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, Desc.chunkCount,
      nextPow2, bytesPerChunk, h, bind, Except.bind, pure, Except.pure]

theorem list_pos (e : Desc) (n s : Nat) (hw : 1 ≤ e.itemLength) :
    Desc.resolveStep (.list e n) (.position s) =
      if n ≤ s then .error (.noSuchPosition s)
      else .ok (2 ^ (depthFor ((n * e.itemLength + 31) / 32) + 1) + s * e.itemLength / 32, some e) := by
  by_cases h : n ≤ s
  · simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, h, bind,
      Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · have hc := chunk_lt s n e.itemLength (by omega) hw
    have hcat := concat_eq 2 (2 ^ depthFor ((n * e.itemLength + 31) / 32) + s * e.itemLength / 32)
      (by decide) (by omega)
    rw [cat_pow 2 _ _ hc] at hcat
    simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, Desc.chunkCount,
      nextPow2, bytesPerChunk, h, bind, Except.bind, pure, Except.pure, hcat]
    rw [Nat.pow_succ]; omega

end Ssz.Proofs.Reference.GindexEth
