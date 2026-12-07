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

/-! ## The steps `.activeFields` and the progressive shapes -/

theorem active_noMixin_bool (st : PathStep) : Desc.resolveStep .bool st = .error .noParts := rfl

theorem container_active (names : List String) (ds : List Desc) :
    Desc.resolveStep (.container names ds) .activeFields = .error .noMixin := rfl
theorem vector_active (e : Desc) (n : Nat) : Desc.resolveStep (.vector e n) .activeFields = .error .noMixin := rfl
theorem byteVector_active (n : Nat) : Desc.resolveStep (.byteVector n) .activeFields = .error .noMixin := rfl
theorem bitVector_active (n : Nat) : Desc.resolveStep (.bitVector n) .activeFields = .error .noMixin := rfl
theorem list_active (e : Desc) (n : Nat) : Desc.resolveStep (.list e n) .activeFields = .error .noMixin := rfl
theorem byteList_active (n : Nat) : Desc.resolveStep (.byteList n) .activeFields = .error .noMixin := rfl
theorem bitList_active (n : Nat) : Desc.resolveStep (.bitList n) .activeFields = .error .noMixin := rfl
theorem progressiveList_active (e : Desc) (l : Option Nat) :
    Desc.resolveStep (.progressiveList e l) .activeFields = .error .noMixin := rfl
theorem progressiveBitList_active (l : Option Nat) :
    Desc.resolveStep (.progressiveBitList l) .activeFields = .error .noMixin := rfl

theorem progressiveList_len (e : Desc) (l : Option Nat) :
    Desc.resolveStep (.progressiveList e l) .length = .ok (3, none) := rfl
theorem progressiveBitList_len (l : Option Nat) :
    Desc.resolveStep (.progressiveBitList l) .length = .ok (3, none) := rfl
theorem progressiveContainer_len (a : List Bool) (names : List String) (ds : List Desc) :
    Desc.resolveStep (.progressiveContainer a names ds) .length = .error .noMixin := rfl
theorem progressiveContainer_active (a : List Bool) (names : List String) (ds : List Desc) :
    Desc.resolveStep (.progressiveContainer a names ds) .activeFields = .ok (3, none) := rfl

theorem progressiveList_pos (e : Desc) (s : Nat) :
    Desc.resolveStep (.progressiveList e none) (.position s) =
      .ok (progressiveChunkGindex (s * e.itemLength / 32), some e) := by
  simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, bytesPerChunk, bind,
    Except.bind, pure, Except.pure]

theorem progressiveBitList_pos (s : Nat) :
    Desc.resolveStep (.progressiveBitList none) (.position s) =
      .ok (progressiveChunkGindex (s / 256), some .bool) := by
  simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, Desc.positionCount, bytesPerChunk, bind,
    Except.bind, pure, Except.pure]

theorem progressiveContainer_pos (a : List Bool) (names : List String) (ds : List Desc) (s : Nat) :
    Desc.resolveStep (.progressiveContainer a names ds) (.position s) =
      if h : s < ds.length then
        (match layoutPosition a s with
          | .ok p => .ok (progressiveChunkGindex p, some ds[s])
          | .error e => .error e)
      else .error (.noSuchField s) := by
  by_cases h : s < ds.length
  · rw [dif_pos h]
    simp only [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, h, List.getElem?_eq_getElem, bind,
      Except.bind, pure, Except.pure]
    cases layoutPosition a s <;> rfl
  · rw [dif_neg h]
    simp [Desc.resolveStep, Desc.chunkPosition, Desc.elementType, h, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]

end Ssz.Proofs.Reference.GindexEth
