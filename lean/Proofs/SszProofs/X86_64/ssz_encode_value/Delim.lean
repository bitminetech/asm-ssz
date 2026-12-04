import SszProofs.X86_64.ssz_encode_value.Bits2

/-! The `BitList` delimiter (offsets 0x11f to 0x151): helpers for one byte stored in the
output, and the case `count mod 8 = 0` (a new byte 1). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem ba_push_size (o : ByteArray) (b : UInt8) : (o.push b).size = o.size + 1 := by
  show (o.data.push b).size = o.data.size + 1; simp

theorem ba_push_lt (o : ByteArray) (b : UInt8) (i : Nat) (hi : i < o.size) (h2 : i < (o.push b).size) :
    (o.push b)[i] = o[i] := by
  have hi' : i < o.data.size := hi
  show (o.data.push b)[i]'h2 = o.data[i]'hi; simp [Array.getElem_push, hi]; rfl

theorem ba_push_eq (o : ByteArray) (b : UInt8) (h2 : o.size < (o.push b).size) : (o.push b)[o.size] = b := by
  show (o.data.push b)[o.data.size]'h2 = b; simp [Array.getElem_push]

theorem ba_set_size (o : ByteArray) (v : UInt8) (j : Nat) : (o.set! j v).size = o.size := by
  show (o.data.setIfInBounds j v).size = o.data.size; simp

theorem ba_set_get (o : ByteArray) (v : UInt8) (i j : Nat) (hj : j < o.size) (hi : i < o.size)
    (h2 : i < (o.set! j v).size) : (o.set! j v)[i] = if j = i then v else o[i] := by
  have hj' : j < o.data.size := hj
  show (o.data.setIfInBounds j v)[i]'h2 = if j = i then v else o.data[i]'hi
  simp only [Array.setIfInBounds, dif_pos hj', Array.getElem_set]
  split <;> rfl

theorem byte_back (M : Mem) (P : Val) (v : Val) : (M.writeSize .b P v).read P = BitVec.setWidth 8 (v >>> (8 * 0)) := by
  simp only [Mem.writeSize, Size.bytes]
  have h1 := writeN_read_inside M P v 1 0 (by omega) (by omega)
  simp only [BitVec.add_zero] at h1
  exact h1

theorem u64_byte (M : Mem) (P B : Nat) (hP : P < 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64) (ap : P < B ∨ B + 8 ≤ P) (v : Val) :
    u64At (M.writeSize .b (nv P) v).read B = u64At M.read B := by
  apply ssz_child_level.u64_congr
  intro i hi
  apply byte_other
  intro c
  have := congrArg BitVec.toNat c
  rw [nv_toNat (by omega), nv_toNat hP] at this
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A byte stored at `out + k` keeps the bytes so far other than `k`, `cursor.out` and the frame. -/
theorem out_byte {M : Mem} {o o' : ByteArray} (hw : writes m a = true) (hob : HoldsBytes M.read (out m a) o)
    (hlen : o'.size ≤ encodedLength m a) (k : Nat) (hk : k < o'.size) (v : Val)
    (hs : o.size = o'.size ∨ (o.size + 1 = o'.size ∧ k = o.size))
    (same : ∀ i (hi : i < o'.size) (hi' : i < o.size), i ≠ k → o'[i] = o[i])
    (new : BitVec.setWidth 8 (v >>> (8 * 0)) = (o'[k]'hk).toBitVec) (cur : u64At M.read a.cursor = out m a + o'.size) :
    Out m a (M.writeSize .b (nv (out m a + k)) v) o' := by
  have room := h.outRoom
  have oc := h.out_cursor hw
  have cf := h.cursorFits
  unfold Apart at oc
  refine ⟨?_, fun _ i => ?_⟩
  · rw [u64_byte _ _ _ (by omega) (by omega) (by omega), cur]
  · show byteAt _ _ = _
    unfold byteAt
    by_cases ik : i.val = k
    · obtain ⟨iv, hiv⟩ := i
      simp only at ik
      subst ik
      rw [show addr (out m a + iv) = nv (out m a + iv) from rfl, byte_back, new]
      rfl
    · rw [byte_other _ _ _ _ (by
        intro c; have := congrArg BitVec.toNat c
        rw [nv_toNat (by have := i.isLt; omega), nv_toNat (by omega)] at this; omega)]
      have hi' : i.val < o.size := by
        rcases hs with hs | hs
        · have := i.isLt; omega
        · by_contra c0
          have : i.val = o.size := by have := i.isLt; omega
          exact ik (by rw [hs.2]; exact this)
      have := hob ⟨i.val, hi'⟩
      unfold byteAt at this
      rw [this]
      simp only [Fin.getElem_fin]
      rw [same i.val i.isLt hi' ik]

end Setup

end Ssz.X86_64.ssz_encode_value
