import SszProofs.X86_64.ssz_encode_value.Partial

/-! Offset entries (label 70 and label 40): the 4-byte store of an offset into a hole of
the output, as `patchOffset` of the walk state. The patch lemmas follow the RISC-V proof
(`RISCV64/ssz_encode_value/Store32.lean`). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem patch_in (W : ByteArray) (at_ v k : Nat) (h : at_ + 4 ≤ W.size) (hk : k < 4)
    (hi : at_ + k < (patchOffset W at_ v).size) :
    (patchOffset W at_ v)[at_ + k] = UInt8.ofNat (v / 256 ^ k) := by
  unfold patchOffset
  have s1 : (W.extract 0 at_).size = at_ := by simp; omega
  have s2 : (u32Bytes v).size = 4 := Ssz.Proofs.Reference.CallSite.EncodeChild.u32Bytes_size v
  rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append, s1, s2]; omega),
    ByteArray.getElem_append_right (by rw [s1]; omega)]
  simp only [s1, Nat.add_sub_cancel_left]
  simp [u32Bytes, ByteArray.getElem_eq_getElem_data]

theorem patch_out (W : ByteArray) (at_ v i : Nat) (h : at_ + 4 ≤ W.size) (hi : i < W.size)
    (hn : ¬(at_ ≤ i ∧ i < at_ + 4)) (hi' : i < (patchOffset W at_ v).size) :
    (patchOffset W at_ v)[i] = W[i] := by
  unfold patchOffset
  have s1 : (W.extract 0 at_).size = at_ := by simp; omega
  have s2 : (u32Bytes v).size = 4 := Ssz.Proofs.Reference.CallSite.EncodeChild.u32Bytes_size v
  by_cases hlt : i < at_
  · rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append, s1, s2]; omega),
      ByteArray.getElem_append_left (by rw [s1]; omega)]
    simp [ByteArray.getElem_eq_getElem_data, Array.getElem_extract]
    rfl
  · rw [ByteArray.getElem_append_right (by simp only [ByteArray.size_append, s1, s2]; omega)]
    simp only [ByteArray.size_append, s1, s2]
    simp [ByteArray.getElem_eq_getElem_data, Array.getElem_extract]
    congr 1; omega

theorem byte_u32 (v k : Nat) (hv : v < 2 ^ 64) :
    (UInt8.ofNat (v / 256 ^ k)).toBitVec = (nv v >>> (8 * k)).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [UInt8.toBitVec_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hv, show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]
  exact BitVec.toNat_ofNat _ _

theorem mask_byte (w : Val) (k : Nat) (hk : k < 4) :
    ((w &&& Size.d.mask) >>> (8 * k)).setWidth 8 = (w >>> (8 * k)).setWidth 8 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hm : (Size.d.mask : Val) = 4294967295#64 := rfl
  simp only [hm, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  interval_cases k <;> interval_cases i <;> simp (config := {decide := true}) [BitVec.getLsbD_ofNat]

theorem dword_in (M : Mem) (P : Nat) (w : Val) (i : Nat) (hi : i < 4) :
    (M.writeSize .d (nv P) w).read (nv (P + i)) = (w >>> (8 * i)).setWidth 8 := by
  simp only [Mem.writeSize, Size.bytes]
  have := writeN_read_inside M (nv P) w 4 i hi (by omega)
  rw [← BitVec.ofNat_add] at this
  exact this

theorem dword_out (M : Mem) (P Q : Nat) (hP : P + 4 ≤ 2 ^ 64) (hQ : Q < 2 ^ 64) (hn : Q < P ∨ P + 4 ≤ Q) (w : Val) :
    (M.writeSize .d (nv P) w).read (nv Q) = M.read (nv Q) := by
  simp only [Mem.writeSize, Size.bytes]
  apply writeN_read_outside
  rw [delta_toNat, nv_toNat hQ, nv_toNat (by omega)]
  omega

theorem u64_dword (M : Mem) (P B : Nat) (hP : P + 4 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64) (ap : P + 4 ≤ B ∨ B + 8 ≤ P)
    (w : Val) : u64At (M.writeSize .d (nv P) w).read B = u64At M.read B := by
  apply ssz_child_level.u64_congr
  intro i hi
  exact dword_out M P (B + i) hP (by omega) (by omega) w

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The offset `v` stored at `out + at` writes `patchOffset`; the hole there is closed. -/
theorem outH_patch {M : Mem} {o : ByteArray} {H : Nat → Prop} (hw : writes m a = true) (ho : OutH m a M o H)
    {at_ : Nat} (hat : at_ + 4 ≤ o.size) (hlen : o.size ≤ encodedLength m a) (v : Nat) (hv : v < 2 ^ 64) :
    OutH m a (M.writeSize .d (nv (out m a + at_)) (nv v &&& Size.d.mask)) (patchOffset o at_ v)
      (fun i => H i ∧ ¬(at_ ≤ i ∧ i < at_ + 4)) := by
  have room := h.outRoom
  have oc := h.out_cursor hw
  have cf := h.cursorFits
  unfold Apart at oc
  have ps := Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size_eq o at_ v hat
  refine ⟨?_, fun _ i hni => ?_⟩
  · rw [u64_dword _ _ _ (by omega) (by omega) (by omega), ho.1, ps]
  · show byteAt _ _ = _
    unfold byteAt
    have il : i.val < o.size := by have := i.isLt; omega
    by_cases hin : at_ ≤ i.val ∧ i.val < at_ + 4
    · obtain ⟨iv, hiv⟩ := i
      simp only at hin il
      obtain ⟨k, rfl⟩ : ∃ k, iv = at_ + k := ⟨iv - at_, by omega⟩
      have k4 : k < 4 := by omega
      rw [show addr (out m a + (at_ + k)) = nv (out m a + at_ + k) by rw [Nat.add_assoc],
        dword_in _ _ _ _ k4, mask_byte _ _ k4, ← byte_u32 v k hv]
      simp only [Fin.getElem_fin]
      rw [patch_in o at_ v k hat k4 hiv]
    · rw [show addr (out m a + i.val) = nv (out m a + i.val) from rfl,
        dword_out _ _ _ (by omega) (by omega) (by omega)]
      have := ho.2 hw ⟨i.val, il⟩ (fun c => hni ⟨c, hin⟩)
      unfold byteAt at this
      rw [this]
      simp only [Fin.getElem_fin]
      rw [patch_out o at_ v i.val hat il hin]

end Setup

end Ssz.X86_64.ssz_encode_value
