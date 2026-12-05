import SszProofs.X86_64.ssz_decode_value.PathB11

namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_leaf (byte_outside)

/-- The value of RAX after `mov $1, %eax; shl %cl, %eax; not %eax` with `RCX = d`. -/
def raxClr (d : Nat) : Val :=
  ~~~((((1#64 &&& Size.d.mask) <<< (((nv d).toNat % 256 &&& BitVec.toNat Size.b.mask % 256) % 32)) &&&
    Size.d.mask &&& Size.d.mask) &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask

set_option maxRecDepth 100000 in
theorem clear_byte (d : Nat) (hd1 : 1 ≤ d) (hd : d < 8) (u : UInt8) (M : BitVec 8) (hM : M = u.toBitVec) :
    ((M.setWidth 64 &&& (raxClr d &&& Size.b.mask)) &&& Size.b.mask).setWidth 8 =
      (u &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)).toBitVec := by
  subst hM
  have key : ∀ k, k < 256 → ((((UInt8.ofNat k).toBitVec.setWidth 64) &&& (raxClr d &&& Size.b.mask)) &&&
      Size.b.mask).setWidth 8 = ((UInt8.ofNat k) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)).toBitVec := by
    interval_cases d <;> decide +kernel
  have := key u.toNat (by have := u.toBitVec.isLt; simpa using this)
  simpa using this


theorem byte_write_read (M : Mem) (a v : Val) : (M.writeSize .b a v).read a = v.setWidth 8 := by
  simp only [Mem.writeSize, Size.bytes]
  have h1 := writeN_read_inside M a v 1 0 (by omega) (by omega)
  simp only [BitVec.add_zero] at h1
  rw [h1]
  simp

theorem readB_eq (M : Mem) (p : Val) : M.readSize .b p = (M.read p).setWidth 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes]

theorem addr_clr {c data : Nat} (hc64 : c < 2 ^ 64) (hd64 : data < 2 ^ 64) (h1 : 1 ≤ data) (hc : c + data ≤ 2 ^ 64) :
    nv c + nv data + 18446744073709551615#64 = nv (c + data - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega)]
  simp
  omega

theorem acc_andB (s : Cpu) :
    accessOf i812 s = [⟨false, s.regs.get .r8 + s.regs.get .rdx + 18446744073709551615#64, 1⟩,
      ⟨true, s.regs.get .r8 + s.regs.get .rdx + 18446744073709551615#64, 1⟩] := by
  simp [i812, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Scale.toVal]

end Ssz.X86_64.ssz_decode_value
