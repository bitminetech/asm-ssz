import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 7836 to 7960 (label 70 to the RET: the status
labels 79 to 85 and LEAVE at 90 = 7936), each checked by the kernel.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i7836 : instrAt 7836 = some (Arm64.Instr.cbz (RegWidth.W64) true (Reg.gpr 0x09#5) 0x0000000000000030#64) := by decide +kernel
theorem i7840 : instrAt 7840 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7844 : instrAt 7844 = some (Arm64.Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0b#5) (Reg.gpr 0x1a#5) 59 58) := by decide +kernel
theorem i7848 : instrAt 7848 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0x018#12 false) := by decide +kernel
theorem i7852 : instrAt 7852 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7856 : instrAt 7856 = some (Arm64.Instr.bCond (CondCode.CC) 0x0000000000000024#64) := by decide +kernel
theorem i7860 : instrAt 7860 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0018#16 0) := by decide +kernel
theorem i7864 : instrAt 7864 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7868 : instrAt 7868 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7872 : instrAt 7872 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x09#5) 0x0001#16 0) := by decide +kernel
theorem i7876 : instrAt 7876 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i7880 : instrAt 7880 = some (Arm64.Instr.b 0xfffffffffffffe14#64) := by decide +kernel
theorem i7884 : instrAt 7884 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i7888 : instrAt 7888 = some (Arm64.Instr.b 0x0000000000000030#64) := by decide +kernel
theorem i7892 : instrAt 7892 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0001#16 0) := by decide +kernel
theorem i7896 : instrAt 7896 = some (Arm64.Instr.b 0x0000000000000028#64) := by decide +kernel
theorem i7900 : instrAt 7900 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001d#16 0) := by decide +kernel
theorem i7904 : instrAt 7904 = some (Arm64.Instr.b 0x0000000000000020#64) := by decide +kernel
theorem i7908 : instrAt 7908 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0018#16 0) := by decide +kernel
theorem i7912 : instrAt 7912 = some (Arm64.Instr.b 0x0000000000000018#64) := by decide +kernel
theorem i7916 : instrAt 7916 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0019#16 0) := by decide +kernel
theorem i7920 : instrAt 7920 = some (Arm64.Instr.b 0x0000000000000010#64) := by decide +kernel
theorem i7924 : instrAt 7924 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001a#16 0) := by decide +kernel
theorem i7928 : instrAt 7928 = some (Arm64.Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i7932 : instrAt 7932 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001b#16 0) := by decide +kernel
theorem i7936 : instrAt 7936 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i7940 : instrAt 7940 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i7944 : instrAt 7944 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i7948 : instrAt 7948 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i7952 : instrAt 7952 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i7956 : instrAt 7956 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i7960 : instrAt 7960 = some (Arm64.Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

/-- LEAVE 96 at label 90. -/
theorem leave_code : LeaveCode 7936 192 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel
  i5 := by decide +kernel
  i6 := by decide +kernel

end Ssz.ARM64.ssz_build_proof
