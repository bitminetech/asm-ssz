import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 3132 to 3256 (label 70 to the RET: the status
labels 79 to 85 and LEAVE at 90 = 3232), each checked by the kernel.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i3132 : instrAt 3132 = some (Arm64.Instr.cbz (RegWidth.W64) true (Reg.gpr 0x09#5) 0x0000000000000030#64) := by decide +kernel
theorem i3136 : instrAt 3136 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3140 : instrAt 3140 = some (Arm64.Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0b#5) (Reg.gpr 0x1a#5) 59 58) := by decide +kernel
theorem i3144 : instrAt 3144 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0x018#12 false) := by decide +kernel
theorem i3148 : instrAt 3148 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3152 : instrAt 3152 = some (Arm64.Instr.bCond (CondCode.CC) 0x0000000000000024#64) := by decide +kernel
theorem i3156 : instrAt 3156 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0018#16 0) := by decide +kernel
theorem i3160 : instrAt 3160 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3164 : instrAt 3164 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3168 : instrAt 3168 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x09#5) 0x0001#16 0) := by decide +kernel
theorem i3172 : instrAt 3172 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i3176 : instrAt 3176 = some (Arm64.Instr.b 0xfffffffffffffe14#64) := by decide +kernel
theorem i3180 : instrAt 3180 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i3184 : instrAt 3184 = some (Arm64.Instr.b 0x0000000000000030#64) := by decide +kernel
theorem i3188 : instrAt 3188 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0001#16 0) := by decide +kernel
theorem i3192 : instrAt 3192 = some (Arm64.Instr.b 0x0000000000000028#64) := by decide +kernel
theorem i3196 : instrAt 3196 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001d#16 0) := by decide +kernel
theorem i3200 : instrAt 3200 = some (Arm64.Instr.b 0x0000000000000020#64) := by decide +kernel
theorem i3204 : instrAt 3204 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0018#16 0) := by decide +kernel
theorem i3208 : instrAt 3208 = some (Arm64.Instr.b 0x0000000000000018#64) := by decide +kernel
theorem i3212 : instrAt 3212 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0019#16 0) := by decide +kernel
theorem i3216 : instrAt 3216 = some (Arm64.Instr.b 0x0000000000000010#64) := by decide +kernel
theorem i3220 : instrAt 3220 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001a#16 0) := by decide +kernel
theorem i3224 : instrAt 3224 = some (Arm64.Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i3228 : instrAt 3228 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001b#16 0) := by decide +kernel
theorem i3232 : instrAt 3232 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i3236 : instrAt 3236 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i3240 : instrAt 3240 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i3244 : instrAt 3244 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i3248 : instrAt 3248 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i3252 : instrAt 3252 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i3256 : instrAt 3256 = some (Arm64.Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

/-- LEAVE 96 at label 90. -/
theorem leave_code : LeaveCode 3232 192 where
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
