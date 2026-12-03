import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof` from its entry to label 30 (text 7200 to 7396),
each checked by the kernel; no word of the function is a relocation.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i7200 : instrAt 7200 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff40#64)) := by decide +kernel
theorem i7204 : instrAt 7204 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i7208 : instrAt 7208 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i7212 : instrAt 7212 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i7216 : instrAt 7216 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i7220 : instrAt 7220 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i7224 : instrAt 7224 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i7228 : instrAt 7228 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7232 : instrAt 7232 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x04#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7236 : instrAt 7236 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7240 : instrAt 7240 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7244 : instrAt 7244 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7248 : instrAt 7248 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7252 : instrAt 7252 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000028#64)) := by decide +kernel
theorem i7256 : instrAt 7256 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x14#5) 0x0048#16 0) := by decide +kernel
theorem i7260 : instrAt 7260 = some (Arm64.Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x14#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x14#5) (Reg.gpr 0x09#5)) := by decide +kernel
theorem i7264 : instrAt 7264 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x19#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7268 : instrAt 7268 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x18#5) 0x0000000000000280#64) := by decide +kernel
theorem i7272 : instrAt 7272 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x001#12 false) := by decide +kernel
theorem i7276 : instrAt 7276 = some (Arm64.Instr.bCond (CondCode.EQ) 0x0000000000000270#64) := by decide +kernel
theorem i7280 : instrAt 7280 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7284 : instrAt 7284 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000040#64)) := by decide +kernel
theorem i7288 : instrAt 7288 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7292 : instrAt 7292 = some (Arm64.Instr.bCond (CondCode.CC) 0x0000000000000258#64) := by decide +kernel
theorem i7296 : instrAt 7296 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x17#5) 0x060#12 false) := by decide +kernel
theorem i7300 : instrAt 7300 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7304 : instrAt 7304 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7308 : instrAt 7308 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7312 : instrAt 7312 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7316 : instrAt 7316 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7320 : instrAt 7320 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7324 : instrAt 7324 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7328 : instrAt 7328 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7332 : instrAt 7332 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x17#5) 0x008#12 false) := by decide +kernel
theorem i7336 : instrAt 7336 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000020#64)) := by decide +kernel
theorem i7340 : instrAt 7340 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0058#16 0) := by decide +kernel
theorem i7344 : instrAt 7344 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7348 : instrAt 7348 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0018#16 0) := by decide +kernel
theorem i7352 : instrAt 7352 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7356 : instrAt 7356 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0040#16 0) := by decide +kernel
theorem i7360 : instrAt 7360 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7364 : instrAt 7364 = some (Arm64.Instr.adr false (Reg.gpr 0x09#5) 0x00000000000003cc#64) := by decide +kernel
theorem i7368 : instrAt 7368 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i7372 : instrAt 7372 = some (Arm64.Instr.dataProc1 (RegWidth.W64) (DataProc1Op.CLZ) (Reg.gpr 0x09#5) (Reg.gpr 0x18#5)) := by decide +kernel
theorem i7376 : instrAt 7376 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x003f#16 0) := by decide +kernel
theorem i7380 : instrAt 7380 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7384 : instrAt 7384 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i7388 : instrAt 7388 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i7392 : instrAt 7392 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i7396 : instrAt 7396 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000018#64)) := by decide +kernel

/-- ENTER 96: a 192-byte frame. -/
theorem enter_code : EnterCode 7200 192 where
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
