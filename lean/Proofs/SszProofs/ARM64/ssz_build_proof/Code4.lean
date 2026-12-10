import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 4228 to 4503, each checked by the kernel
(regenerated 2026-12-10 from the final fixed image (carry zero copy, saturating index adds); no word is a relocation).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

theorem i4228 : instrAt 4228 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i4232 : instrAt 4232 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0d#5) 0x002#12 false) := by decide +kernel
theorem i4236 : instrAt 4236 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i4240 : instrAt 4240 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4244 : instrAt 4244 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4248 : instrAt 4248 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.sp) 0x080#12 false) := by decide +kernel
theorem i4252 : instrAt 4252 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4256 : instrAt 4256 = some (Arm64.Instr.bl 0xfffffffffffff6e0#64) := by decide +kernel
theorem i4260 : instrAt 4260 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c8#64)) := by decide +kernel
theorem i4264 : instrAt 4264 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i4268 : instrAt 4268 = some (Arm64.Instr.b 0xfffffffffffffe48#64) := by decide +kernel
theorem i4272 : instrAt 4272 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i4276 : instrAt 4276 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0e#5) 0x000000000000002c#64) := by decide +kernel
theorem i4280 : instrAt 4280 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i4284 : instrAt 4284 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i4288 : instrAt 4288 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4292 : instrAt 4292 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 5) := by decide +kernel
theorem i4296 : instrAt 4296 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x0c#5) 0x018#12 false) := by decide +kernel
theorem i4300 : instrAt 4300 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4304 : instrAt 4304 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4308 : instrAt 4308 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.sp) 0x080#12 false) := by decide +kernel
theorem i4312 : instrAt 4312 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4316 : instrAt 4316 = some (Arm64.Instr.bl 0xfffffffffffff4b4#64) := by decide +kernel
theorem i4320 : instrAt 4320 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i4324 : instrAt 4324 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c8#64)) := by decide +kernel
theorem i4328 : instrAt 4328 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0b#5) 0x0001#16 0) := by decide +kernel
theorem i4332 : instrAt 4332 = some (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0d#5)) := by decide +kernel
theorem i4336 : instrAt 4336 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4340 : instrAt 4340 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0d#5) 0x040#12 false) := by decide +kernel
theorem i4344 : instrAt 4344 = some (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSINV) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.xzr) (Arm64.CondCode.CC)) := by decide +kernel
theorem i4348 : instrAt 4348 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i4352 : instrAt 4352 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 0x002#12 false) := by decide +kernel
theorem i4356 : instrAt 4356 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c8#64)) := by decide +kernel
theorem i4360 : instrAt 4360 = some (Arm64.Instr.b 0xffffffffffffff1c#64) := by decide +kernel
theorem i4364 : instrAt 4364 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i4368 : instrAt 4368 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x09#5) 0x0000000000000030#64) := by decide +kernel
theorem i4372 : instrAt 4372 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4376 : instrAt 4376 = some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x1a#5) 59 58) := by decide +kernel
theorem i4380 : instrAt 4380 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 0x018#12 false) := by decide +kernel
theorem i4384 : instrAt 4384 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4388 : instrAt 4388 = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000024#64) := by decide +kernel
theorem i4392 : instrAt 4392 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0a#5) 0x0018#16 0) := by decide +kernel
theorem i4396 : instrAt 4396 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i4400 : instrAt 4400 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x16#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4404 : instrAt 4404 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x09#5) 0x0001#16 0) := by decide +kernel
theorem i4408 : instrAt 4408 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i4412 : instrAt 4412 = some (Arm64.Instr.b 0xfffffffffffffcb0#64) := by decide +kernel
theorem i4416 : instrAt 4416 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i4420 : instrAt 4420 = some (Arm64.Instr.b 0x0000000000000038#64) := by decide +kernel
theorem i4424 : instrAt 4424 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0001#16 0) := by decide +kernel
theorem i4428 : instrAt 4428 = some (Arm64.Instr.b 0x0000000000000030#64) := by decide +kernel
theorem i4432 : instrAt 4432 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x001d#16 0) := by decide +kernel
theorem i4436 : instrAt 4436 = some (Arm64.Instr.b 0x0000000000000028#64) := by decide +kernel
theorem i4440 : instrAt 4440 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0018#16 0) := by decide +kernel
theorem i4444 : instrAt 4444 = some (Arm64.Instr.b 0x0000000000000020#64) := by decide +kernel
theorem i4448 : instrAt 4448 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0019#16 0) := by decide +kernel
theorem i4452 : instrAt 4452 = some (Arm64.Instr.b 0x0000000000000018#64) := by decide +kernel
theorem i4456 : instrAt 4456 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x001a#16 0) := by decide +kernel
theorem i4460 : instrAt 4460 = some (Arm64.Instr.b 0x0000000000000010#64) := by decide +kernel
theorem i4464 : instrAt 4464 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x001b#16 0) := by decide +kernel
theorem i4468 : instrAt 4468 = some (Arm64.Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i4472 : instrAt 4472 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0020#16 0) := by decide +kernel
theorem i4476 : instrAt 4476 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i4480 : instrAt 4480 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i4484 : instrAt 4484 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i4488 : instrAt 4488 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i4492 : instrAt 4492 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i4496 : instrAt 4496 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x00000000000000d0#64)) := by decide +kernel
theorem i4500 : instrAt 4500 = some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by decide +kernel

/-- LEAVE 112 at label 90. -/
theorem leave_code : LeaveCode 4476 208 where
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
