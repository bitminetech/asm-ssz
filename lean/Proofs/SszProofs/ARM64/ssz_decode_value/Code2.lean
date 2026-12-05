import SszProofs.ARM64.ssz_decode_value.Code

/-!
The decoded words of `ssz_decode_value`, second part (6236 to 7244).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i6236 : instrAt 6236 = some (Instr.b 0x0000000000000330#64) := by decide +kernel
theorem i6240 : instrAt 6240 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x0d#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6244 : instrAt 6244 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0f#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i6248 : instrAt 6248 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0f#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6252 : instrAt 6252 = some (Instr.bCond (CondCode.NE) 0x000000000000039c#64) := by decide +kernel
theorem i6256 : instrAt 6256 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x1c#5)   (Reg.xzr)   (Reg.gpr 0x0d#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6260 : instrAt 6260 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i6264 : instrAt 6264 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x09#5)   (Reg.gpr 0x1c#5)   0x020#12   false) := by decide +kernel
theorem i6268 : instrAt 6268 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x09#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6272 : instrAt 6272 = some (Instr.bCond (CondCode.CS) 0x0000000000000024#64) := by decide +kernel
theorem i6276 : instrAt 6276 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6280 : instrAt 6280 = some (Instr.tbz (RegWidth.W32) true (Reg.gpr 0x0c#5) 0 0x000000000000000c#64) := by decide +kernel
theorem i6284 : instrAt 6284 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x09#5)   (Reg.gpr 0x09#5)   0x020#12   false) := by decide +kernel
theorem i6288 : instrAt 6288 = some (Instr.b 0xffffffffffffffec#64) := by decide +kernel
theorem i6292 : instrAt 6292 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6296 : instrAt 6296 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i6300 : instrAt 6300 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0a#5)   (AddrMode.RegOffset (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i6304 : instrAt 6304 = some (Instr.b 0x000000000000000c#64) := by decide +kernel
theorem i6308 : instrAt 6308 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x09#5) 0x0000#16 0) := by decide +kernel
theorem i6312 : instrAt 6312 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0a#5)   (Reg.xzr)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6316 : instrAt 6316 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6320 : instrAt 6320 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i6324 : instrAt 6324 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0f#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i6328 : instrAt 6328 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x0f#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6332 : instrAt 6332 = some (Instr.bCond (CondCode.CS) 0x000000000000000c#64) := by decide +kernel
theorem i6336 : instrAt 6336 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000360#64) := by decide +kernel
theorem i6340 : instrAt 6340 = some (Instr.b 0x0000000000000364#64) := by decide +kernel
theorem i6344 : instrAt 6344 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x000000000000000c#64) := by decide +kernel
theorem i6348 : instrAt 6348 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x1c#5)   (Reg.xzr)   (Reg.gpr 0x09#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6352 : instrAt 6352 = some (Instr.b 0xffffffffffffffa4#64) := by decide +kernel
theorem i6356 : instrAt 6356 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i6360 : instrAt 6360 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i6364 : instrAt 6364 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x09#5)   (Reg.gpr 0x1c#5)   0x020#12   false) := by decide +kernel
theorem i6368 : instrAt 6368 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x09#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6372 : instrAt 6372 = some (Instr.bCond (CondCode.CS) 0x0000000000000024#64) := by decide +kernel
theorem i6376 : instrAt 6376 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6380 : instrAt 6380 = some (Instr.tbz (RegWidth.W32) true (Reg.gpr 0x0c#5) 0 0x000000000000000c#64) := by decide +kernel
theorem i6384 : instrAt 6384 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x09#5)   (Reg.gpr 0x09#5)   0x020#12   false) := by decide +kernel
theorem i6388 : instrAt 6388 = some (Instr.b 0xffffffffffffffec#64) := by decide +kernel
theorem i6392 : instrAt 6392 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6396 : instrAt 6396 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i6400 : instrAt 6400 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0a#5)   (AddrMode.RegOffset (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i6404 : instrAt 6404 = some (Instr.b 0x000000000000000c#64) := by decide +kernel
theorem i6408 : instrAt 6408 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x09#5) 0x0000#16 0) := by decide +kernel
theorem i6412 : instrAt 6412 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0a#5)   (Reg.xzr)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6416 : instrAt 6416 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x09#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i6420 : instrAt 6420 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6424 : instrAt 6424 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i6428 : instrAt 6428 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0f#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i6432 : instrAt 6432 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x0f#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6436 : instrAt 6436 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6440 : instrAt 6440 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x16#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6444 : instrAt 6444 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6448 : instrAt 6448 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6452 : instrAt 6452 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i6456 : instrAt 6456 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MADD)   (Reg.gpr 0x18#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x11#5)   (Reg.gpr 0x10#5)) := by decide +kernel
theorem i6460 : instrAt 6460 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i6464 : instrAt 6464 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x16#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i6468 : instrAt 6468 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i6472 : instrAt 6472 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x11#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i6476 : instrAt 6476 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i6480 : instrAt 6480 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x00#5)   (Reg.xzr)   (Reg.gpr 0x13#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6484 : instrAt 6484 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x01#5)   (Reg.xzr)   (Reg.gpr 0x18#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6488 : instrAt 6488 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x02#5)   (Reg.sp)   0x060#12   false) := by decide +kernel
theorem i6492 : instrAt 6492 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x03#5)   (Reg.xzr)   (Reg.gpr 0x15#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6496 : instrAt 6496 = some (Instr.bl 0xfffffffffffffaf0#64) := by decide +kernel
theorem i6500 : instrAt 6500 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x00000000000002c8#64) := by decide +kernel
theorem i6504 : instrAt 6504 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i6508 : instrAt 6508 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x1c#5) 0xffffffffffffff6c#64) := by decide +kernel
theorem i6512 : instrAt 6512 = some (Instr.b 0x000000000000021c#64) := by decide +kernel
theorem i6516 : instrAt 6516 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6520 : instrAt 6520 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6524 : instrAt 6524 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i6528 : instrAt 6528 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MADD)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x11#5)   (Reg.gpr 0x10#5)) := by decide +kernel
theorem i6532 : instrAt 6532 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6536 : instrAt 6536 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x00000000000000b0#64) := by decide +kernel
theorem i6540 : instrAt 6540 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x19#5) 0x0000000000000090#64) := by decide +kernel
theorem i6544 : instrAt 6544 = some (Instr.dataProc2   (RegWidth.W64)   (DataProc2Op.UDIV)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x19#5)   (Reg.gpr 0x0a#5)) := by decide +kernel
theorem i6548 : instrAt 6548 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MSUB)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x19#5)) := by decide +kernel
theorem i6552 : instrAt 6552 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0b#5) 0x0000000000000260#64) := by decide +kernel
theorem i6556 : instrAt 6556 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6560 : instrAt 6560 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6564 : instrAt 6564 = some (Instr.bCond (CondCode.HI) 0x0000000000000234#64) := by decide +kernel
theorem i6568 : instrAt 6568 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6572 : instrAt 6572 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6576 : instrAt 6576 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i6580 : instrAt 6580 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x17#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6584 : instrAt 6584 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6588 : instrAt 6588 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6592 : instrAt 6592 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000020#64)) := by decide +kernel
theorem i6596 : instrAt 6596 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MADD)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x1b#5)   (Reg.xzr)) := by decide +kernel
theorem i6600 : instrAt 6600 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0b#5)   0x007#12   false) := by decide +kernel
theorem i6604 : instrAt 6604 = some (Instr.logicalImm   (RegWidth.W64)   (LogicalOp.AND)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0b#5)   0xfffffffffffffff8#64) := by decide +kernel
theorem i6608 : instrAt 6608 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6612 : instrAt 6612 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6616 : instrAt 6616 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x1b#5) 0x00000000000001b4#64) := by decide +kernel
theorem i6620 : instrAt 6620 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6624 : instrAt 6624 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i6628 : instrAt 6628 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x17#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i6632 : instrAt 6632 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i6636 : instrAt 6636 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x11#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i6640 : instrAt 6640 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i6644 : instrAt 6644 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x00#5)   (Reg.xzr)   (Reg.gpr 0x13#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6648 : instrAt 6648 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x01#5)   (Reg.xzr)   (Reg.gpr 0x1a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6652 : instrAt 6652 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x02#5)   (Reg.sp)   0x060#12   false) := by decide +kernel
theorem i6656 : instrAt 6656 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x03#5)   (Reg.xzr)   (Reg.gpr 0x15#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6660 : instrAt 6660 = some (Instr.bl 0xfffffffffffffa4c#64) := by decide +kernel
theorem i6664 : instrAt 6664 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000224#64) := by decide +kernel
theorem i6668 : instrAt 6668 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000020#64)) := by decide +kernel
theorem i6672 : instrAt 6672 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6676 : instrAt 6676 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x1b#5)   0x001#12   false) := by decide +kernel
theorem i6680 : instrAt 6680 = some (Instr.b 0xffffffffffffffc0#64) := by decide +kernel
theorem i6684 : instrAt 6684 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6688 : instrAt 6688 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6692 : instrAt 6692 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i6696 : instrAt 6696 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x17#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6700 : instrAt 6700 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6704 : instrAt 6704 = some (Instr.str   (MemWidth.X64)   (Reg.xzr)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6708 : instrAt 6708 = some (Instr.b 0x0000000000000158#64) := by decide +kernel
theorem i6712 : instrAt 6712 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x007#12   false) := by decide +kernel
theorem i6716 : instrAt 6716 = some (Instr.bCond (CondCode.NE) 0x0000000000000038#64) := by decide +kernel
theorem i6720 : instrAt 6720 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6724 : instrAt 6724 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x19#5)   (ShiftType.LSR)   2) := by decide +kernel
theorem i6728 : instrAt 6728 = some (Instr.bCond (CondCode.HI) 0x00000000000001b8#64) := by decide +kernel
theorem i6732 : instrAt 6732 = some (Instr.bitfield   (RegWidth.W64)   (BitfieldOp.UBFM)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x1b#5)   62   61) := by decide +kernel
theorem i6736 : instrAt 6736 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6740 : instrAt 6740 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6744 : instrAt 6744 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6748 : instrAt 6748 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6752 : instrAt 6752 = some (Instr.bCond (CondCode.CC) 0x0000000000000160#64) := by decide +kernel
theorem i6756 : instrAt 6756 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6760 : instrAt 6760 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6764 : instrAt 6764 = some (Instr.bCond (CondCode.NE) 0x000000000000019c#64) := by decide +kernel
theorem i6768 : instrAt 6768 = some (Instr.b 0x000000000000005c#64) := by decide +kernel
theorem i6772 : instrAt 6772 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x19#5) 0xffffffffffffffa8#64) := by decide +kernel
theorem i6776 : instrAt 6776 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x19#5)   0x004#12   false) := by decide +kernel
theorem i6780 : instrAt 6780 = some (Instr.bCond (CondCode.CC) 0x0000000000000184#64) := by decide +kernel
theorem i6784 : instrAt 6784 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6788 : instrAt 6788 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   0x004#12   false) := by decide +kernel
theorem i6792 : instrAt 6792 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6796 : instrAt 6796 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6800 : instrAt 6800 = some (Instr.bCond (CondCode.HI) 0x0000000000000130#64) := by decide +kernel
theorem i6804 : instrAt 6804 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6808 : instrAt 6808 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   0x004#12   false) := by decide +kernel
theorem i6812 : instrAt 6812 = some (Instr.bCond (CondCode.CC) 0x0000000000000174#64) := by decide +kernel
theorem i6816 : instrAt 6816 = some (Instr.logicalImm   (RegWidth.W64)   (LogicalOp.ANDS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   0x0000000000000003#64) := by decide +kernel
theorem i6820 : instrAt 6820 = some (Instr.bCond (CondCode.NE) 0x0000000000000174#64) := by decide +kernel
theorem i6824 : instrAt 6824 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6828 : instrAt 6828 = some (Instr.bCond (CondCode.HI) 0x0000000000000174#64) := by decide +kernel
theorem i6832 : instrAt 6832 = some (Instr.bitfield   (RegWidth.W64)   (BitfieldOp.UBFM)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0e#5)   2   63) := by decide +kernel
theorem i6836 : instrAt 6836 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6840 : instrAt 6840 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6844 : instrAt 6844 = some (Instr.bCond (CondCode.HI) 0x000000000000011c#64) := by decide +kernel
theorem i6848 : instrAt 6848 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0e#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6852 : instrAt 6852 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6856 : instrAt 6856 = some (Instr.bCond (CondCode.HI) 0x00000000000000f8#64) := by decide +kernel
theorem i6860 : instrAt 6860 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0000#16 0) := by decide +kernel
theorem i6864 : instrAt 6864 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6868 : instrAt 6868 = some (Instr.bCond (CondCode.CS) 0x0000000000000030#64) := by decide +kernel
theorem i6872 : instrAt 6872 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0c#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i6876 : instrAt 6876 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x0a#5)   0x001#12   false) := by decide +kernel
theorem i6880 : instrAt 6880 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6884 : instrAt 6884 = some (Instr.bCond (CondCode.CS) 0x0000000000000018#64) := by decide +kernel
theorem i6888 : instrAt 6888 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0e#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0d#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i6892 : instrAt 6892 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6896 : instrAt 6896 = some (Instr.bCond (CondCode.CC) 0x0000000000000138#64) := by decide +kernel
theorem i6900 : instrAt 6900 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0a#5)   (Reg.xzr)   (Reg.gpr 0x0d#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6904 : instrAt 6904 = some (Instr.b 0xffffffffffffffd8#64) := by decide +kernel
theorem i6908 : instrAt 6908 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x19#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6912 : instrAt 6912 = some (Instr.bCond (CondCode.CC) 0x0000000000000120#64) := by decide +kernel
theorem i6916 : instrAt 6916 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6920 : instrAt 6920 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6924 : instrAt 6924 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i6928 : instrAt 6928 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x17#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6932 : instrAt 6932 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6936 : instrAt 6936 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6940 : instrAt 6940 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   2) := by decide +kernel
theorem i6944 : instrAt 6944 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6948 : instrAt 6948 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i6952 : instrAt 6952 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x18#5) 0x0000#16 0) := by decide +kernel
theorem i6956 : instrAt 6956 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6960 : instrAt 6960 = some (Instr.bCond (CondCode.CS) 0x000000000000005c#64) := by decide +kernel
theorem i6964 : instrAt 6964 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i6968 : instrAt 6968 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0c#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x18#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i6972 : instrAt 6972 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x18#5)   0x001#12   false) := by decide +kernel
theorem i6976 : instrAt 6976 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0e#5)   (Reg.xzr)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6980 : instrAt 6980 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6984 : instrAt 6984 = some (Instr.bCond (CondCode.CS) 0x0000000000000008#64) := by decide +kernel
theorem i6988 : instrAt 6988 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0e#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0d#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i6992 : instrAt 6992 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0f#5)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6996 : instrAt 6996 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7000 : instrAt 7000 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i7004 : instrAt 7004 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i7008 : instrAt 7008 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0001#16 0) := by decide +kernel
theorem i7012 : instrAt 7012 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x11#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i7016 : instrAt 7016 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0f#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i7020 : instrAt 7020 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x00#5)   (Reg.xzr)   (Reg.gpr 0x13#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7024 : instrAt 7024 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x01#5)   (Reg.xzr)   (Reg.gpr 0x1a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7028 : instrAt 7028 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x02#5)   (Reg.sp)   0x060#12   false) := by decide +kernel
theorem i7032 : instrAt 7032 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x03#5)   (Reg.xzr)   (Reg.gpr 0x15#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7036 : instrAt 7036 = some (Instr.bl 0xfffffffffffff8d4#64) := by decide +kernel
theorem i7040 : instrAt 7040 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x00000000000000ac#64) := by decide +kernel
theorem i7044 : instrAt 7044 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x18#5)   (Reg.gpr 0x18#5)   0x001#12   false) := by decide +kernel
theorem i7048 : instrAt 7048 = some (Instr.b 0xffffffffffffffa4#64) := by decide +kernel
theorem i7052 : instrAt 7052 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x09#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i7056 : instrAt 7056 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x09#5)   0x001#12   false) := by decide +kernel
theorem i7060 : instrAt 7060 = some (Instr.bCond (CondCode.NE) 0x000000000000001c#64) := by decide +kernel
theorem i7064 : instrAt 7064 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7068 : instrAt 7068 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000014#64) := by decide +kernel
theorem i7072 : instrAt 7072 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i7076 : instrAt 7076 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7080 : instrAt 7080 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7084 : instrAt 7084 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7088 : instrAt 7088 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i7092 : instrAt 7092 = some (Instr.b 0x0000000000000080#64) := by decide +kernel
theorem i7096 : instrAt 7096 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0002#16 0) := by decide +kernel
theorem i7100 : instrAt 7100 = some (Instr.b 0x0000000000000070#64) := by decide +kernel
theorem i7104 : instrAt 7104 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0005#16 0) := by decide +kernel
theorem i7108 : instrAt 7108 = some (Instr.b 0x0000000000000068#64) := by decide +kernel
theorem i7112 : instrAt 7112 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0010#16 0) := by decide +kernel
theorem i7116 : instrAt 7116 = some (Instr.b 0x0000000000000060#64) := by decide +kernel
theorem i7120 : instrAt 7120 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000f#16 0) := by decide +kernel
theorem i7124 : instrAt 7124 = some (Instr.b 0x0000000000000058#64) := by decide +kernel
theorem i7128 : instrAt 7128 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0011#16 0) := by decide +kernel
theorem i7132 : instrAt 7132 = some (Instr.b 0x0000000000000050#64) := by decide +kernel
theorem i7136 : instrAt 7136 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000c#16 0) := by decide +kernel
theorem i7140 : instrAt 7140 = some (Instr.b 0x0000000000000048#64) := by decide +kernel
theorem i7144 : instrAt 7144 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000d#16 0) := by decide +kernel
theorem i7148 : instrAt 7148 = some (Instr.b 0x0000000000000040#64) := by decide +kernel
theorem i7152 : instrAt 7152 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000e#16 0) := by decide +kernel
theorem i7156 : instrAt 7156 = some (Instr.b 0x0000000000000038#64) := by decide +kernel
theorem i7160 : instrAt 7160 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0004#16 0) := by decide +kernel
theorem i7164 : instrAt 7164 = some (Instr.b 0x0000000000000030#64) := by decide +kernel
theorem i7168 : instrAt 7168 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0003#16 0) := by decide +kernel
theorem i7172 : instrAt 7172 = some (Instr.b 0x0000000000000028#64) := by decide +kernel
theorem i7176 : instrAt 7176 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0007#16 0) := by decide +kernel
theorem i7180 : instrAt 7180 = some (Instr.b 0x0000000000000020#64) := by decide +kernel
theorem i7184 : instrAt 7184 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000b#16 0) := by decide +kernel
theorem i7188 : instrAt 7188 = some (Instr.b 0x0000000000000018#64) := by decide +kernel
theorem i7192 : instrAt 7192 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000a#16 0) := by decide +kernel
theorem i7196 : instrAt 7196 = some (Instr.b 0x0000000000000010#64) := by decide +kernel
theorem i7200 : instrAt 7200 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0009#16 0) := by decide +kernel
theorem i7204 : instrAt 7204 = some (Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i7208 : instrAt 7208 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0008#16 0) := by decide +kernel
theorem i7212 : instrAt 7212 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x09#5)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i7216 : instrAt 7216 = some (Instr.stp   (RegWidth.W64)   (Reg.gpr 0x09#5)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7220 : instrAt 7220 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x1b#5)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i7224 : instrAt 7224 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x19#5)   (Reg.gpr 0x1a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i7228 : instrAt 7228 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x17#5)   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i7232 : instrAt 7232 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x15#5)   (Reg.gpr 0x16#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i7236 : instrAt 7236 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x13#5)   (Reg.gpr 0x14#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i7240 : instrAt 7240 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x1d#5)   (Reg.gpr 0x1e#5)   (AddrMode.PostIndex (Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i7244 : instrAt 7244 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

end Ssz.ARM64.ssz_decode_value
