import SszModels.ARM64.Decode

/-!
The decoded words of `ssz_decode_value` (text offset 5200, 2048 bytes; the RET at
7244), first part (5200 to 6232), one fact per word, by kernel computation. No word
is a relocation: its six BLs are local calls of itself (target 5200).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

/-- Every word of the function is a plain word. -/
theorem plain_words : ∀ k, k < 512 → relocations.any (·.offset == 5200 + 4 * k) = false := by
  decide +kernel

theorem plain_at (o : Nat) (h1 : 5200 ≤ o) (h2 : o < 7248) (h4 : o % 4 = 0) :
    relocations.any (·.offset == o) = false := by
  have := plain_words ((o - 5200) / 4) (by omega)
  rwa [show 5200 + 4 * ((o - 5200) / 4) = o by omega] at this

theorem i5200 : instrAt 5200 = some (Instr.stp   (RegWidth.W64)   (Reg.gpr 0x1d#5)   (Reg.gpr 0x1e#5)   (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff40#64)) := by decide +kernel
theorem i5204 : instrAt 5204 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x1d#5)   (Reg.sp)   0x000#12   false) := by decide +kernel
theorem i5208 : instrAt 5208 = some (Instr.stp   (RegWidth.W64)   (Reg.gpr 0x13#5)   (Reg.gpr 0x14#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i5212 : instrAt 5212 = some (Instr.stp   (RegWidth.W64)   (Reg.gpr 0x15#5)   (Reg.gpr 0x16#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i5216 : instrAt 5216 = some (Instr.stp   (RegWidth.W64)   (Reg.gpr 0x17#5)   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i5220 : instrAt 5220 = some (Instr.stp   (RegWidth.W64)   (Reg.gpr 0x19#5)   (Reg.gpr 0x1a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i5224 : instrAt 5224 = some (Instr.stp   (RegWidth.W64)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i5228 : instrAt 5228 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x13#5)   (Reg.xzr)   (Reg.gpr 0x00#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5232 : instrAt 5232 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x14#5)   (Reg.xzr)   (Reg.gpr 0x01#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5236 : instrAt 5236 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x15#5)   (Reg.xzr)   (Reg.gpr 0x03#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5240 : instrAt 5240 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x09#5)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5244 : instrAt 5244 = some (Instr.stp   (RegWidth.W64)   (Reg.gpr 0x09#5)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i5248 : instrAt 5248 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x16#5)   (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5252 : instrAt 5252 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x17#5)   (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5256 : instrAt 5256 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x09#5)   (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5260 : instrAt 5260 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x19#5)   (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000018#64)) := by decide +kernel
theorem i5264 : instrAt 5264 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x16#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i5268 : instrAt 5268 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x09#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i5272 : instrAt 5272 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5276 : instrAt 5276 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000024#64) := by decide +kernel
theorem i5280 : instrAt 5280 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000030#64)) := by decide +kernel
theorem i5284 : instrAt 5284 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x16#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5288 : instrAt 5288 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5292 : instrAt 5292 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x009#12   false) := by decide +kernel
theorem i5296 : instrAt 5296 = some (Instr.bCond (CondCode.EQ) 0x00000000000002dc#64) := by decide +kernel
theorem i5300 : instrAt 5300 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x17#5)   (Reg.xzr)   (Reg.gpr 0x16#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5304 : instrAt 5304 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x16#5)   (Reg.gpr 0x16#5)   0x008#12   false) := by decide +kernel
theorem i5308 : instrAt 5308 = some (Instr.b 0x0000000000000108#64) := by decide +kernel
theorem i5312 : instrAt 5312 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i5316 : instrAt 5316 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000100#64) := by decide +kernel
theorem i5320 : instrAt 5320 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x009#12   false) := by decide +kernel
theorem i5324 : instrAt 5324 = some (Instr.bCond (CondCode.EQ) 0x00000000000002c0#64) := by decide +kernel
theorem i5328 : instrAt 5328 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x007#12   false) := by decide +kernel
theorem i5332 : instrAt 5332 = some (Instr.bCond (CondCode.EQ) 0x000000000000008c#64) := by decide +kernel
theorem i5336 : instrAt 5336 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x19#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5340 : instrAt 5340 = some (Instr.bCond (CondCode.NE) 0x00000000000006dc#64) := by decide +kernel
theorem i5344 : instrAt 5344 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5348 : instrAt 5348 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i5352 : instrAt 5352 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5356 : instrAt 5356 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5360 : instrAt 5360 = some (Instr.bCond (CondCode.CC) 0x00000000000006d0#64) := by decide +kernel
theorem i5364 : instrAt 5364 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5368 : instrAt 5368 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x002#12   false) := by decide +kernel
theorem i5372 : instrAt 5372 = some (Instr.bCond (CondCode.NE) 0x0000000000000014#64) := by decide +kernel
theorem i5376 : instrAt 5376 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.B8)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5380 : instrAt 5380 = some (Instr.addSubImm   (RegWidth.W32)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   0x001#12   false) := by decide +kernel
theorem i5384 : instrAt 5384 = some (Instr.bCond (CondCode.HI) 0x00000000000006c0#64) := by decide +kernel
theorem i5388 : instrAt 5388 = some (Instr.b 0x0000000000000024#64) := by decide +kernel
theorem i5392 : instrAt 5392 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x005#12   false) := by decide +kernel
theorem i5396 : instrAt 5396 = some (Instr.bCond (CondCode.NE) 0x000000000000001c#64) := by decide +kernel
theorem i5400 : instrAt 5400 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5404 : instrAt 5404 = some (Instr.logicalImm   (RegWidth.W64)   (LogicalOp.ANDS)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x0e#5)   0x0000000000000007#64) := by decide +kernel
theorem i5408 : instrAt 5408 = some (Instr.bCond (CondCode.EQ) 0x0000000000000010#64) := by decide +kernel
theorem i5412 : instrAt 5412 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.B8)   false   (Reg.gpr 0x0f#5)   (AddrMode.UnscaledOffset (Reg.gpr 0x0c#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i5416 : instrAt 5416 = some (Instr.dataProc2   (RegWidth.W32)   (DataProc2Op.LSRV)   (Reg.gpr 0x0f#5)   (Reg.gpr 0x0f#5)   (Reg.gpr 0x0e#5)) := by decide +kernel
theorem i5420 : instrAt 5420 = some (Instr.cbz (RegWidth.W32) true (Reg.gpr 0x0f#5) 0x00000000000006a4#64) := by decide +kernel
theorem i5424 : instrAt 5424 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5428 : instrAt 5428 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5432 : instrAt 5432 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000024#64) := by decide +kernel
theorem i5436 : instrAt 5436 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0f#5)   (Reg.xzr)   (Reg.gpr 0x16#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5440 : instrAt 5440 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x10#5)   (Reg.xzr)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5444 : instrAt 5444 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x11#5)   (Reg.xzr)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5448 : instrAt 5448 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x11#5) 0x0000000000000014#64) := by decide +kernel
theorem i5452 : instrAt 5452 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.B8)   false   (Reg.gpr 0x0e#5)   (AddrMode.PostIndex (Reg.gpr 0x10#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5456 : instrAt 5456 = some (Instr.str   (MemWidth.B8)   (Reg.gpr 0x0e#5)   (AddrMode.PostIndex (Reg.gpr 0x0f#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5460 : instrAt 5460 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x11#5)   (Reg.gpr 0x11#5)   0x001#12   false) := by decide +kernel
theorem i5464 : instrAt 5464 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i5468 : instrAt 5468 = some (Instr.b 0x0000000000000630#64) := by decide +kernel
theorem i5472 : instrAt 5472 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x19#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5476 : instrAt 5476 = some (Instr.bCond (CondCode.NE) 0x0000000000000654#64) := by decide +kernel
theorem i5480 : instrAt 5480 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5484 : instrAt 5484 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5488 : instrAt 5488 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i5492 : instrAt 5492 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MADD)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x11#5)   (Reg.gpr 0x10#5)) := by decide +kernel
theorem i5496 : instrAt 5496 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5500 : instrAt 5500 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x1c#5)   (Reg.xzr)   (Reg.gpr 0x16#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5504 : instrAt 5504 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x1b#5) 0x000000000000060c#64) := by decide +kernel
theorem i5508 : instrAt 5508 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000018#64)) := by decide +kernel
theorem i5512 : instrAt 5512 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i5516 : instrAt 5516 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x17#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i5520 : instrAt 5520 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i5524 : instrAt 5524 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x11#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i5528 : instrAt 5528 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i5532 : instrAt 5532 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x00#5)   (Reg.xzr)   (Reg.gpr 0x13#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5536 : instrAt 5536 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x01#5)   (Reg.xzr)   (Reg.gpr 0x1a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5540 : instrAt 5540 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x02#5)   (Reg.sp)   0x060#12   false) := by decide +kernel
theorem i5544 : instrAt 5544 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x03#5)   (Reg.xzr)   (Reg.gpr 0x15#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5548 : instrAt 5548 = some (Instr.bl 0xfffffffffffffea4#64) := by decide +kernel
theorem i5552 : instrAt 5552 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x000000000000067c#64) := by decide +kernel
theorem i5556 : instrAt 5556 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000020#64)) := by decide +kernel
theorem i5560 : instrAt 5560 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5564 : instrAt 5564 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x1b#5)   0x001#12   false) := by decide +kernel
theorem i5568 : instrAt 5568 = some (Instr.b 0xffffffffffffffc0#64) := by decide +kernel
theorem i5572 : instrAt 5572 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x009#12   false) := by decide +kernel
theorem i5576 : instrAt 5576 = some (Instr.bCond (CondCode.NE) 0x0000000000000050#64) := by decide +kernel
theorem i5580 : instrAt 5580 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1a#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5584 : instrAt 5584 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i5588 : instrAt 5588 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i5592 : instrAt 5592 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0001#16 0) := by decide +kernel
theorem i5596 : instrAt 5596 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x11#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i5600 : instrAt 5600 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x19#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i5604 : instrAt 5604 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x00#5)   (Reg.xzr)   (Reg.gpr 0x13#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5608 : instrAt 5608 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x01#5)   (Reg.xzr)   (Reg.gpr 0x14#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5612 : instrAt 5612 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x02#5)   (Reg.sp)   0x060#12   false) := by decide +kernel
theorem i5616 : instrAt 5616 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x03#5)   (Reg.xzr)   (Reg.gpr 0x15#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5620 : instrAt 5620 = some (Instr.bl 0xfffffffffffffe5c#64) := by decide +kernel
theorem i5624 : instrAt 5624 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000634#64) := by decide +kernel
theorem i5628 : instrAt 5628 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1b#5) 0x0001#16 0) := by decide +kernel
theorem i5632 : instrAt 5632 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5636 : instrAt 5636 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i5640 : instrAt 5640 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x17#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5644 : instrAt 5644 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5648 : instrAt 5648 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5652 : instrAt 5652 = some (Instr.b 0x0000000000000578#64) := by decide +kernel
theorem i5656 : instrAt 5656 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x004#12   false) := by decide +kernel
theorem i5660 : instrAt 5660 = some (Instr.bCond (CondCode.NE) 0x0000000000000084#64) := by decide +kernel
theorem i5664 : instrAt 5664 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5668 : instrAt 5668 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x19#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5672 : instrAt 5672 = some (Instr.bCond (CondCode.HI) 0x00000000000005b0#64) := by decide +kernel
theorem i5676 : instrAt 5676 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5680 : instrAt 5680 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i5684 : instrAt 5684 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5688 : instrAt 5688 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5692 : instrAt 5692 = some (Instr.bCond (CondCode.CC) 0x0000000000000584#64) := by decide +kernel
theorem i5696 : instrAt 5696 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5700 : instrAt 5700 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5704 : instrAt 5704 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1a#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5708 : instrAt 5708 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5712 : instrAt 5712 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i5716 : instrAt 5716 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x17#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5720 : instrAt 5720 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5724 : instrAt 5724 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x19#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5728 : instrAt 5728 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5732 : instrAt 5732 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000024#64) := by decide +kernel
theorem i5736 : instrAt 5736 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0f#5)   (Reg.xzr)   (Reg.gpr 0x1a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5740 : instrAt 5740 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x10#5)   (Reg.xzr)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5744 : instrAt 5744 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x11#5)   (Reg.xzr)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5748 : instrAt 5748 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x11#5) 0x0000000000000014#64) := by decide +kernel
theorem i5752 : instrAt 5752 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.B8)   false   (Reg.gpr 0x0e#5)   (AddrMode.PostIndex (Reg.gpr 0x10#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5756 : instrAt 5756 = some (Instr.str   (MemWidth.B8)   (Reg.gpr 0x0e#5)   (AddrMode.PostIndex (Reg.gpr 0x0f#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5760 : instrAt 5760 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x11#5)   (Reg.gpr 0x11#5)   0x001#12   false) := by decide +kernel
theorem i5764 : instrAt 5764 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i5768 : instrAt 5768 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0a#5)   (Reg.xzr)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5772 : instrAt 5772 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x0a#5)   0x007#12   false) := by decide +kernel
theorem i5776 : instrAt 5776 = some (Instr.logicalImm   (RegWidth.W64)   (LogicalOp.AND)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x0a#5)   0xfffffffffffffff8#64) := by decide +kernel
theorem i5780 : instrAt 5780 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5784 : instrAt 5784 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5788 : instrAt 5788 = some (Instr.b 0x00000000000004f0#64) := by decide +kernel
theorem i5792 : instrAt 5792 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x006#12   false) := by decide +kernel
theorem i5796 : instrAt 5796 = some (Instr.bCond (CondCode.NE) 0x00000000000002d0#64) := by decide +kernel
theorem i5800 : instrAt 5800 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5804 : instrAt 5804 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i5808 : instrAt 5808 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5812 : instrAt 5812 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5816 : instrAt 5816 = some (Instr.bCond (CondCode.CC) 0x0000000000000508#64) := by decide +kernel
theorem i5820 : instrAt 5820 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5824 : instrAt 5824 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x19#5) 0x0000000000000520#64) := by decide +kernel
theorem i5828 : instrAt 5828 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.B8)   false   (Reg.gpr 0x0e#5)   (AddrMode.UnscaledOffset (Reg.gpr 0x0c#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i5832 : instrAt 5832 = some (Instr.cbz (RegWidth.W32) true (Reg.gpr 0x0e#5) 0x000000000000001c#64) := by decide +kernel
theorem i5836 : instrAt 5836 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0f#5)   (Reg.xzr)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5840 : instrAt 5840 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0f#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5844 : instrAt 5844 = some (Instr.bCond (CondCode.CS) 0x0000000000000514#64) := by decide +kernel
theorem i5848 : instrAt 5848 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.B8)   false   (Reg.gpr 0x10#5)   (AddrMode.PostIndex (Reg.gpr 0x0f#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5852 : instrAt 5852 = some (Instr.cbz (RegWidth.W32) false (Reg.gpr 0x10#5) 0xfffffffffffffff4#64) := by decide +kernel
theorem i5856 : instrAt 5856 = some (Instr.b 0x0000000000000510#64) := by decide +kernel
theorem i5860 : instrAt 5860 = some (Instr.dataProc1 (RegWidth.W32) (DataProc1Op.CLZ) (Reg.gpr 0x0f#5) (Reg.gpr 0x0e#5)) := by decide +kernel
theorem i5864 : instrAt 5864 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x001f#16 0) := by decide +kernel
theorem i5868 : instrAt 5868 = some (Instr.addSubShift   (RegWidth.W32)   (AddSubOp.SUB)   (Reg.gpr 0x18#5)   (Reg.gpr 0x10#5)   (Reg.gpr 0x0f#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5872 : instrAt 5872 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x19#5)   0x001#12   false) := by decide +kernel
theorem i5876 : instrAt 5876 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x18#5)   (Reg.gpr 0x10#5)   (ShiftType.LSL)   3) := by decide +kernel
theorem i5880 : instrAt 5880 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5884 : instrAt 5884 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5888 : instrAt 5888 = some (Instr.bCond (CondCode.HI) 0x00000000000004d8#64) := by decide +kernel
theorem i5892 : instrAt 5892 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5896 : instrAt 5896 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x1a#5)   0x007#12   false) := by decide +kernel
theorem i5900 : instrAt 5900 = some (Instr.bitfield   (RegWidth.W64)   (BitfieldOp.UBFM)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x1b#5)   3   63) := by decide +kernel
theorem i5904 : instrAt 5904 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5908 : instrAt 5908 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5912 : instrAt 5912 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i5916 : instrAt 5916 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x17#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5920 : instrAt 5920 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5924 : instrAt 5924 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1a#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5928 : instrAt 5928 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5932 : instrAt 5932 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000024#64) := by decide +kernel
theorem i5936 : instrAt 5936 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0f#5)   (Reg.xzr)   (Reg.gpr 0x1c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5940 : instrAt 5940 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x10#5)   (Reg.xzr)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5944 : instrAt 5944 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x11#5)   (Reg.xzr)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5948 : instrAt 5948 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x11#5) 0x0000000000000014#64) := by decide +kernel
theorem i5952 : instrAt 5952 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.B8)   false   (Reg.gpr 0x0e#5)   (AddrMode.PostIndex (Reg.gpr 0x10#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5956 : instrAt 5956 = some (Instr.str   (MemWidth.B8)   (Reg.gpr 0x0e#5)   (AddrMode.PostIndex (Reg.gpr 0x0f#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5960 : instrAt 5960 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x11#5)   (Reg.gpr 0x11#5)   0x001#12   false) := by decide +kernel
theorem i5964 : instrAt 5964 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i5968 : instrAt 5968 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x18#5) 0x0000000000000024#64) := by decide +kernel
theorem i5972 : instrAt 5972 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5976 : instrAt 5976 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x000000000000001c#64) := by decide +kernel
theorem i5980 : instrAt 5980 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i5984 : instrAt 5984 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.B8)   false   (Reg.gpr 0x11#5)   (AddrMode.UnscaledOffset (Reg.gpr 0x10#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i5988 : instrAt 5988 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x0e#5) 0x0001#16 0) := by decide +kernel
theorem i5992 : instrAt 5992 = some (Instr.dataProc2   (RegWidth.W32)   (DataProc2Op.LSLV)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x18#5)) := by decide +kernel
theorem i5996 : instrAt 5996 = some (Instr.logicalShift   (RegWidth.W32)   (LogicalOp.BIC)   (Reg.gpr 0x11#5)   (Reg.gpr 0x11#5)   (Reg.gpr 0x0e#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6000 : instrAt 6000 = some (Instr.str   (MemWidth.B8)   (Reg.gpr 0x11#5)   (AddrMode.UnscaledOffset (Reg.gpr 0x10#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i6004 : instrAt 6004 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0a#5)   (Reg.xzr)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6008 : instrAt 6008 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x0a#5)   0x007#12   false) := by decide +kernel
theorem i6012 : instrAt 6012 = some (Instr.logicalImm   (RegWidth.W64)   (LogicalOp.AND)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x0a#5)   0xfffffffffffffff8#64) := by decide +kernel
theorem i6016 : instrAt 6016 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6020 : instrAt 6020 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6024 : instrAt 6024 = some (Instr.b 0x0000000000000404#64) := by decide +kernel
theorem i6028 : instrAt 6028 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6032 : instrAt 6032 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6036 : instrAt 6036 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   5) := by decide +kernel
theorem i6040 : instrAt 6040 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6044 : instrAt 6044 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   5) := by decide +kernel
theorem i6048 : instrAt 6048 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i6052 : instrAt 6052 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6056 : instrAt 6056 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i6060 : instrAt 6060 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i6064 : instrAt 6064 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x1c#5)   (Reg.xzr)   (Reg.gpr 0x1a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6068 : instrAt 6068 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i6072 : instrAt 6072 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6076 : instrAt 6076 = some (Instr.bCond (CondCode.CS) 0x0000000000000084#64) := by decide +kernel
theorem i6080 : instrAt 6080 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6084 : instrAt 6084 = some (Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x000000000000002c#64) := by decide +kernel
theorem i6088 : instrAt 6088 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i6092 : instrAt 6092 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0b#5) 0x0000000000000008#64) := by decide +kernel
theorem i6096 : instrAt 6096 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i6100 : instrAt 6100 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6104 : instrAt 6104 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   0x004#12   false) := by decide +kernel
theorem i6108 : instrAt 6108 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6112 : instrAt 6112 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6116 : instrAt 6116 = some (Instr.bCond (CondCode.HI) 0x00000000000003dc#64) := by decide +kernel
theorem i6120 : instrAt 6120 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6124 : instrAt 6124 = some (Instr.b 0x000000000000004c#64) := by decide +kernel
theorem i6128 : instrAt 6128 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6132 : instrAt 6132 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x16#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6136 : instrAt 6136 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6140 : instrAt 6140 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6144 : instrAt 6144 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i6148 : instrAt 6148 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MADD)   (Reg.gpr 0x18#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x11#5)   (Reg.gpr 0x10#5)) := by decide +kernel
theorem i6152 : instrAt 6152 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6156 : instrAt 6156 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i6160 : instrAt 6160 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x16#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i6164 : instrAt 6164 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i6168 : instrAt 6168 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x11#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i6172 : instrAt 6172 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i6176 : instrAt 6176 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x00#5)   (Reg.xzr)   (Reg.gpr 0x13#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6180 : instrAt 6180 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x01#5)   (Reg.xzr)   (Reg.gpr 0x18#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6184 : instrAt 6184 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x02#5)   (Reg.sp)   0x060#12   false) := by decide +kernel
theorem i6188 : instrAt 6188 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x03#5)   (Reg.xzr)   (Reg.gpr 0x15#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6192 : instrAt 6192 = some (Instr.bl 0xfffffffffffffc20#64) := by decide +kernel
theorem i6196 : instrAt 6196 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x00000000000003f8#64) := by decide +kernel
theorem i6200 : instrAt 6200 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x1c#5)   0x020#12   false) := by decide +kernel
theorem i6204 : instrAt 6204 = some (Instr.b 0xffffffffffffff78#64) := by decide +kernel
theorem i6208 : instrAt 6208 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6212 : instrAt 6212 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i6216 : instrAt 6216 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6220 : instrAt 6220 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i6224 : instrAt 6224 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0d#5) 0x0000000000000010#64) := by decide +kernel
theorem i6228 : instrAt 6228 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x19#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i6232 : instrAt 6232 = some (Instr.bCond (CondCode.NE) 0x0000000000000360#64) := by decide +kernel

end Ssz.ARM64.ssz_decode_value
