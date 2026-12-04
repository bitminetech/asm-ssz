import SszModels.ARM64.Decode

/-!
The decoded words of `ssz_value_level` (text offset 128, 484 bytes) and
`ssz_child_level` (text offset 624, 344 bytes), one fact per word, by kernel
computation. No word of either function is a relocation: the BL of
`ssz_child_level` at 924 is a local call of `ssz_value_level`.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

/-- Every word of both functions is a plain word. -/
theorem plain_words : ∀ k, k < 210 → relocations.any (·.offset == 128 + 4 * k) = false := by
  decide +kernel

/-- Every word of `ssz_active_fields_word` (2160 to 2243) is a plain word. -/
theorem plain_words2 : ∀ k, k < 21 → relocations.any (·.offset == 2160 + 4 * k) = false := by
  decide +kernel

theorem plain_at2 (o : Nat) (h1 : 2160 ≤ o) (h2 : o < 2244) (h4 : o % 4 = 0) :
    relocations.any (·.offset == o) = false := by
  have := plain_words2 ((o - 2160) / 4) (by omega)
  rwa [show 2160 + 4 * ((o - 2160) / 4) = o by omega] at this

theorem plain_at (o : Nat) (h1 : 128 ≤ o) (h2 : o < 968) (h4 : o % 4 = 0) :
    relocations.any (·.offset == o) = false := by
  have := plain_words ((o - 128) / 4) (by omega)
  rwa [show 128 + 4 * ((o - 128) / 4) = o by omega] at this

theorem i128 : instrAt 128 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i132 : instrAt 132 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000008#64)) := by decide +kernel
theorem i136 : instrAt 136 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000010#64)) := by decide +kernel
theorem i140 : instrAt 140 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000000#64)) := by decide +kernel
theorem i144 : instrAt 144 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000038#64)) := by decide +kernel
theorem i148 : instrAt 148 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) 0x001#12 false) := by decide +kernel
theorem i152 : instrAt 152 = some (Instr.condSelect (RegWidth.W64) (CondSelectOp.CSEL) (Reg.gpr 0x0d#5) (Reg.xzr) (Reg.gpr 0x0d#5) (CondCode.CC)) := by decide +kernel
theorem i156 : instrAt 156 = some (Instr.dataProc1 (RegWidth.W64) (DataProc1Op.CLZ) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5)) := by decide +kernel
theorem i160 : instrAt 160 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0e#5) 0x0040#16 0) := by decide +kernel
theorem i164 : instrAt 164 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0d#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i168 : instrAt 168 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000028#64)) := by decide +kernel
theorem i172 : instrAt 172 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000030#64)) := by decide +kernel
theorem i176 : instrAt 176 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000038#64)) := by decide +kernel
theorem i180 : instrAt 180 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000020#64)) := by decide +kernel
theorem i184 : instrAt 184 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000040#64)) := by decide +kernel
theorem i188 : instrAt 188 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000048#64)) := by decide +kernel
theorem i192 : instrAt 192 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i196 : instrAt 196 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) 0x009#12 false) := by decide +kernel
theorem i200 : instrAt 200 = some (Instr.bCond (CondCode.EQ) 0x000000000000010c#64) := by decide +kernel
theorem i204 : instrAt 204 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0a#5) (Reg.xzr) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i208 : instrAt 208 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x008#12 false) := by decide +kernel
theorem i212 : instrAt 212 = some (Instr.b 0x0000000000000034#64) := by decide +kernel
theorem i216 : instrAt 216 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000018#64)) := by decide +kernel
theorem i220 : instrAt 220 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0d#5) 0x000000000000002c#64) := by decide +kernel
theorem i224 : instrAt 224 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) 0x009#12 false) := by decide +kernel
theorem i228 : instrAt 228 = some (Instr.bCond (CondCode.EQ) 0x00000000000000f0#64) := by decide +kernel
theorem i232 : instrAt 232 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) 0x007#12 false) := by decide +kernel
theorem i236 : instrAt 236 = some (Instr.bCond (CondCode.NE) 0x0000000000000154#64) := by decide +kernel
theorem i240 : instrAt 240 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000010#64)) := by decide +kernel
theorem i244 : instrAt 244 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000000#64)) := by decide +kernel
theorem i248 : instrAt 248 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i252 : instrAt 252 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i256 : instrAt 256 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000008#64)) := by decide +kernel
theorem i260 : instrAt 260 = some (Instr.b 0x0000000000000078#64) := by decide +kernel
theorem i264 : instrAt 264 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i268 : instrAt 268 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i272 : instrAt 272 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0f#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000008#64)) := by decide +kernel
theorem i276 : instrAt 276 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x09#5) (Reg.xzr) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i280 : instrAt 280 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0e#5) (Reg.xzr) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i284 : instrAt 284 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) 0x009#12 false) := by decide +kernel
theorem i288 : instrAt 288 = some (Instr.bCond (CondCode.EQ) 0x00000000000000b4#64) := by decide +kernel
theorem i292 : instrAt 292 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x0001#16 0) := by decide +kernel
theorem i296 : instrAt 296 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) 0x004#12 false) := by decide +kernel
theorem i300 : instrAt 300 = some (Instr.bCond (CondCode.NE) 0x0000000000000014#64) := by decide +kernel
theorem i304 : instrAt 304 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000038#64)) := by decide +kernel
theorem i308 : instrAt 308 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000030#64)) := by decide +kernel
theorem i312 : instrAt 312 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0d#5) (Reg.xzr) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i316 : instrAt 316 = some (Instr.b 0x0000000000000104#64) := by decide +kernel
theorem i320 : instrAt 320 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) 0x006#12 false) := by decide +kernel
theorem i324 : instrAt 324 = some (Instr.bCond (CondCode.NE) 0x0000000000000018#64) := by decide +kernel
theorem i328 : instrAt 328 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000038#64)) := by decide +kernel
theorem i332 : instrAt 332 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000030#64)) := by decide +kernel
theorem i336 : instrAt 336 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0e#5) 0x007#12 false) := by decide +kernel
theorem i340 : instrAt 340 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) 3 63) := by decide +kernel
theorem i344 : instrAt 344 = some (Instr.b 0x00000000000000e8#64) := by decide +kernel
theorem i348 : instrAt 348 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) 0x008#12 false) := by decide +kernel
theorem i352 : instrAt 352 = some (Instr.bCond (CondCode.NE) 0x000000000000000c#64) := by decide +kernel
theorem i356 : instrAt 356 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000038#64)) := by decide +kernel
theorem i360 : instrAt 360 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000030#64)) := by decide +kernel
theorem i364 : instrAt 364 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000010#64)) := by decide +kernel
theorem i368 : instrAt 368 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000000#64)) := by decide +kernel
theorem i372 : instrAt 372 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i376 : instrAt 376 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i380 : instrAt 380 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x0f#5) 0x0000000000000018#64)) := by decide +kernel
theorem i384 : instrAt 384 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0d#5) 0x0000000000000038#64) := by decide +kernel
theorem i388 : instrAt 388 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x0f#5) 0x0000000000000000#64)) := by decide +kernel
theorem i392 : instrAt 392 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x10#5) 0x002#12 false) := by decide +kernel
theorem i396 : instrAt 396 = some (Instr.bCond (CondCode.HI) 0x000000000000000c#64) := by decide +kernel
theorem i400 : instrAt 400 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x0d#5) (Reg.xzr)) := by decide +kernel
theorem i404 : instrAt 404 = some (Instr.b 0x00000000000000ac#64) := by decide +kernel
theorem i408 : instrAt 408 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x0001#16 0) := by decide +kernel
theorem i412 : instrAt 412 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000000#64)) := by decide +kernel
theorem i416 : instrAt 416 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000008#64)) := by decide +kernel
theorem i420 : instrAt 420 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0f#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000010#64)) := by decide +kernel
theorem i424 : instrAt 424 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000018#64)) := by decide +kernel
theorem i428 : instrAt 428 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x0f#5) 0x0000000000000020#64)) := by decide +kernel
theorem i432 : instrAt 432 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000020#64)) := by decide +kernel
theorem i436 : instrAt 436 = some (Instr.b 0x00000000000000a8#64) := by decide +kernel
theorem i440 : instrAt 440 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x0002#16 0) := by decide +kernel
theorem i444 : instrAt 444 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000000#64)) := by decide +kernel
theorem i448 : instrAt 448 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000008#64)) := by decide +kernel
theorem i452 : instrAt 452 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0f#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000010#64)) := by decide +kernel
theorem i456 : instrAt 456 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000018#64)) := by decide +kernel
theorem i460 : instrAt 460 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000048#64)) := by decide +kernel
theorem i464 : instrAt 464 = some (Instr.b 0x000000000000008c#64) := by decide +kernel
theorem i468 : instrAt 468 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000038#64)) := by decide +kernel
theorem i472 : instrAt 472 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADDS) (Reg.xzr) (Reg.gpr 0x10#5) 0x001#12 false) := by decide +kernel
theorem i476 : instrAt 476 = some (Instr.bCond (CondCode.EQ) 0x0000000000000020#64) := by decide +kernel
theorem i480 : instrAt 480 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x0003#16 0) := by decide +kernel
theorem i484 : instrAt 484 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000000#64)) := by decide +kernel
theorem i488 : instrAt 488 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000008#64)) := by decide +kernel
theorem i492 : instrAt 492 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000008#64)) := by decide +kernel
theorem i496 : instrAt 496 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000010#64)) := by decide +kernel
theorem i500 : instrAt 500 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000018#64)) := by decide +kernel
theorem i504 : instrAt 504 = some (Instr.b 0x0000000000000064#64) := by decide +kernel
theorem i508 : instrAt 508 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x0004#16 0) := by decide +kernel
theorem i512 : instrAt 512 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000000#64)) := by decide +kernel
theorem i516 : instrAt 516 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000010#64)) := by decide +kernel
theorem i520 : instrAt 520 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000008#64)) := by decide +kernel
theorem i524 : instrAt 524 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i528 : instrAt 528 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) 0x001#12 false) := by decide +kernel
theorem i532 : instrAt 532 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i536 : instrAt 536 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i540 : instrAt 540 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x10#5) 0x0000000000000018#64)) := by decide +kernel
theorem i544 : instrAt 544 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) 8 63) := by decide +kernel
theorem i548 : instrAt 548 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) 0x001#12 false) := by decide +kernel
theorem i552 : instrAt 552 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000008#64)) := by decide +kernel
theorem i556 : instrAt 556 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000010#64)) := by decide +kernel
theorem i560 : instrAt 560 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000018#64)) := by decide +kernel
theorem i564 : instrAt 564 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x0002#16 0) := by decide +kernel
theorem i568 : instrAt 568 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000030#64)) := by decide +kernel
theorem i572 : instrAt 572 = some (Instr.b 0x0000000000000020#64) := by decide +kernel
theorem i576 : instrAt 576 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x0000#16 0) := by decide +kernel
theorem i580 : instrAt 580 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000000#64)) := by decide +kernel
theorem i584 : instrAt 584 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000010#64)) := by decide +kernel
theorem i588 : instrAt 588 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000018#64)) := by decide +kernel
theorem i592 : instrAt 592 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x0d#5) 0x01f#12 false) := by decide +kernel
theorem i596 : instrAt 596 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) 5 63) := by decide +kernel
theorem i600 : instrAt 600 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000008#64)) := by decide +kernel
theorem i604 : instrAt 604 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i608 : instrAt 608 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel
theorem i652 : instrAt 652 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i656 : instrAt 656 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x14#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i660 : instrAt 660 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i664 : instrAt 664 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i668 : instrAt 668 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i672 : instrAt 672 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) 0x001#12 false) := by decide +kernel
theorem i676 : instrAt 676 = some (Instr.bCond (CondCode.NE) 0x0000000000000024#64) := by decide +kernel
theorem i680 : instrAt 680 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i684 : instrAt 684 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000020#64)) := by decide +kernel
theorem i688 : instrAt 688 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x15#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5)) := by decide +kernel
theorem i692 : instrAt 692 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i696 : instrAt 696 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i700 : instrAt 700 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i704 : instrAt 704 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i708 : instrAt 708 = some (Instr.b 0x00000000000000cc#64) := by decide +kernel
theorem i712 : instrAt 712 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) 0x002#12 false) := by decide +kernel
theorem i716 : instrAt 716 = some (Instr.bCond (CondCode.NE) 0x0000000000000054#64) := by decide +kernel
theorem i720 : instrAt 720 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000040#64)) := by decide +kernel
theorem i724 : instrAt 724 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000048#64)) := by decide +kernel
theorem i728 : instrAt 728 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x15#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i732 : instrAt 732 = some (Instr.bCond (CondCode.CS) 0x000000000000000c#64) := by decide +kernel
theorem i736 : instrAt 736 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0000#16 0) := by decide +kernel
theorem i740 : instrAt 740 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i744 : instrAt 744 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i748 : instrAt 748 = some (Instr.bCond (CondCode.CS) 0x0000000000000014#64) := by decide +kernel
theorem i752 : instrAt 752 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i756 : instrAt 756 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i760 : instrAt 760 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0x001#12 false) := by decide +kernel
theorem i764 : instrAt 764 = some (Instr.b 0xffffffffffffffec#64) := by decide +kernel
theorem i768 : instrAt 768 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000040#64)) := by decide +kernel
theorem i772 : instrAt 772 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000048#64)) := by decide +kernel
theorem i776 : instrAt 776 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i780 : instrAt 780 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i784 : instrAt 784 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0c#5) 0x0001#16 0) := by decide +kernel
theorem i788 : instrAt 788 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i792 : instrAt 792 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i796 : instrAt 796 = some (Instr.b 0x0000000000000074#64) := by decide +kernel
theorem i800 : instrAt 800 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i804 : instrAt 804 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x0d#5) 0x0000000000000010#64)) := by decide +kernel
theorem i808 : instrAt 808 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i812 : instrAt 812 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i816 : instrAt 816 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) 0x004#12 false) := by decide +kernel
theorem i820 : instrAt 820 = some (Instr.bCond (CondCode.EQ) 0x000000000000000c#64) := by decide +kernel
theorem i824 : instrAt 824 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i828 : instrAt 828 = some (Instr.b 0x000000000000002c#64) := by decide +kernel
theorem i832 : instrAt 832 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x0d#5) 0x0000000000000008#64)) := by decide +kernel
theorem i836 : instrAt 836 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0f#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i840 : instrAt 840 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0c#5) 0x0000000000000060#64) := by decide +kernel
theorem i844 : instrAt 844 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000018#64)) := by decide +kernel
theorem i848 : instrAt 848 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) 8 63) := by decide +kernel
theorem i852 : instrAt 852 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0e#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i856 : instrAt 856 = some (Instr.bCond (CondCode.EQ) 0x0000000000000010#64) := by decide +kernel
theorem i860 : instrAt 860 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0x020#12 false) := by decide +kernel
theorem i864 : instrAt 864 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 0x001#12 false) := by decide +kernel
theorem i868 : instrAt 868 = some (Instr.b 0xffffffffffffffe4#64) := by decide +kernel
theorem i872 : instrAt 872 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i876 : instrAt 876 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000008#64)) := by decide +kernel
theorem i880 : instrAt 880 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i884 : instrAt 884 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i888 : instrAt 888 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i892 : instrAt 892 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i896 : instrAt 896 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i900 : instrAt 900 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i904 : instrAt 904 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i908 : instrAt 908 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x01#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i912 : instrAt 912 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i916 : instrAt 916 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i920 : instrAt 920 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i924 : instrAt 924 = some (Instr.bl 0xfffffffffffffce4#64) := by decide +kernel
theorem i928 : instrAt 928 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i932 : instrAt 932 = some (Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i936 : instrAt 936 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001b#16 0) := by decide +kernel

end Ssz.ARM64.ssz_value_level
