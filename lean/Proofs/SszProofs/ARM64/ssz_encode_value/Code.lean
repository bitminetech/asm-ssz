import SszModels.ARM64.Decode

/-!
The decoded words of `ssz_encode_value` (text offset 0, 920 bytes; the RET at
916), one fact per word, by kernel computation. No word is a relocation: its
four BLs are local calls of itself.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

/-- Every word of the function is a plain word. -/
theorem plain_words : ∀ k, k < 230 → relocations.any (·.offset == 4 * k) = false := by
  decide +kernel

theorem plain_at (o : Nat) (h2 : o < 920) (h4 : o % 4 = 0) :
    relocations.any (·.offset == o) = false := by
  have := plain_words (o / 4) (by omega)
  rwa [show 4 * (o / 4) = o by omega] at this

theorem i0 : instrAt 0 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff70#64)) := by decide +kernel
theorem i4 : instrAt 4 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i8 : instrAt 8 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i12 : instrAt 12 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i16 : instrAt 16 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i20 : instrAt 20 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i24 : instrAt 24 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i28 : instrAt 28 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i32 : instrAt 32 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x14#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i36 : instrAt 36 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i40 : instrAt 40 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i44 : instrAt 44 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x17#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000008#64)) := by decide +kernel
theorem i48 : instrAt 48 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000010#64)) := by decide +kernel
theorem i52 : instrAt 52 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i56 : instrAt 56 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000018#64) := by decide +kernel
theorem i60 : instrAt 60 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i64 : instrAt 64 = some (Instr.bCond (CondCode.EQ) 0x0000000000000164#64) := by decide +kernel
theorem i68 : instrAt 68 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i72 : instrAt 72 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x16#5) (Reg.gpr 0x16#5) 0x008#12 false) := by decide +kernel
theorem i76 : instrAt 76 = some (Instr.b 0x000000000000006c#64) := by decide +kernel
theorem i80 : instrAt 80 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i84 : instrAt 84 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000064#64) := by decide +kernel
theorem i88 : instrAt 88 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i92 : instrAt 92 = some (Instr.bCond (CondCode.EQ) 0x0000000000000148#64) := by decide +kernel
theorem i96 : instrAt 96 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x007#12 false) := by decide +kernel
theorem i100 : instrAt 100 = some (Instr.bCond (CondCode.EQ) 0x0000000000000038#64) := by decide +kernel
theorem i104 : instrAt 104 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i108 : instrAt 108 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i112 : instrAt 112 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i116 : instrAt 116 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i120 : instrAt 120 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i124 : instrAt 124 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i128 : instrAt 128 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i132 : instrAt 132 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i136 : instrAt 136 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i140 : instrAt 140 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i144 : instrAt 144 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i148 : instrAt 148 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i152 : instrAt 152 = some (Instr.b 0x00000000000002e0#64) := by decide +kernel
theorem i156 : instrAt 156 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i160 : instrAt 160 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i164 : instrAt 164 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i168 : instrAt 168 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x19#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i172 : instrAt 172 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i176 : instrAt 176 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1b#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i180 : instrAt 180 = some (Instr.b 0x00000000000001e4#64) := by decide +kernel
theorem i184 : instrAt 184 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i188 : instrAt 188 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x17#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i192 : instrAt 192 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i196 : instrAt 196 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i200 : instrAt 200 = some (Instr.bCond (CondCode.NE) 0x000000000000000c#64) := by decide +kernel
theorem i204 : instrAt 204 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i208 : instrAt 208 = some (Instr.b 0x00000000000000d4#64) := by decide +kernel
theorem i212 : instrAt 212 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x004#12 false) := by decide +kernel
theorem i216 : instrAt 216 = some (Instr.bCond (CondCode.NE) 0x0000000000000038#64) := by decide +kernel
theorem i220 : instrAt 220 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i224 : instrAt 224 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i228 : instrAt 228 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i232 : instrAt 232 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i236 : instrAt 236 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i240 : instrAt 240 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i244 : instrAt 244 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i248 : instrAt 248 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i252 : instrAt 252 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i256 : instrAt 256 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i260 : instrAt 260 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i264 : instrAt 264 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i268 : instrAt 268 = some (Instr.b 0x000000000000026c#64) := by decide +kernel
theorem i272 : instrAt 272 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x006#12 false) := by decide +kernel
theorem i276 : instrAt 276 = some (Instr.bCond (CondCode.NE) 0x000000000000007c#64) := by decide +kernel
theorem i280 : instrAt 280 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) 0x007#12 false) := by decide +kernel
theorem i284 : instrAt 284 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 3 63) := by decide +kernel
theorem i288 : instrAt 288 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i292 : instrAt 292 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i296 : instrAt 296 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i300 : instrAt 300 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i304 : instrAt 304 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i308 : instrAt 308 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i312 : instrAt 312 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i316 : instrAt 316 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i320 : instrAt 320 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i324 : instrAt 324 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i328 : instrAt 328 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i332 : instrAt 332 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i336 : instrAt 336 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i340 : instrAt 340 = some (Instr.logicalImm (RegWidth.W64) (LogicalOp.ANDS) (Reg.gpr 0x0a#5) (Reg.gpr 0x1a#5) 0x0000000000000007#64) := by decide +kernel
theorem i344 : instrAt 344 = some (Instr.bCond (CondCode.NE) 0x000000000000001c#64) := by decide +kernel
theorem i348 : instrAt 348 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x09#5) 0x001#12 false) := by decide +kernel
theorem i352 : instrAt 352 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i356 : instrAt 356 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000214#64) := by decide +kernel
theorem i360 : instrAt 360 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x0c#5) 0x0001#16 0) := by decide +kernel
theorem i364 : instrAt 364 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i368 : instrAt 368 = some (Instr.b 0x0000000000000208#64) := by decide +kernel
theorem i372 : instrAt 372 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000204#64) := by decide +kernel
theorem i376 : instrAt 376 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.UnscaledOffset (Reg.gpr 0x09#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i380 : instrAt 380 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x0d#5) 0x0001#16 0) := by decide +kernel
theorem i384 : instrAt 384 = some (Instr.dataProc2 (RegWidth.W32) (DataProc2Op.LSLV) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x0a#5)) := by decide +kernel
theorem i388 : instrAt 388 = some (Instr.logicalShift (RegWidth.W32) (LogicalOp.ORR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i392 : instrAt 392 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.UnscaledOffset (Reg.gpr 0x09#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i396 : instrAt 396 = some (Instr.b 0x00000000000001ec#64) := by decide +kernel
theorem i400 : instrAt 400 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i404 : instrAt 404 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i408 : instrAt 408 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i412 : instrAt 412 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x19#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i416 : instrAt 416 = some (Instr.b 0x00000000000000f8#64) := by decide +kernel
theorem i420 : instrAt 420 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i424 : instrAt 424 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i428 : instrAt 428 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x19#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i432 : instrAt 432 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i436 : instrAt 436 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i440 : instrAt 440 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1c#5) 0x0000#16 0) := by decide +kernel
theorem i444 : instrAt 444 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1c#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i448 : instrAt 448 = some (Instr.bCond (CondCode.CS) 0x0000000000000064#64) := by decide +kernel
theorem i452 : instrAt 452 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x19#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i456 : instrAt 456 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000018#64)) := by decide +kernel
theorem i460 : instrAt 460 = some (Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x0000000000000014#64) := by decide +kernel
theorem i464 : instrAt 464 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i468 : instrAt 468 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0x004#12 false) := by decide +kernel
theorem i472 : instrAt 472 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i476 : instrAt 476 = some (Instr.b 0x0000000000000040#64) := by decide +kernel
theorem i480 : instrAt 480 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000008#64)) := by decide +kernel
theorem i484 : instrAt 484 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i488 : instrAt 488 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i492 : instrAt 492 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i496 : instrAt 496 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i500 : instrAt 500 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i504 : instrAt 504 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i508 : instrAt 508 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i512 : instrAt 512 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i516 : instrAt 516 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i520 : instrAt 520 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i524 : instrAt 524 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i528 : instrAt 528 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i532 : instrAt 532 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i536 : instrAt 536 = some (Instr.bl 0xfffffffffffffde8#64) := by decide +kernel
theorem i540 : instrAt 540 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) 0x001#12 false) := by decide +kernel
theorem i544 : instrAt 544 = some (Instr.b 0xffffffffffffff9c#64) := by decide +kernel
theorem i548 : instrAt 548 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1c#5) 0x0000#16 0) := by decide +kernel
theorem i552 : instrAt 552 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1c#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i556 : instrAt 556 = some (Instr.bCond (CondCode.CS) 0x000000000000014c#64) := by decide +kernel
theorem i560 : instrAt 560 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x19#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i564 : instrAt 564 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000018#64)) := by decide +kernel
theorem i568 : instrAt 568 = some (Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x0000000000000058#64) := by decide +kernel
theorem i572 : instrAt 572 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i576 : instrAt 576 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000014#64) := by decide +kernel
theorem i580 : instrAt 580 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i584 : instrAt 584 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i588 : instrAt 588 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64)) := by decide +kernel
theorem i592 : instrAt 592 = some (Instr.str (MemWidth.W32) (Reg.gpr 0x0c#5) (AddrMode.RegOffset (Reg.gpr 0x1b#5) (Reg.gpr 0x0d#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i596 : instrAt 596 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000008#64)) := by decide +kernel
theorem i600 : instrAt 600 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i604 : instrAt 604 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i608 : instrAt 608 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i612 : instrAt 612 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i616 : instrAt 616 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i620 : instrAt 620 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i624 : instrAt 624 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i628 : instrAt 628 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i632 : instrAt 632 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i636 : instrAt 636 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i640 : instrAt 640 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i644 : instrAt 644 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i648 : instrAt 648 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i652 : instrAt 652 = some (Instr.bl 0xfffffffffffffd74#64) := by decide +kernel
theorem i656 : instrAt 656 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) 0x001#12 false) := by decide +kernel
theorem i660 : instrAt 660 = some (Instr.b 0xffffffffffffff94#64) := by decide +kernel
theorem i664 : instrAt 664 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000018#64)) := by decide +kernel
theorem i668 : instrAt 668 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x000000000000007c#64) := by decide +kernel
theorem i672 : instrAt 672 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000000#64)) := by decide +kernel
theorem i676 : instrAt 676 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0b#5) 0x002#12 false) := by decide +kernel
theorem i680 : instrAt 680 = some (Instr.bCond (CondCode.HI) 0x0000000000000038#64) := by decide +kernel
theorem i684 : instrAt 684 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x0a#5) (Reg.xzr)) := by decide +kernel
theorem i688 : instrAt 688 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i692 : instrAt 692 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i696 : instrAt 696 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i700 : instrAt 700 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i704 : instrAt 704 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i708 : instrAt 708 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i712 : instrAt 712 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i716 : instrAt 716 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i720 : instrAt 720 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i724 : instrAt 724 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i728 : instrAt 728 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i732 : instrAt 732 = some (Instr.b 0x000000000000009c#64) := by decide +kernel
theorem i736 : instrAt 736 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x1a#5) 0x0000000000000098#64) := by decide +kernel
theorem i740 : instrAt 740 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i744 : instrAt 744 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i748 : instrAt 748 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i752 : instrAt 752 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i756 : instrAt 756 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i760 : instrAt 760 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i764 : instrAt 764 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i768 : instrAt 768 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i772 : instrAt 772 = some (Instr.bl 0xfffffffffffffcfc#64) := by decide +kernel
theorem i776 : instrAt 776 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000020#64)) := by decide +kernel
theorem i780 : instrAt 780 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i784 : instrAt 784 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) 0x001#12 false) := by decide +kernel
theorem i788 : instrAt 788 = some (Instr.b 0xffffffffffffffcc#64) := by decide +kernel
theorem i792 : instrAt 792 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i796 : instrAt 796 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 2) := by decide +kernel
theorem i800 : instrAt 800 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i804 : instrAt 804 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x18#5) 0x0000#16 0) := by decide +kernel
theorem i808 : instrAt 808 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i812 : instrAt 812 = some (Instr.bCond (CondCode.CS) 0x000000000000004c#64) := by decide +kernel
theorem i816 : instrAt 816 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i820 : instrAt 820 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000010#64) := by decide +kernel
theorem i824 : instrAt 824 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i828 : instrAt 828 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i832 : instrAt 832 = some (Instr.str (MemWidth.W32) (Reg.gpr 0x0c#5) (AddrMode.RegOffset (Reg.gpr 0x1c#5) (Reg.gpr 0x18#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i836 : instrAt 836 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i840 : instrAt 840 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i844 : instrAt 844 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0001#16 0) := by decide +kernel
theorem i848 : instrAt 848 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i852 : instrAt 852 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i856 : instrAt 856 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i860 : instrAt 860 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i864 : instrAt 864 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i868 : instrAt 868 = some (Instr.bl 0xfffffffffffffc9c#64) := by decide +kernel
theorem i872 : instrAt 872 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i876 : instrAt 876 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i880 : instrAt 880 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x18#5) 0x001#12 false) := by decide +kernel
theorem i884 : instrAt 884 = some (Instr.b 0xffffffffffffffb4#64) := by decide +kernel
theorem i888 : instrAt 888 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i892 : instrAt 892 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i896 : instrAt 896 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i900 : instrAt 900 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i904 : instrAt 904 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i908 : instrAt 908 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i912 : instrAt 912 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i916 : instrAt 916 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

end Ssz.ARM64.ssz_encode_value
