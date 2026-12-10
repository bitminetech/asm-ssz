import SszModels.ARM64.Decode

/-!
The decoded words of `ssz_encode_value` (text offset 4880, 976 bytes; the RET at
5852), one fact per word, by kernel computation. No word is a relocation: its
four BLs are local calls of itself. The proofs of the other files use the absolute
text offset (4880 plus the offset in the function).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

/-- Every word of the function is a plain word. -/
theorem plain_words : ∀ k, k < 244 → relocations.any (·.offset == 4880 + 4 * k) = false := by
  decide +kernel

theorem plain_at (o : Nat) (h1 : 4880 ≤ o) (h2 : o < 5856) (h4 : o % 4 = 0) :
    relocations.any (·.offset == o) = false := by
  have := plain_words ((o - 4880) / 4) (by omega)
  rwa [show 4880 + 4 * ((o - 4880) / 4) = o by omega] at this

theorem i4880 : instrAt 4880 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff70#64)) := by decide +kernel
theorem i4884 : instrAt 4884 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i4888 : instrAt 4888 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i4892 : instrAt 4892 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i4896 : instrAt 4896 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i4900 : instrAt 4900 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i4904 : instrAt 4904 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i4908 : instrAt 4908 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4912 : instrAt 4912 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x14#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4916 : instrAt 4916 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4920 : instrAt 4920 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4924 : instrAt 4924 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i4928 : instrAt 4928 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4932 : instrAt 4932 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x17#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000008#64)) := by decide +kernel
theorem i4936 : instrAt 4936 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4940 : instrAt 4940 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4944 : instrAt 4944 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000018#64) := by decide +kernel
theorem i4948 : instrAt 4948 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i4952 : instrAt 4952 = some (Instr.bCond (CondCode.EQ) 0x0000000000000164#64) := by decide +kernel
theorem i4956 : instrAt 4956 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4960 : instrAt 4960 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x16#5) (Reg.gpr 0x16#5) 0x008#12 false) := by decide +kernel
theorem i4964 : instrAt 4964 = some (Instr.b 0x000000000000006c#64) := by decide +kernel
theorem i4968 : instrAt 4968 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i4972 : instrAt 4972 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000064#64) := by decide +kernel
theorem i4976 : instrAt 4976 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i4980 : instrAt 4980 = some (Instr.bCond (CondCode.EQ) 0x0000000000000148#64) := by decide +kernel
theorem i4984 : instrAt 4984 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x007#12 false) := by decide +kernel
theorem i4988 : instrAt 4988 = some (Instr.bCond (CondCode.EQ) 0x0000000000000038#64) := by decide +kernel
theorem i4992 : instrAt 4992 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4996 : instrAt 4996 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5000 : instrAt 5000 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5004 : instrAt 5004 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5008 : instrAt 5008 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5012 : instrAt 5012 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5016 : instrAt 5016 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i5020 : instrAt 5020 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i5024 : instrAt 5024 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5028 : instrAt 5028 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5032 : instrAt 5032 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i5036 : instrAt 5036 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i5040 : instrAt 5040 = some (Instr.b 0x0000000000000300#64) := by decide +kernel
theorem i5044 : instrAt 5044 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5048 : instrAt 5048 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5052 : instrAt 5052 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i5056 : instrAt 5056 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x19#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i5060 : instrAt 5060 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5064 : instrAt 5064 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1b#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5068 : instrAt 5068 = some (Instr.b 0x00000000000001f4#64) := by decide +kernel
theorem i5072 : instrAt 5072 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5076 : instrAt 5076 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x17#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5080 : instrAt 5080 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5084 : instrAt 5084 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i5088 : instrAt 5088 = some (Instr.bCond (CondCode.NE) 0x000000000000000c#64) := by decide +kernel
theorem i5092 : instrAt 5092 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5096 : instrAt 5096 = some (Instr.b 0x00000000000000d4#64) := by decide +kernel
theorem i5100 : instrAt 5100 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x004#12 false) := by decide +kernel
theorem i5104 : instrAt 5104 = some (Instr.bCond (CondCode.NE) 0x0000000000000038#64) := by decide +kernel
theorem i5108 : instrAt 5108 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5112 : instrAt 5112 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5116 : instrAt 5116 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5120 : instrAt 5120 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5124 : instrAt 5124 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5128 : instrAt 5128 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5132 : instrAt 5132 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i5136 : instrAt 5136 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i5140 : instrAt 5140 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5144 : instrAt 5144 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5148 : instrAt 5148 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i5152 : instrAt 5152 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i5156 : instrAt 5156 = some (Instr.b 0x000000000000028c#64) := by decide +kernel
theorem i5160 : instrAt 5160 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x006#12 false) := by decide +kernel
theorem i5164 : instrAt 5164 = some (Instr.bCond (CondCode.NE) 0x000000000000007c#64) := by decide +kernel
theorem i5168 : instrAt 5168 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) 0x007#12 false) := by decide +kernel
theorem i5172 : instrAt 5172 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 3 63) := by decide +kernel
theorem i5176 : instrAt 5176 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5180 : instrAt 5180 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5184 : instrAt 5184 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5188 : instrAt 5188 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5192 : instrAt 5192 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5196 : instrAt 5196 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i5200 : instrAt 5200 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i5204 : instrAt 5204 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5208 : instrAt 5208 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5212 : instrAt 5212 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i5216 : instrAt 5216 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i5220 : instrAt 5220 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5224 : instrAt 5224 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5228 : instrAt 5228 = some (Instr.logicalImm (RegWidth.W64) (LogicalOp.ANDS) (Reg.gpr 0x0a#5) (Reg.gpr 0x1a#5) 0x0000000000000007#64) := by decide +kernel
theorem i5232 : instrAt 5232 = some (Instr.bCond (CondCode.NE) 0x000000000000001c#64) := by decide +kernel
theorem i5236 : instrAt 5236 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x09#5) 0x001#12 false) := by decide +kernel
theorem i5240 : instrAt 5240 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5244 : instrAt 5244 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000234#64) := by decide +kernel
theorem i5248 : instrAt 5248 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x0c#5) 0x0001#16 0) := by decide +kernel
theorem i5252 : instrAt 5252 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5256 : instrAt 5256 = some (Instr.b 0x0000000000000228#64) := by decide +kernel
theorem i5260 : instrAt 5260 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000224#64) := by decide +kernel
theorem i5264 : instrAt 5264 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.UnscaledOffset (Reg.gpr 0x09#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i5268 : instrAt 5268 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x0d#5) 0x0001#16 0) := by decide +kernel
theorem i5272 : instrAt 5272 = some (Instr.dataProc2 (RegWidth.W32) (DataProc2Op.LSLV) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x0a#5)) := by decide +kernel
theorem i5276 : instrAt 5276 = some (Instr.logicalShift (RegWidth.W32) (LogicalOp.ORR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5280 : instrAt 5280 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.UnscaledOffset (Reg.gpr 0x09#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i5284 : instrAt 5284 = some (Instr.b 0x000000000000020c#64) := by decide +kernel
theorem i5288 : instrAt 5288 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5292 : instrAt 5292 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5296 : instrAt 5296 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i5300 : instrAt 5300 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x19#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i5304 : instrAt 5304 = some (Instr.b 0x0000000000000108#64) := by decide +kernel
theorem i5308 : instrAt 5308 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5312 : instrAt 5312 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5316 : instrAt 5316 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x19#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i5320 : instrAt 5320 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5324 : instrAt 5324 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5328 : instrAt 5328 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1c#5) 0x0000#16 0) := by decide +kernel
theorem i5332 : instrAt 5332 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1c#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5336 : instrAt 5336 = some (Instr.bCond (CondCode.CS) 0x0000000000000068#64) := by decide +kernel
theorem i5340 : instrAt 5340 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x19#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i5344 : instrAt 5344 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000018#64)) := by decide +kernel
theorem i5348 : instrAt 5348 = some (Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x0000000000000014#64) := by decide +kernel
theorem i5352 : instrAt 5352 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5356 : instrAt 5356 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0x004#12 false) := by decide +kernel
theorem i5360 : instrAt 5360 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5364 : instrAt 5364 = some (Instr.b 0x0000000000000044#64) := by decide +kernel
theorem i5368 : instrAt 5368 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5372 : instrAt 5372 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5376 : instrAt 5376 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5380 : instrAt 5380 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5384 : instrAt 5384 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i5388 : instrAt 5388 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i5392 : instrAt 5392 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i5396 : instrAt 5396 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i5400 : instrAt 5400 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i5404 : instrAt 5404 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i5408 : instrAt 5408 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5412 : instrAt 5412 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5416 : instrAt 5416 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i5420 : instrAt 5420 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5424 : instrAt 5424 = some (Instr.bl 0xfffffffffffffde0#64) := by decide +kernel
theorem i5428 : instrAt 5428 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000188#64) := by decide +kernel
theorem i5432 : instrAt 5432 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) 0x001#12 false) := by decide +kernel
theorem i5436 : instrAt 5436 = some (Instr.b 0xffffffffffffff98#64) := by decide +kernel
theorem i5440 : instrAt 5440 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1c#5) 0x0000#16 0) := by decide +kernel
theorem i5444 : instrAt 5444 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1c#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5448 : instrAt 5448 = some (Instr.bCond (CondCode.CS) 0x0000000000000168#64) := by decide +kernel
theorem i5452 : instrAt 5452 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x19#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i5456 : instrAt 5456 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000018#64)) := by decide +kernel
theorem i5460 : instrAt 5460 = some (Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x0000000000000064#64) := by decide +kernel
theorem i5464 : instrAt 5464 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5468 : instrAt 5468 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5472 : instrAt 5472 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) 32 63) := by decide +kernel
theorem i5476 : instrAt 5476 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0d#5) 0x0000000000000154#64) := by decide +kernel
theorem i5480 : instrAt 5480 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5484 : instrAt 5484 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x000000000000000c#64) := by decide +kernel
theorem i5488 : instrAt 5488 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5492 : instrAt 5492 = some (Instr.str (MemWidth.W32) (Reg.gpr 0x0c#5) (AddrMode.RegOffset (Reg.gpr 0x1b#5) (Reg.gpr 0x0d#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i5496 : instrAt 5496 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000008#64)) := by decide +kernel
theorem i5500 : instrAt 5500 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5504 : instrAt 5504 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5508 : instrAt 5508 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5512 : instrAt 5512 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i5516 : instrAt 5516 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i5520 : instrAt 5520 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i5524 : instrAt 5524 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i5528 : instrAt 5528 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i5532 : instrAt 5532 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i5536 : instrAt 5536 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5540 : instrAt 5540 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5544 : instrAt 5544 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i5548 : instrAt 5548 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5552 : instrAt 5552 = some (Instr.bl 0xfffffffffffffd60#64) := by decide +kernel
theorem i5556 : instrAt 5556 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000108#64) := by decide +kernel
theorem i5560 : instrAt 5560 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) 0x001#12 false) := by decide +kernel
theorem i5564 : instrAt 5564 = some (Instr.b 0xffffffffffffff88#64) := by decide +kernel
theorem i5568 : instrAt 5568 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000018#64)) := by decide +kernel
theorem i5572 : instrAt 5572 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000080#64) := by decide +kernel
theorem i5576 : instrAt 5576 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5580 : instrAt 5580 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0b#5) 0x002#12 false) := by decide +kernel
theorem i5584 : instrAt 5584 = some (Instr.bCond (CondCode.HI) 0x0000000000000038#64) := by decide +kernel
theorem i5588 : instrAt 5588 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x0a#5) (Reg.xzr)) := by decide +kernel
theorem i5592 : instrAt 5592 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5596 : instrAt 5596 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5600 : instrAt 5600 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5604 : instrAt 5604 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5608 : instrAt 5608 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5612 : instrAt 5612 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i5616 : instrAt 5616 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i5620 : instrAt 5620 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5624 : instrAt 5624 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i5628 : instrAt 5628 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i5632 : instrAt 5632 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i5636 : instrAt 5636 = some (Instr.b 0x00000000000000ac#64) := by decide +kernel
theorem i5640 : instrAt 5640 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x1a#5) 0x00000000000000a8#64) := by decide +kernel
theorem i5644 : instrAt 5644 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i5648 : instrAt 5648 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i5652 : instrAt 5652 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i5656 : instrAt 5656 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i5660 : instrAt 5660 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5664 : instrAt 5664 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5668 : instrAt 5668 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i5672 : instrAt 5672 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5676 : instrAt 5676 = some (Instr.bl 0xfffffffffffffce4#64) := by decide +kernel
theorem i5680 : instrAt 5680 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x000000000000008c#64) := by decide +kernel
theorem i5684 : instrAt 5684 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000020#64)) := by decide +kernel
theorem i5688 : instrAt 5688 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5692 : instrAt 5692 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) 0x001#12 false) := by decide +kernel
theorem i5696 : instrAt 5696 = some (Instr.b 0xffffffffffffffc8#64) := by decide +kernel
theorem i5700 : instrAt 5700 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5704 : instrAt 5704 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 2) := by decide +kernel
theorem i5708 : instrAt 5708 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5712 : instrAt 5712 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x18#5) 0x0000#16 0) := by decide +kernel
theorem i5716 : instrAt 5716 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5720 : instrAt 5720 = some (Instr.bCond (CondCode.CS) 0x0000000000000058#64) := by decide +kernel
theorem i5724 : instrAt 5724 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5728 : instrAt 5728 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5732 : instrAt 5732 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) 32 63) := by decide +kernel
theorem i5736 : instrAt 5736 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0d#5) 0x0000000000000050#64) := by decide +kernel
theorem i5740 : instrAt 5740 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i5744 : instrAt 5744 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000008#64) := by decide +kernel
theorem i5748 : instrAt 5748 = some (Instr.str (MemWidth.W32) (Reg.gpr 0x0c#5) (AddrMode.RegOffset (Reg.gpr 0x1c#5) (Reg.gpr 0x18#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i5752 : instrAt 5752 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i5756 : instrAt 5756 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i5760 : instrAt 5760 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0001#16 0) := by decide +kernel
theorem i5764 : instrAt 5764 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i5768 : instrAt 5768 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5772 : instrAt 5772 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5776 : instrAt 5776 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i5780 : instrAt 5780 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5784 : instrAt 5784 = some (Instr.bl 0xfffffffffffffc78#64) := by decide +kernel
theorem i5788 : instrAt 5788 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000020#64) := by decide +kernel
theorem i5792 : instrAt 5792 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5796 : instrAt 5796 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5800 : instrAt 5800 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x18#5) 0x001#12 false) := by decide +kernel
theorem i5804 : instrAt 5804 = some (Instr.b 0xffffffffffffffa8#64) := by decide +kernel
theorem i5808 : instrAt 5808 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i5812 : instrAt 5812 = some (Instr.b 0x0000000000000010#64) := by decide +kernel
theorem i5816 : instrAt 5816 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001f#16 0) := by decide +kernel
theorem i5820 : instrAt 5820 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i5824 : instrAt 5824 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i5828 : instrAt 5828 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i5832 : instrAt 5832 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i5836 : instrAt 5836 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i5840 : instrAt 5840 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i5844 : instrAt 5844 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i5848 : instrAt 5848 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i5852 : instrAt 5852 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

end Ssz.ARM64.ssz_encode_value
