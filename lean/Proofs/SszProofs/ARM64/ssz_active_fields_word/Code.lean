import SszProofs.ARM64.ssz_value_level.Code

/-!
The decoded words of `ssz_active_fields_word` (text offset 2160, 84 bytes), one
fact per word, by kernel computation. No word is a relocation
(`ssz_value_level.plain_at2`).
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i2160 : instrAt 2160 = some (Instr.stp (RegWidth.W64) (Reg.xzr) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2164 : instrAt 2164 = some (Instr.stp (RegWidth.W64) (Reg.xzr) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2168 : instrAt 2168 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2172 : instrAt 2172 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2176 : instrAt 2176 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i2180 : instrAt 2180 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2184 : instrAt 2184 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000034#64) := by decide +kernel
theorem i2188 : instrAt 2188 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000018#64)) := by decide +kernel
theorem i2192 : instrAt 2192 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 8 63) := by decide +kernel
theorem i2196 : instrAt 2196 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) 3 63) := by decide +kernel
theorem i2200 : instrAt 2200 = some (Instr.logicalImm (RegWidth.W64) (LogicalOp.AND) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0x0000000000000007#64) := by decide +kernel
theorem i2204 : instrAt 2204 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0d#5) 0x0001#16 0) := by decide +kernel
theorem i2208 : instrAt 2208 = some (Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSLV) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x0b#5)) := by decide +kernel
theorem i2212 : instrAt 2212 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0e#5) (AddrMode.RegOffset (Reg.gpr 0x02#5) (Reg.gpr 0x0c#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i2216 : instrAt 2216 = some (Instr.logicalShift (RegWidth.W32) (LogicalOp.ORR) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2220 : instrAt 2220 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0e#5) (AddrMode.RegOffset (Reg.gpr 0x02#5) (Reg.gpr 0x0c#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i2224 : instrAt 2224 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x020#12 false) := by decide +kernel
theorem i2228 : instrAt 2228 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0x001#12 false) := by decide +kernel
theorem i2232 : instrAt 2232 = some (Instr.b 0xffffffffffffffd0#64) := by decide +kernel
theorem i2236 : instrAt 2236 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i2240 : instrAt 2240 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

end Ssz.ARM64.ssz_active_fields_word
