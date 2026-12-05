import SszProofs.ARM64.ssz_get_generalized_index.Step

/-!
The decoded words of `ssz_get_generalized_index` (offset 2000, 484 bytes in
.text), by kernel computation: one `Code` fact per instruction.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem c2000 : Code 2000 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2004 : Code 2004 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2008 : Code 2008 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000018#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2012 : Code 2012 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2016 : Code 2016 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000028#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2020 : Code 2020 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2024 : Code 2024 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2028 : Code 2028 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2032 : Code 2032 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2036 : Code 2036 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2040 : Code 2040 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0e#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2044 : Code 2044 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2048 : Code 2048 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2052 : Code 2052 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2056 : Code 2056 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2060 : Code 2060 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000168#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2064 : Code 2064 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ExtendType.UXTX) 3)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2068 : Code 2068 (Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x03#5) 0x0000000000000170#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2072 : Code 2072 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2076 : Code 2076 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x002#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2080 : Code 2080 (Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000164#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2084 : Code 2084 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2088 : Code 2088 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000038#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2092 : Code 2092 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2096 : Code 2096 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2100 : Code 2100 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2104 : Code 2104 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2108 : Code 2108 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x008#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2112 : Code 2112 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000014c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2116 : Code 2116 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0e#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2120 : Code 2120 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2124 : Code 2124 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000148#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2128 : Code 2128 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSR) 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2132 : Code 2132 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 63 62) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2136 : Code 2136 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2140 : Code 2140 (Arm64.Instr.b 0x0000000000000118#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2144 : Code 2144 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x06#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000038#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2148 : Code 2148 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2152 : Code 2152 (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.CC)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2156 : Code 2156 (Arm64.Instr.dataProc1 (Arm64.RegWidth.W64) (Arm64.DataProc1Op.CLZ) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2160 : Code 2160 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0040#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2164 : Code 2164 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2168 : Code 2168 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2172 : Code 2172 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x009#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2176 : Code 2176 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000002c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2180 : Code 2180 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2184 : Code 2184 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000114#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2188 : Code 2188 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2192 : Code 2192 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2196 : Code 2196 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2200 : Code 2200 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 5) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2204 : Code 2204 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2208 : Code 2208 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2212 : Code 2212 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2216 : Code 2216 (Arm64.Instr.b 0x000000000000007c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2220 : Code 2220 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2224 : Code 2224 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x00000000000000f4#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2228 : Code 2228 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x003#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2232 : Code 2232 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2236 : Code 2236 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2240 : Code 2240 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2244 : Code 2244 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) 5 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2248 : Code 2248 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2252 : Code 2252 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2256 : Code 2256 (Arm64.Instr.b 0x0000000000000054#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2260 : Code 2260 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x005#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2264 : Code 2264 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2268 : Code 2268 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2272 : Code 2272 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2276 : Code 2276 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) 8 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2280 : Code 2280 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2284 : Code 2284 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2288 : Code 2288 (Arm64.Instr.b 0x0000000000000034#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2292 : Code 2292 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2296 : Code 2296 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2300 : Code 2300 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2304 : Code 2304 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2308 : Code 2308 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0020#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2312 : Code 2312 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x11#5) 0x002#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2316 : Code 2316 (Arm64.Instr.bCond (Arm64.CondCode.HI) 0x0000000000000008#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2320 : Code 2320 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000018#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2324 : Code 2324 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2328 : Code 2328 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMULH) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2332 : Code 2332 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 5 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2336 : Code 2336 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 59) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2340 : Code 2340 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x008#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2344 : Code 2344 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2348 : Code 2348 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2352 : Code 2352 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2356 : Code 2356 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2360 : Code 2360 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2364 : Code 2364 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSR) 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2368 : Code 2368 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 63 62) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2372 : Code 2372 (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x06#5) 0x0000000000000024#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2376 : Code 2376 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0040#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2380 : Code 2380 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2384 : Code 2384 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x07#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2388 : Code 2388 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x11#5) 0x000#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2392 : Code 2392 (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSINC) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.CondCode.EQ)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2396 : Code 2396 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2400 : Code 2400 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x06#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2404 : Code 2404 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2408 : Code 2408 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2412 : Code 2412 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2416 : Code 2416 (Arm64.Instr.b 0xfffffffffffffe98#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2420 : Code 2420 (Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x01#5) 0x0000000000000038#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2424 : Code 2424 (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2428 : Code 2428 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2432 : Code 2432 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2436 : Code 2436 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0012#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2440 : Code 2440 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2444 : Code 2444 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0013#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2448 : Code 2448 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2452 : Code 2452 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0014#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2456 : Code 2456 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2460 : Code 2460 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0015#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2464 : Code 2464 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2468 : Code 2468 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0016#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2472 : Code 2472 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2476 : Code 2476 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0017#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2480 : Code 2480 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

end Ssz.ARM64.ssz_get_generalized_index
