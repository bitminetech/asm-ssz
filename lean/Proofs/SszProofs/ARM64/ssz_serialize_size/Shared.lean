import SszProofs.ARM64.ssz_serialize_size.Facts

/-!
The words that `ssz_serialize_size` (`o0 = 5856`) and `ssz_serialize` (`o0 = 6128`) share,
from the end of ENTER (`o0 + 28`) to the first BL (`o0 + 200`), at offset `o0 + k`. Three
words differ in their immediate only: the B.CC to label 80 (`bcO`), the ADR of the zero
table (`adO`) and the BL (`blO`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

/-- The entry offset of one of the two functions. -/
abbrev Off (o0 : Nat) : Prop := o0 = 5856 ∨ o0 = 6128

def bcO (o0 : Nat) : BitVec 64 := if o0 = 5856 then 0x000000000000009c#64 else 0x00000000000000d4#64
def adO (o0 : Nat) : BitVec 64 := if o0 = 5856 then 0x0000000000000e40#64 else 0x0000000000000d30#64
def blO (o0 : Nat) : BitVec 64 := if o0 = 5856 then 0xfffffffffffffb68#64 else 0xfffffffffffffa58#64

/-- Label 80 (MOV X0, #1, BUFFER_TOO_SMALL). -/
def smO (o0 : Nat) : Nat := if o0 = 5856 then 228 else 284

variable {o0 : Nat}

theorem c28 (h : Off o0) : instrAt (o0 + 28) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i5884
  · exact i6156

theorem c32 (h : Off o0) : instrAt (o0 + 32) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i5888
  · exact i6160

theorem c36 (h : Off o0) : instrAt (o0 + 36) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i5892
  · exact i6164

theorem c40 (h : Off o0) : instrAt (o0 + 40) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i5896
  · exact i6168

theorem c44 (h : Off o0) : instrAt (o0 + 44) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i5900
  · exact i6172

theorem c48 (h : Off o0) : instrAt (o0 + 48) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000028#64)) := by
  rcases h with rfl | rfl
  · exact i5904
  · exact i6176

theorem c52 (h : Off o0) : instrAt (o0 + 52) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x14#5) 0x0048#16 0) := by
  rcases h with rfl | rfl
  · exact i5908
  · exact i6180

theorem c56 (h : Off o0) : instrAt (o0 + 56) = some (Arm64.Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x14#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x14#5) (Reg.gpr 0x09#5)) := by
  rcases h with rfl | rfl
  · exact i5912
  · exact i6184

theorem c60 (h : Off o0) : instrAt (o0 + 60) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by
  rcases h with rfl | rfl
  · exact i5916
  · exact i6188

theorem c64 (h : Off o0) : instrAt (o0 + 64) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000040#64)) := by
  rcases h with rfl | rfl
  · exact i5920
  · exact i6192

theorem c68 (h : Off o0) : instrAt (o0 + 68) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i5924
  · exact i6196

theorem c72 (h : Off o0) : instrAt (o0 + 72) = some (Arm64.Instr.bCond (CondCode.CC) (bcO o0)) := by
  rcases h with rfl | rfl
  · exact i5928
  · exact i6200

theorem c76 (h : Off o0) : instrAt (o0 + 76) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x17#5) 0x060#12 false) := by
  rcases h with rfl | rfl
  · exact i5932
  · exact i6204

theorem c80 (h : Off o0) : instrAt (o0 + 80) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i5936
  · exact i6208

theorem c84 (h : Off o0) : instrAt (o0 + 84) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i5940
  · exact i6212

theorem c88 (h : Off o0) : instrAt (o0 + 88) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by
  rcases h with rfl | rfl
  · exact i5944
  · exact i6216

theorem c92 (h : Off o0) : instrAt (o0 + 92) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000018#64)) := by
  rcases h with rfl | rfl
  · exact i5948
  · exact i6220

theorem c96 (h : Off o0) : instrAt (o0 + 96) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i5952
  · exact i6224

theorem c100 (h : Off o0) : instrAt (o0 + 100) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i5956
  · exact i6228

theorem c104 (h : Off o0) : instrAt (o0 + 104) = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by
  rcases h with rfl | rfl
  · exact i5960
  · exact i6232

theorem c108 (h : Off o0) : instrAt (o0 + 108) = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by
  rcases h with rfl | rfl
  · exact i5964
  · exact i6236

theorem c112 (h : Off o0) : instrAt (o0 + 112) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x17#5) 0x008#12 false) := by
  rcases h with rfl | rfl
  · exact i5968
  · exact i6240

theorem c116 (h : Off o0) : instrAt (o0 + 116) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000020#64)) := by
  rcases h with rfl | rfl
  · exact i5972
  · exact i6244

theorem c120 (h : Off o0) : instrAt (o0 + 120) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0058#16 0) := by
  rcases h with rfl | rfl
  · exact i5976
  · exact i6248

theorem c124 (h : Off o0) : instrAt (o0 + 124) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by
  rcases h with rfl | rfl
  · exact i5980
  · exact i6252

theorem c128 (h : Off o0) : instrAt (o0 + 128) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0018#16 0) := by
  rcases h with rfl | rfl
  · exact i5984
  · exact i6256

theorem c132 (h : Off o0) : instrAt (o0 + 132) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i5988
  · exact i6260

theorem c136 (h : Off o0) : instrAt (o0 + 136) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0040#16 0) := by
  rcases h with rfl | rfl
  · exact i5992
  · exact i6264

theorem c140 (h : Off o0) : instrAt (o0 + 140) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by
  rcases h with rfl | rfl
  · exact i5996
  · exact i6268

theorem c144 (h : Off o0) : instrAt (o0 + 144) = some (Arm64.Instr.adr false (Reg.gpr 0x09#5) (adO o0)) := by
  rcases h with rfl | rfl
  · exact i6000
  · exact i6272

theorem c148 (h : Off o0) : instrAt (o0 + 148) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by
  rcases h with rfl | rfl
  · exact i6004
  · exact i6276

theorem c152 (h : Off o0) : instrAt (o0 + 152) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by
  rcases h with rfl | rfl
  · exact i6008
  · exact i6280

theorem c156 (h : Off o0) : instrAt (o0 + 156) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by
  rcases h with rfl | rfl
  · exact i6012
  · exact i6284

theorem c160 (h : Off o0) : instrAt (o0 + 160) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by
  rcases h with rfl | rfl
  · exact i6016
  · exact i6288

theorem c164 (h : Off o0) : instrAt (o0 + 164) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) 0x000#12 false) := by
  rcases h with rfl | rfl
  · exact i6020
  · exact i6292

theorem c168 (h : Off o0) : instrAt (o0 + 168) = some (Arm64.Instr.condSelect (RegWidth.W64) (CondSelectOp.CSINC) (Reg.gpr 0x0b#5) (Reg.xzr) (Reg.xzr) (CondCode.NE)) := by
  rcases h with rfl | rfl
  · exact i6024
  · exact i6296

theorem c172 (h : Off o0) : instrAt (o0 + 172) = some (Arm64.Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 63 62) := by
  rcases h with rfl | rfl
  · exact i6028
  · exact i6300

theorem c176 (h : Off o0) : instrAt (o0 + 176) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by
  rcases h with rfl | rfl
  · exact i6032
  · exact i6304

theorem c180 (h : Off o0) : instrAt (o0 + 180) = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by
  rcases h with rfl | rfl
  · exact i6036
  · exact i6308

theorem c184 (h : Off o0) : instrAt (o0 + 184) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i6040
  · exact i6312

theorem c188 (h : Off o0) : instrAt (o0 + 188) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i6044
  · exact i6316

theorem c192 (h : Off o0) : instrAt (o0 + 192) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by
  rcases h with rfl | rfl
  · exact i6048
  · exact i6320

theorem c196 (h : Off o0) : instrAt (o0 + 196) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.sp) 0x080#12 false) := by
  rcases h with rfl | rfl
  · exact i6052
  · exact i6324

theorem c200 (h : Off o0) : instrAt (o0 + 200) = some (Arm64.Instr.bl (blO o0)) := by
  rcases h with rfl | rfl
  · exact i6056
  · exact i6328

end Ssz.ARM64.ssz_serialize_size
