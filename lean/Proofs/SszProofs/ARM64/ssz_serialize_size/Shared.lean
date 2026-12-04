import SszProofs.ARM64.ssz_serialize_size.Facts

/-!
The words that `ssz_serialize_size` (`o0 = 928`) and `ssz_serialize` (`o0 = 1184`) share,
from the end of ENTER (`o0 + 28`) to the first BL (`o0 + 200`), at offset `o0 + k`. Three
words differ in their immediate only: the B.CC to label 80 (`bcO`), the ADR of the zero
table (`adO`) and the BL (`blO`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

/-- The entry offset of one of the two functions. -/
abbrev Off (o0 : Nat) : Prop := o0 = 928 ∨ o0 = 1184

def bcO (o0 : Nat) : BitVec 64 := if o0 = 928 then 0x0000000000000098#64 else 0x00000000000000d0#64
def adO (o0 : Nat) : BitVec 64 := if o0 = 928 then 0x0000000000001c60#64 else 0x0000000000001b60#64
def blO (o0 : Nat) : BitVec 64 := if o0 = 928 then 0xfffffffffffffb98#64 else 0xfffffffffffffa98#64

/-- Label 80 (MOV X0, #1, BUFFER_TOO_SMALL). -/
def smO (o0 : Nat) : Nat := if o0 = 928 then 224 else 280

variable {o0 : Nat}

theorem c28 (h : Off o0) : instrAt (o0 + 28) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i956
  · exact i1212

theorem c32 (h : Off o0) : instrAt (o0 + 32) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i960
  · exact i1216

theorem c36 (h : Off o0) : instrAt (o0 + 36) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i964
  · exact i1220

theorem c40 (h : Off o0) : instrAt (o0 + 40) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i968
  · exact i1224

theorem c44 (h : Off o0) : instrAt (o0 + 44) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i972
  · exact i1228

theorem c48 (h : Off o0) : instrAt (o0 + 48) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000028#64)) := by
  rcases h with rfl | rfl
  · exact i976
  · exact i1232

theorem c52 (h : Off o0) : instrAt (o0 + 52) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x14#5) 0x0048#16 0) := by
  rcases h with rfl | rfl
  · exact i980
  · exact i1236

theorem c56 (h : Off o0) : instrAt (o0 + 56) = some (Arm64.Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x14#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x14#5) (Reg.gpr 0x09#5)) := by
  rcases h with rfl | rfl
  · exact i984
  · exact i1240

theorem c60 (h : Off o0) : instrAt (o0 + 60) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by
  rcases h with rfl | rfl
  · exact i988
  · exact i1244

theorem c64 (h : Off o0) : instrAt (o0 + 64) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000040#64)) := by
  rcases h with rfl | rfl
  · exact i992
  · exact i1248

theorem c68 (h : Off o0) : instrAt (o0 + 68) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i996
  · exact i1252

theorem c72 (h : Off o0) : instrAt (o0 + 72) = some (Arm64.Instr.bCond (CondCode.CC) (bcO o0)) := by
  rcases h with rfl | rfl
  · exact i1000
  · exact i1256

theorem c76 (h : Off o0) : instrAt (o0 + 76) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x17#5) 0x060#12 false) := by
  rcases h with rfl | rfl
  · exact i1004
  · exact i1260

theorem c80 (h : Off o0) : instrAt (o0 + 80) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i1008
  · exact i1264

theorem c84 (h : Off o0) : instrAt (o0 + 84) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i1012
  · exact i1268

theorem c88 (h : Off o0) : instrAt (o0 + 88) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by
  rcases h with rfl | rfl
  · exact i1016
  · exact i1272

theorem c92 (h : Off o0) : instrAt (o0 + 92) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000018#64)) := by
  rcases h with rfl | rfl
  · exact i1020
  · exact i1276

theorem c96 (h : Off o0) : instrAt (o0 + 96) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i1024
  · exact i1280

theorem c100 (h : Off o0) : instrAt (o0 + 100) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i1028
  · exact i1284

theorem c104 (h : Off o0) : instrAt (o0 + 104) = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by
  rcases h with rfl | rfl
  · exact i1032
  · exact i1288

theorem c108 (h : Off o0) : instrAt (o0 + 108) = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by
  rcases h with rfl | rfl
  · exact i1036
  · exact i1292

theorem c112 (h : Off o0) : instrAt (o0 + 112) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x17#5) 0x008#12 false) := by
  rcases h with rfl | rfl
  · exact i1040
  · exact i1296

theorem c116 (h : Off o0) : instrAt (o0 + 116) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000020#64)) := by
  rcases h with rfl | rfl
  · exact i1044
  · exact i1300

theorem c120 (h : Off o0) : instrAt (o0 + 120) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0058#16 0) := by
  rcases h with rfl | rfl
  · exact i1048
  · exact i1304

theorem c124 (h : Off o0) : instrAt (o0 + 124) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by
  rcases h with rfl | rfl
  · exact i1052
  · exact i1308

theorem c128 (h : Off o0) : instrAt (o0 + 128) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0018#16 0) := by
  rcases h with rfl | rfl
  · exact i1056
  · exact i1312

theorem c132 (h : Off o0) : instrAt (o0 + 132) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i1060
  · exact i1316

theorem c136 (h : Off o0) : instrAt (o0 + 136) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0040#16 0) := by
  rcases h with rfl | rfl
  · exact i1064
  · exact i1320

theorem c140 (h : Off o0) : instrAt (o0 + 140) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by
  rcases h with rfl | rfl
  · exact i1068
  · exact i1324

theorem c144 (h : Off o0) : instrAt (o0 + 144) = some (Arm64.Instr.adr false (Reg.gpr 0x09#5) (adO o0)) := by
  rcases h with rfl | rfl
  · exact i1072
  · exact i1328

theorem c148 (h : Off o0) : instrAt (o0 + 148) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by
  rcases h with rfl | rfl
  · exact i1076
  · exact i1332

theorem c152 (h : Off o0) : instrAt (o0 + 152) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by
  rcases h with rfl | rfl
  · exact i1080
  · exact i1336

theorem c156 (h : Off o0) : instrAt (o0 + 156) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by
  rcases h with rfl | rfl
  · exact i1084
  · exact i1340

theorem c160 (h : Off o0) : instrAt (o0 + 160) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by
  rcases h with rfl | rfl
  · exact i1088
  · exact i1344

theorem c164 (h : Off o0) : instrAt (o0 + 164) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) 0x000#12 false) := by
  rcases h with rfl | rfl
  · exact i1092
  · exact i1348

theorem c168 (h : Off o0) : instrAt (o0 + 168) = some (Arm64.Instr.condSelect (RegWidth.W64) (CondSelectOp.CSINC) (Reg.gpr 0x0b#5) (Reg.xzr) (Reg.xzr) (CondCode.NE)) := by
  rcases h with rfl | rfl
  · exact i1096
  · exact i1352

theorem c172 (h : Off o0) : instrAt (o0 + 172) = some (Arm64.Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 63 62) := by
  rcases h with rfl | rfl
  · exact i1100
  · exact i1356

theorem c176 (h : Off o0) : instrAt (o0 + 176) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by
  rcases h with rfl | rfl
  · exact i1104
  · exact i1360

theorem c180 (h : Off o0) : instrAt (o0 + 180) = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by
  rcases h with rfl | rfl
  · exact i1108
  · exact i1364

theorem c184 (h : Off o0) : instrAt (o0 + 184) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i1112
  · exact i1368

theorem c188 (h : Off o0) : instrAt (o0 + 188) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i1116
  · exact i1372

theorem c192 (h : Off o0) : instrAt (o0 + 192) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by
  rcases h with rfl | rfl
  · exact i1120
  · exact i1376

theorem c196 (h : Off o0) : instrAt (o0 + 196) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.sp) 0x080#12 false) := by
  rcases h with rfl | rfl
  · exact i1124
  · exact i1380

theorem c200 (h : Off o0) : instrAt (o0 + 200) = some (Arm64.Instr.bl (blO o0)) := by
  rcases h with rfl | rfl
  · exact i1128
  · exact i1384

end Ssz.ARM64.ssz_serialize_size
