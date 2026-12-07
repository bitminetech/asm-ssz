import SszProofs.ARM64.ssz_serialize_size.Facts

/-!
The words that `ssz_serialize_size` (`o0 = 4608`) and `ssz_serialize` (`o0 = 4880`) share,
from the end of ENTER (`o0 + 28`) to the first BL (`o0 + 200`), at offset `o0 + k`. Three
words differ in their immediate only: the B.CC to label 80 (`bcO`), the ADR of the zero
table (`adO`) and the BL (`blO`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

/-- The entry offset of one of the two functions. -/
abbrev Off (o0 : Nat) : Prop := o0 = 4608 ∨ o0 = 4880

def bcO (o0 : Nat) : BitVec 64 := if o0 = 4608 then 0x000000000000009c#64 else 0x00000000000000d4#64
def adO (o0 : Nat) : BitVec 64 := if o0 = 4608 then 0x0000000000000e40#64 else 0x0000000000000d30#64
def blO (o0 : Nat) : BitVec 64 := if o0 = 4608 then 0xfffffffffffffb68#64 else 0xfffffffffffffa58#64

/-- Label 80 (MOV X0, #1, BUFFER_TOO_SMALL). -/
def smO (o0 : Nat) : Nat := if o0 = 4608 then 228 else 284

variable {o0 : Nat}

theorem c28 (h : Off o0) : instrAt (o0 + 28) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i4636
  · exact i4908

theorem c32 (h : Off o0) : instrAt (o0 + 32) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i4640
  · exact i4912

theorem c36 (h : Off o0) : instrAt (o0 + 36) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i4644
  · exact i4916

theorem c40 (h : Off o0) : instrAt (o0 + 40) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i4648
  · exact i4920

theorem c44 (h : Off o0) : instrAt (o0 + 44) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i4652
  · exact i4924

theorem c48 (h : Off o0) : instrAt (o0 + 48) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000028#64)) := by
  rcases h with rfl | rfl
  · exact i4656
  · exact i4928

theorem c52 (h : Off o0) : instrAt (o0 + 52) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x14#5) 0x0048#16 0) := by
  rcases h with rfl | rfl
  · exact i4660
  · exact i4932

theorem c56 (h : Off o0) : instrAt (o0 + 56) = some (Arm64.Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x14#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x14#5) (Reg.gpr 0x09#5)) := by
  rcases h with rfl | rfl
  · exact i4664
  · exact i4936

theorem c60 (h : Off o0) : instrAt (o0 + 60) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by
  rcases h with rfl | rfl
  · exact i4668
  · exact i4940

theorem c64 (h : Off o0) : instrAt (o0 + 64) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000040#64)) := by
  rcases h with rfl | rfl
  · exact i4672
  · exact i4944

theorem c68 (h : Off o0) : instrAt (o0 + 68) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i4676
  · exact i4948

theorem c72 (h : Off o0) : instrAt (o0 + 72) = some (Arm64.Instr.bCond (CondCode.CC) (bcO o0)) := by
  rcases h with rfl | rfl
  · exact i4680
  · exact i4952

theorem c76 (h : Off o0) : instrAt (o0 + 76) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x17#5) 0x060#12 false) := by
  rcases h with rfl | rfl
  · exact i4684
  · exact i4956

theorem c80 (h : Off o0) : instrAt (o0 + 80) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i4688
  · exact i4960

theorem c84 (h : Off o0) : instrAt (o0 + 84) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i4692
  · exact i4964

theorem c88 (h : Off o0) : instrAt (o0 + 88) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by
  rcases h with rfl | rfl
  · exact i4696
  · exact i4968

theorem c92 (h : Off o0) : instrAt (o0 + 92) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000018#64)) := by
  rcases h with rfl | rfl
  · exact i4700
  · exact i4972

theorem c96 (h : Off o0) : instrAt (o0 + 96) = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i4704
  · exact i4976

theorem c100 (h : Off o0) : instrAt (o0 + 100) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i4708
  · exact i4980

theorem c104 (h : Off o0) : instrAt (o0 + 104) = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by
  rcases h with rfl | rfl
  · exact i4712
  · exact i4984

theorem c108 (h : Off o0) : instrAt (o0 + 108) = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by
  rcases h with rfl | rfl
  · exact i4716
  · exact i4988

theorem c112 (h : Off o0) : instrAt (o0 + 112) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x17#5) 0x008#12 false) := by
  rcases h with rfl | rfl
  · exact i4720
  · exact i4992

theorem c116 (h : Off o0) : instrAt (o0 + 116) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000020#64)) := by
  rcases h with rfl | rfl
  · exact i4724
  · exact i4996

theorem c120 (h : Off o0) : instrAt (o0 + 120) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0058#16 0) := by
  rcases h with rfl | rfl
  · exact i4728
  · exact i5000

theorem c124 (h : Off o0) : instrAt (o0 + 124) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by
  rcases h with rfl | rfl
  · exact i4732
  · exact i5004

theorem c128 (h : Off o0) : instrAt (o0 + 128) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0018#16 0) := by
  rcases h with rfl | rfl
  · exact i4736
  · exact i5008

theorem c132 (h : Off o0) : instrAt (o0 + 132) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000008#64)) := by
  rcases h with rfl | rfl
  · exact i4740
  · exact i5012

theorem c136 (h : Off o0) : instrAt (o0 + 136) = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0040#16 0) := by
  rcases h with rfl | rfl
  · exact i4744
  · exact i5016

theorem c140 (h : Off o0) : instrAt (o0 + 140) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by
  rcases h with rfl | rfl
  · exact i4748
  · exact i5020

theorem c144 (h : Off o0) : instrAt (o0 + 144) = some (Arm64.Instr.adr false (Reg.gpr 0x09#5) (adO o0)) := by
  rcases h with rfl | rfl
  · exact i4752
  · exact i5024

theorem c148 (h : Off o0) : instrAt (o0 + 148) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by
  rcases h with rfl | rfl
  · exact i4756
  · exact i5028

theorem c152 (h : Off o0) : instrAt (o0 + 152) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by
  rcases h with rfl | rfl
  · exact i4760
  · exact i5032

theorem c156 (h : Off o0) : instrAt (o0 + 156) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by
  rcases h with rfl | rfl
  · exact i4764
  · exact i5036

theorem c160 (h : Off o0) : instrAt (o0 + 160) = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by
  rcases h with rfl | rfl
  · exact i4768
  · exact i5040

theorem c164 (h : Off o0) : instrAt (o0 + 164) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) 0x000#12 false) := by
  rcases h with rfl | rfl
  · exact i4772
  · exact i5044

theorem c168 (h : Off o0) : instrAt (o0 + 168) = some (Arm64.Instr.condSelect (RegWidth.W64) (CondSelectOp.CSINC) (Reg.gpr 0x0b#5) (Reg.xzr) (Reg.xzr) (CondCode.NE)) := by
  rcases h with rfl | rfl
  · exact i4776
  · exact i5048

theorem c172 (h : Off o0) : instrAt (o0 + 172) = some (Arm64.Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 63 62) := by
  rcases h with rfl | rfl
  · exact i4780
  · exact i5052

theorem c176 (h : Off o0) : instrAt (o0 + 176) = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by
  rcases h with rfl | rfl
  · exact i4784
  · exact i5056

theorem c180 (h : Off o0) : instrAt (o0 + 180) = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by
  rcases h with rfl | rfl
  · exact i4788
  · exact i5060

theorem c184 (h : Off o0) : instrAt (o0 + 184) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i4792
  · exact i5064

theorem c188 (h : Off o0) : instrAt (o0 + 188) = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by
  rcases h with rfl | rfl
  · exact i4796
  · exact i5068

theorem c192 (h : Off o0) : instrAt (o0 + 192) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by
  rcases h with rfl | rfl
  · exact i4800
  · exact i5072

theorem c196 (h : Off o0) : instrAt (o0 + 196) = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.sp) 0x080#12 false) := by
  rcases h with rfl | rfl
  · exact i4804
  · exact i5076

theorem c200 (h : Off o0) : instrAt (o0 + 200) = some (Arm64.Instr.bl (blO o0)) := by
  rcases h with rfl | rfl
  · exact i4808
  · exact i5080

end Ssz.ARM64.ssz_serialize_size
