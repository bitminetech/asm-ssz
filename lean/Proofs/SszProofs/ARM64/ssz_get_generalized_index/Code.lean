import SszProofs.ARM64.ssz_get_generalized_index.Step

/-!
The decoded words of `ssz_get_generalized_index` (offset 6704, 484 bytes in
.text), by kernel computation: one `Code` fact per instruction.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem c6704 : Code 6704 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6708 : Code 6708 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6712 : Code 6712 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000018#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6716 : Code 6716 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6720 : Code 6720 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000028#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6724 : Code 6724 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6728 : Code 6728 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6732 : Code 6732 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6736 : Code 6736 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6740 : Code 6740 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6744 : Code 6744 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0e#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6748 : Code 6748 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6752 : Code 6752 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6756 : Code 6756 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6760 : Code 6760 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6764 : Code 6764 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000168#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6768 : Code 6768 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ExtendType.UXTX) 3)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6772 : Code 6772 (Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x03#5) 0x0000000000000170#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6776 : Code 6776 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6780 : Code 6780 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x002#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6784 : Code 6784 (Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000164#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6788 : Code 6788 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6792 : Code 6792 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000038#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6796 : Code 6796 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6800 : Code 6800 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6804 : Code 6804 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6808 : Code 6808 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6812 : Code 6812 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x008#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6816 : Code 6816 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000014c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6820 : Code 6820 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0e#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6824 : Code 6824 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6828 : Code 6828 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000148#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6832 : Code 6832 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSR) 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6836 : Code 6836 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 63 62) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6840 : Code 6840 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6844 : Code 6844 (Arm64.Instr.b 0x0000000000000118#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6848 : Code 6848 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x06#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000038#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6852 : Code 6852 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6856 : Code 6856 (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.CC)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6860 : Code 6860 (Arm64.Instr.dataProc1 (Arm64.RegWidth.W64) (Arm64.DataProc1Op.CLZ) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6864 : Code 6864 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0040#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6868 : Code 6868 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6872 : Code 6872 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6876 : Code 6876 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x009#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6880 : Code 6880 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000002c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6884 : Code 6884 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6888 : Code 6888 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000114#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6892 : Code 6892 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6896 : Code 6896 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6900 : Code 6900 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6904 : Code 6904 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 5) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6908 : Code 6908 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6912 : Code 6912 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6916 : Code 6916 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6920 : Code 6920 (Arm64.Instr.b 0x000000000000007c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6924 : Code 6924 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6928 : Code 6928 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x00000000000000f4#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6932 : Code 6932 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x003#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6936 : Code 6936 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6940 : Code 6940 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6944 : Code 6944 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6948 : Code 6948 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) 5 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6952 : Code 6952 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6956 : Code 6956 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6960 : Code 6960 (Arm64.Instr.b 0x0000000000000054#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6964 : Code 6964 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x005#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6968 : Code 6968 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6972 : Code 6972 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6976 : Code 6976 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6980 : Code 6980 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) 8 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6984 : Code 6984 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6988 : Code 6988 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6992 : Code 6992 (Arm64.Instr.b 0x0000000000000034#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c6996 : Code 6996 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7000 : Code 7000 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7004 : Code 7004 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7008 : Code 7008 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7012 : Code 7012 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0020#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7016 : Code 7016 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x11#5) 0x002#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7020 : Code 7020 (Arm64.Instr.bCond (Arm64.CondCode.HI) 0x0000000000000008#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7024 : Code 7024 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000018#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7028 : Code 7028 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7032 : Code 7032 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMULH) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7036 : Code 7036 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 5 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7040 : Code 7040 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 59) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7044 : Code 7044 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x008#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7048 : Code 7048 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7052 : Code 7052 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7056 : Code 7056 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7060 : Code 7060 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7064 : Code 7064 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7068 : Code 7068 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSR) 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7072 : Code 7072 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 63 62) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7076 : Code 7076 (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x06#5) 0x0000000000000024#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7080 : Code 7080 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0040#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7084 : Code 7084 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7088 : Code 7088 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x07#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7092 : Code 7092 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x11#5) 0x000#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7096 : Code 7096 (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSINC) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.CondCode.EQ)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7100 : Code 7100 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7104 : Code 7104 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x06#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7108 : Code 7108 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7112 : Code 7112 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7116 : Code 7116 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7120 : Code 7120 (Arm64.Instr.b 0xfffffffffffffe98#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7124 : Code 7124 (Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x01#5) 0x0000000000000038#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7128 : Code 7128 (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7132 : Code 7132 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7136 : Code 7136 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7140 : Code 7140 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0012#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7144 : Code 7144 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7148 : Code 7148 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0013#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7152 : Code 7152 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7156 : Code 7156 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0014#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7160 : Code 7160 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7164 : Code 7164 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0015#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7168 : Code 7168 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7172 : Code 7172 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0016#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7176 : Code 7176 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7180 : Code 7180 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0017#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c7184 : Code 7184 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

end Ssz.ARM64.ssz_get_generalized_index
