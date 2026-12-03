import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_level_root` (text 5760 to 5912), each checked by the kernel.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i5760 : instrAt 5760 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff70#64)) := by decide +kernel
theorem i5764 : instrAt 5764 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i5768 : instrAt 5768 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i5772 : instrAt 5772 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i5776 : instrAt 5776 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i5780 : instrAt 5780 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i5784 : instrAt 5784 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i5788 : instrAt 5788 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5792 : instrAt 5792 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x14#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5796 : instrAt 5796 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5800 : instrAt 5800 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5804 : instrAt 5804 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i5808 : instrAt 5808 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000028#64)) := by decide +kernel
theorem i5812 : instrAt 5812 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i5816 : instrAt 5816 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5820 : instrAt 5820 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5824 : instrAt 5824 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i5828 : instrAt 5828 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5832 : instrAt 5832 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x04#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5836 : instrAt 5836 = some (Arm64.Instr.bl 0x0000000000000054#64) := by decide +kernel
theorem i5840 : instrAt 5840 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000030#64)) := by decide +kernel
theorem i5844 : instrAt 5844 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000028#64) := by decide +kernel
theorem i5848 : instrAt 5848 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000038#64)) := by decide +kernel
theorem i5852 : instrAt 5852 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i5856 : instrAt 5856 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i5860 : instrAt 5860 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.xzr) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i5864 : instrAt 5864 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5868 : instrAt 5868 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5872 : instrAt 5872 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x070#12 false) := by decide +kernel
theorem i5876 : instrAt 5876 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i5880 : instrAt 5880 = some (Arm64.Instr.bl 0xfffffffffffffb68#64) := by decide +kernel
theorem i5884 : instrAt 5884 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i5888 : instrAt 5888 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i5892 : instrAt 5892 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i5896 : instrAt 5896 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i5900 : instrAt 5900 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i5904 : instrAt 5904 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i5908 : instrAt 5908 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i5912 : instrAt 5912 = some (Arm64.Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

theorem enter_code : EnterCode 5760 144 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel
  i5 := by decide +kernel
  i6 := by decide +kernel

theorem leave_code : LeaveCode 5888 144 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel
  i5 := by decide +kernel
  i6 := by decide +kernel


end Ssz.ARM64.ssz_level_root
