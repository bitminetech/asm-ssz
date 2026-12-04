import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 7624 to 7832 (labels 36 to 70), each checked
by the kernel.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i7624 : instrAt 7624 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000070#64) := by decide +kernel
theorem i7628 : instrAt 7628 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7632 : instrAt 7632 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000068#64) := by decide +kernel
theorem i7636 : instrAt 7636 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0x001#12 false) := by decide +kernel
theorem i7640 : instrAt 7640 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i7644 : instrAt 7644 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7648 : instrAt 7648 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSRV) (Reg.gpr 0x0c#5) (Reg.gpr 0x18#5) (Reg.gpr 0x0c#5)) := by decide +kernel
theorem i7652 : instrAt 7652 = some (Arm64.Instr.logicalImm (RegWidth.W64) (LogicalOp.AND) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 0x0000000000000001#64) := by decide +kernel
theorem i7656 : instrAt 7656 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i7660 : instrAt 7660 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 1) := by decide +kernel
theorem i7664 : instrAt 7664 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i7668 : instrAt 7668 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) 0x001#12 false) := by decide +kernel
theorem i7672 : instrAt 7672 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i7676 : instrAt 7676 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0e#5) 0xffffffffffffffbc#64) := by decide +kernel
theorem i7680 : instrAt 7680 = some (Arm64.Instr.logicalImm (RegWidth.W64) (LogicalOp.EOR) (Reg.gpr 0x0f#5) (Reg.gpr 0x0d#5) 0x0000000000000001#64) := by decide +kernel
theorem i7684 : instrAt 7684 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7688 : instrAt 7688 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSLV) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i7692 : instrAt 7692 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0f#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i7696 : instrAt 7696 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i7700 : instrAt 7700 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7704 : instrAt 7704 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i7708 : instrAt 7708 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x04#5) (Reg.gpr 0x0c#5) 0x018#12 false) := by decide +kernel
theorem i7712 : instrAt 7712 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7716 : instrAt 7716 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7720 : instrAt 7720 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i7724 : instrAt 7724 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7728 : instrAt 7728 = some (Arm64.Instr.bl 0xfffffffffffff8f0#64) := by decide +kernel
theorem i7732 : instrAt 7732 = some (Arm64.Instr.b 0xffffffffffffff84#64) := by decide +kernel
theorem i7736 : instrAt 7736 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i7740 : instrAt 7740 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i7744 : instrAt 7744 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7748 : instrAt 7748 = some (Arm64.Instr.bCond (CondCode.LS) 0x0000000000000054#64) := by decide +kernel
theorem i7752 : instrAt 7752 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7756 : instrAt 7756 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x00000000000000a8#64) := by decide +kernel
theorem i7760 : instrAt 7760 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i7764 : instrAt 7764 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7768 : instrAt 7768 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7772 : instrAt 7772 = some (Arm64.Instr.bCond (CondCode.CS) 0x00000000000000a0#64) := by decide +kernel
theorem i7776 : instrAt 7776 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i7780 : instrAt 7780 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x1c#5) 0x008#12 false) := by decide +kernel
theorem i7784 : instrAt 7784 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7788 : instrAt 7788 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7792 : instrAt 7792 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x090#12 false) := by decide +kernel
theorem i7796 : instrAt 7796 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7800 : instrAt 7800 = some (Arm64.Instr.bl 0xfffffffffffff608#64) := by decide +kernel
theorem i7804 : instrAt 7804 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x14#5) (Reg.gpr 0x1c#5) 0x008#12 false) := by decide +kernel
theorem i7808 : instrAt 7808 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x14#5) 0x060#12 false) := by decide +kernel
theorem i7812 : instrAt 7812 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7816 : instrAt 7816 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0x068#12 false) := by decide +kernel
theorem i7820 : instrAt 7820 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7824 : instrAt 7824 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1c#5) (Reg.xzr) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7828 : instrAt 7828 = some (Arm64.Instr.b 0xfffffffffffffe90#64) := by decide +kernel
theorem i7832 : instrAt 7832 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel

end Ssz.ARM64.ssz_build_proof
