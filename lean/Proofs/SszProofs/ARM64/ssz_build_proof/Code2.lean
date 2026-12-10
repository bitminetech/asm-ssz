import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 3660 to 3943, each checked by the kernel
(regenerated 2026-12-10 from the final fixed image (carry zero copy, saturating index adds); no word is a relocation).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

theorem i3660 : instrAt 3660 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1b#5) 0x001#12 false) := by decide +kernel
theorem i3664 : instrAt 3664 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3668 : instrAt 3668 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 5) := by decide +kernel
theorem i3672 : instrAt 3672 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x018#12 false) := by decide +kernel
theorem i3676 : instrAt 3676 = some (Arm64.Instr.tbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x0b#5) 0 0x000000000000003c#64) := by decide +kernel
theorem i3680 : instrAt 3680 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i3684 : instrAt 3684 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0d#5) 0x000000000000007c#64) := by decide +kernel
theorem i3688 : instrAt 3688 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0a#5) 0x001#12 false) := by decide +kernel
theorem i3692 : instrAt 3692 = some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000018#64) := by decide +kernel
theorem i3696 : instrAt 3696 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000038#64)) := by decide +kernel
theorem i3700 : instrAt 3700 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3704 : instrAt 3704 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0c#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3708 : instrAt 3708 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3712 : instrAt 3712 = some (Arm64.Instr.b 0x0000000000000060#64) := by decide +kernel
theorem i3716 : instrAt 3716 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3720 : instrAt 3720 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x01#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3724 : instrAt 3724 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3728 : instrAt 3728 = some (Arm64.Instr.bl 0xfffffffffffff9e0#64) := by decide +kernel
theorem i3732 : instrAt 3732 = some (Arm64.Instr.b 0x000000000000004c#64) := by decide +kernel
theorem i3736 : instrAt 3736 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x09#5) 0x00000000000002c8#64) := by decide +kernel
theorem i3740 : instrAt 3740 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i3744 : instrAt 3744 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0d#5) 0x000000000000026c#64) := by decide +kernel
theorem i3748 : instrAt 3748 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i3752 : instrAt 3752 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000028#64)) := by decide +kernel
theorem i3756 : instrAt 3756 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3760 : instrAt 3760 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3764 : instrAt 3764 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.sp) 0x080#12 false) := by decide +kernel
theorem i3768 : instrAt 3768 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3772 : instrAt 3772 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3776 : instrAt 3776 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0e#5) 0x040#12 false) := by decide +kernel
theorem i3780 : instrAt 3780 = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000010#64) := by decide +kernel
theorem i3784 : instrAt 3784 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i3788 : instrAt 3788 = some (Arm64.Instr.bl 0xfffffffffffff6c4#64) := by decide +kernel
theorem i3792 : instrAt 3792 = some (Arm64.Instr.b 0x000000000000023c#64) := by decide +kernel
theorem i3796 : instrAt 3796 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i3800 : instrAt 3800 = some (Arm64.Instr.bl 0xfffffffffffff8a8#64) := by decide +kernel
theorem i3804 : instrAt 3804 = some (Arm64.Instr.b 0x0000000000000230#64) := by decide +kernel
theorem i3808 : instrAt 3808 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000028#64)) := by decide +kernel
theorem i3812 : instrAt 3812 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0a#5) 0x040#12 false) := by decide +kernel
theorem i3816 : instrAt 3816 = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000134#64) := by decide +kernel
theorem i3820 : instrAt 3820 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i3824 : instrAt 3824 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i3828 : instrAt 3828 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3832 : instrAt 3832 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i3836 : instrAt 3836 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i3840 : instrAt 3840 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i3844 : instrAt 3844 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i3848 : instrAt 3848 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i3852 : instrAt 3852 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i3856 : instrAt 3856 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3860 : instrAt 3860 = some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000098#64) := by decide +kernel
theorem i3864 : instrAt 3864 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3868 : instrAt 3868 = some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000090#64) := by decide +kernel
theorem i3872 : instrAt 3872 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 0x001#12 false) := by decide +kernel
theorem i3876 : instrAt 3876 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i3880 : instrAt 3880 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3884 : instrAt 3884 = some (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x0c#5)) := by decide +kernel
theorem i3888 : instrAt 3888 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x0000000000000001#64) := by decide +kernel
theorem i3892 : instrAt 3892 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i3896 : instrAt 3896 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 1) := by decide +kernel
theorem i3900 : instrAt 3900 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i3904 : instrAt 3904 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1b#5) 0x001#12 false) := by decide +kernel
theorem i3908 : instrAt 3908 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i3912 : instrAt 3912 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0e#5) 0xffffffffffffffbc#64) := by decide +kernel
theorem i3916 : instrAt 3916 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0d#5) 0x0000000000000001#64) := by decide +kernel
theorem i3920 : instrAt 3920 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3924 : instrAt 3924 = some (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x10#5)) := by decide +kernel
theorem i3928 : instrAt 3928 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i3932 : instrAt 3932 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3936 : instrAt 3936 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 5) := by decide +kernel
theorem i3940 : instrAt 3940 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x0c#5) 0x018#12 false) := by decide +kernel

end Ssz.ARM64.ssz_build_proof
