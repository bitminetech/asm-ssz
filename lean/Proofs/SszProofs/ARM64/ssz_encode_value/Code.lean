import SszModels.ARM64.Decode

/-!
The decoded words of `ssz_encode_value` (text offset 3632, 976 bytes; the RET at
4604), one fact per word, by kernel computation. No word is a relocation: its
four BLs are local calls of itself. The proofs of the other files use the absolute
text offset (3632 plus the offset in the function).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

/-- Every word of the function is a plain word. -/
theorem plain_words : ∀ k, k < 244 → relocations.any (·.offset == 3632 + 4 * k) = false := by
  decide +kernel

theorem plain_at (o : Nat) (h1 : 3632 ≤ o) (h2 : o < 4608) (h4 : o % 4 = 0) :
    relocations.any (·.offset == o) = false := by
  have := plain_words ((o - 3632) / 4) (by omega)
  rwa [show 3632 + 4 * ((o - 3632) / 4) = o by omega] at this

theorem i3632 : instrAt 3632 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff70#64)) := by decide +kernel
theorem i3636 : instrAt 3636 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i3640 : instrAt 3640 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i3644 : instrAt 3644 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i3648 : instrAt 3648 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i3652 : instrAt 3652 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i3656 : instrAt 3656 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i3660 : instrAt 3660 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3664 : instrAt 3664 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x14#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3668 : instrAt 3668 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3672 : instrAt 3672 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3676 : instrAt 3676 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i3680 : instrAt 3680 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3684 : instrAt 3684 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x17#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3688 : instrAt 3688 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3692 : instrAt 3692 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3696 : instrAt 3696 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000018#64) := by decide +kernel
theorem i3700 : instrAt 3700 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i3704 : instrAt 3704 = some (Instr.bCond (CondCode.EQ) 0x0000000000000164#64) := by decide +kernel
theorem i3708 : instrAt 3708 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3712 : instrAt 3712 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x16#5) (Reg.gpr 0x16#5) 0x008#12 false) := by decide +kernel
theorem i3716 : instrAt 3716 = some (Instr.b 0x000000000000006c#64) := by decide +kernel
theorem i3720 : instrAt 3720 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i3724 : instrAt 3724 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000064#64) := by decide +kernel
theorem i3728 : instrAt 3728 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i3732 : instrAt 3732 = some (Instr.bCond (CondCode.EQ) 0x0000000000000148#64) := by decide +kernel
theorem i3736 : instrAt 3736 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x007#12 false) := by decide +kernel
theorem i3740 : instrAt 3740 = some (Instr.bCond (CondCode.EQ) 0x0000000000000038#64) := by decide +kernel
theorem i3744 : instrAt 3744 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3748 : instrAt 3748 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3752 : instrAt 3752 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3756 : instrAt 3756 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3760 : instrAt 3760 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3764 : instrAt 3764 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3768 : instrAt 3768 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i3772 : instrAt 3772 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i3776 : instrAt 3776 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i3780 : instrAt 3780 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i3784 : instrAt 3784 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i3788 : instrAt 3788 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i3792 : instrAt 3792 = some (Instr.b 0x0000000000000300#64) := by decide +kernel
theorem i3796 : instrAt 3796 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3800 : instrAt 3800 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3804 : instrAt 3804 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i3808 : instrAt 3808 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x19#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i3812 : instrAt 3812 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3816 : instrAt 3816 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1b#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3820 : instrAt 3820 = some (Instr.b 0x00000000000001f4#64) := by decide +kernel
theorem i3824 : instrAt 3824 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3828 : instrAt 3828 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x17#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3832 : instrAt 3832 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3836 : instrAt 3836 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i3840 : instrAt 3840 = some (Instr.bCond (CondCode.NE) 0x000000000000000c#64) := by decide +kernel
theorem i3844 : instrAt 3844 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3848 : instrAt 3848 = some (Instr.b 0x00000000000000d4#64) := by decide +kernel
theorem i3852 : instrAt 3852 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x004#12 false) := by decide +kernel
theorem i3856 : instrAt 3856 = some (Instr.bCond (CondCode.NE) 0x0000000000000038#64) := by decide +kernel
theorem i3860 : instrAt 3860 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3864 : instrAt 3864 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3868 : instrAt 3868 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3872 : instrAt 3872 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3876 : instrAt 3876 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3880 : instrAt 3880 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3884 : instrAt 3884 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i3888 : instrAt 3888 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i3892 : instrAt 3892 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i3896 : instrAt 3896 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i3900 : instrAt 3900 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i3904 : instrAt 3904 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i3908 : instrAt 3908 = some (Instr.b 0x000000000000028c#64) := by decide +kernel
theorem i3912 : instrAt 3912 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x006#12 false) := by decide +kernel
theorem i3916 : instrAt 3916 = some (Instr.bCond (CondCode.NE) 0x000000000000007c#64) := by decide +kernel
theorem i3920 : instrAt 3920 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) 0x007#12 false) := by decide +kernel
theorem i3924 : instrAt 3924 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 3 63) := by decide +kernel
theorem i3928 : instrAt 3928 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3932 : instrAt 3932 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3936 : instrAt 3936 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3940 : instrAt 3940 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3944 : instrAt 3944 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3948 : instrAt 3948 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i3952 : instrAt 3952 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i3956 : instrAt 3956 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i3960 : instrAt 3960 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i3964 : instrAt 3964 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i3968 : instrAt 3968 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i3972 : instrAt 3972 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3976 : instrAt 3976 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3980 : instrAt 3980 = some (Instr.logicalImm (RegWidth.W64) (LogicalOp.ANDS) (Reg.gpr 0x0a#5) (Reg.gpr 0x1a#5) 0x0000000000000007#64) := by decide +kernel
theorem i3984 : instrAt 3984 = some (Instr.bCond (CondCode.NE) 0x000000000000001c#64) := by decide +kernel
theorem i3988 : instrAt 3988 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x09#5) 0x001#12 false) := by decide +kernel
theorem i3992 : instrAt 3992 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3996 : instrAt 3996 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000234#64) := by decide +kernel
theorem i4000 : instrAt 4000 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x0c#5) 0x0001#16 0) := by decide +kernel
theorem i4004 : instrAt 4004 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4008 : instrAt 4008 = some (Instr.b 0x0000000000000228#64) := by decide +kernel
theorem i4012 : instrAt 4012 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000224#64) := by decide +kernel
theorem i4016 : instrAt 4016 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.UnscaledOffset (Reg.gpr 0x09#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i4020 : instrAt 4020 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x0d#5) 0x0001#16 0) := by decide +kernel
theorem i4024 : instrAt 4024 = some (Instr.dataProc2 (RegWidth.W32) (DataProc2Op.LSLV) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x0a#5)) := by decide +kernel
theorem i4028 : instrAt 4028 = some (Instr.logicalShift (RegWidth.W32) (LogicalOp.ORR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4032 : instrAt 4032 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.UnscaledOffset (Reg.gpr 0x09#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i4036 : instrAt 4036 = some (Instr.b 0x000000000000020c#64) := by decide +kernel
theorem i4040 : instrAt 4040 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4044 : instrAt 4044 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4048 : instrAt 4048 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i4052 : instrAt 4052 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x19#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i4056 : instrAt 4056 = some (Instr.b 0x0000000000000108#64) := by decide +kernel
theorem i4060 : instrAt 4060 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4064 : instrAt 4064 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i4068 : instrAt 4068 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x19#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i4072 : instrAt 4072 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i4076 : instrAt 4076 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4080 : instrAt 4080 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1c#5) 0x0000#16 0) := by decide +kernel
theorem i4084 : instrAt 4084 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1c#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4088 : instrAt 4088 = some (Instr.bCond (CondCode.CS) 0x0000000000000068#64) := by decide +kernel
theorem i4092 : instrAt 4092 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x19#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i4096 : instrAt 4096 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000018#64)) := by decide +kernel
theorem i4100 : instrAt 4100 = some (Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x0000000000000014#64) := by decide +kernel
theorem i4104 : instrAt 4104 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4108 : instrAt 4108 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0x004#12 false) := by decide +kernel
theorem i4112 : instrAt 4112 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4116 : instrAt 4116 = some (Instr.b 0x0000000000000044#64) := by decide +kernel
theorem i4120 : instrAt 4120 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000008#64)) := by decide +kernel
theorem i4124 : instrAt 4124 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4128 : instrAt 4128 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4132 : instrAt 4132 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4136 : instrAt 4136 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i4140 : instrAt 4140 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i4144 : instrAt 4144 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i4148 : instrAt 4148 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i4152 : instrAt 4152 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i4156 : instrAt 4156 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i4160 : instrAt 4160 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4164 : instrAt 4164 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4168 : instrAt 4168 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i4172 : instrAt 4172 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4176 : instrAt 4176 = some (Instr.bl 0xfffffffffffffde0#64) := by decide +kernel
theorem i4180 : instrAt 4180 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000188#64) := by decide +kernel
theorem i4184 : instrAt 4184 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) 0x001#12 false) := by decide +kernel
theorem i4188 : instrAt 4188 = some (Instr.b 0xffffffffffffff98#64) := by decide +kernel
theorem i4192 : instrAt 4192 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1c#5) 0x0000#16 0) := by decide +kernel
theorem i4196 : instrAt 4196 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1c#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4200 : instrAt 4200 = some (Instr.bCond (CondCode.CS) 0x0000000000000168#64) := by decide +kernel
theorem i4204 : instrAt 4204 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x19#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i4208 : instrAt 4208 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000018#64)) := by decide +kernel
theorem i4212 : instrAt 4212 = some (Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x0000000000000064#64) := by decide +kernel
theorem i4216 : instrAt 4216 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4220 : instrAt 4220 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4224 : instrAt 4224 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) 32 63) := by decide +kernel
theorem i4228 : instrAt 4228 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0d#5) 0x0000000000000154#64) := by decide +kernel
theorem i4232 : instrAt 4232 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4236 : instrAt 4236 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x000000000000000c#64) := by decide +kernel
theorem i4240 : instrAt 4240 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4244 : instrAt 4244 = some (Instr.str (MemWidth.W32) (Reg.gpr 0x0c#5) (AddrMode.RegOffset (Reg.gpr 0x1b#5) (Reg.gpr 0x0d#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i4248 : instrAt 4248 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000008#64)) := by decide +kernel
theorem i4252 : instrAt 4252 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4256 : instrAt 4256 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4260 : instrAt 4260 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4264 : instrAt 4264 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i4268 : instrAt 4268 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i4272 : instrAt 4272 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i4276 : instrAt 4276 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i4280 : instrAt 4280 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i4284 : instrAt 4284 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i4288 : instrAt 4288 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4292 : instrAt 4292 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4296 : instrAt 4296 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i4300 : instrAt 4300 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4304 : instrAt 4304 = some (Instr.bl 0xfffffffffffffd60#64) := by decide +kernel
theorem i4308 : instrAt 4308 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000108#64) := by decide +kernel
theorem i4312 : instrAt 4312 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) 0x001#12 false) := by decide +kernel
theorem i4316 : instrAt 4316 = some (Instr.b 0xffffffffffffff88#64) := by decide +kernel
theorem i4320 : instrAt 4320 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000018#64)) := by decide +kernel
theorem i4324 : instrAt 4324 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000080#64) := by decide +kernel
theorem i4328 : instrAt 4328 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4332 : instrAt 4332 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0b#5) 0x002#12 false) := by decide +kernel
theorem i4336 : instrAt 4336 = some (Instr.bCond (CondCode.HI) 0x0000000000000038#64) := by decide +kernel
theorem i4340 : instrAt 4340 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x0a#5) (Reg.xzr)) := by decide +kernel
theorem i4344 : instrAt 4344 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4348 : instrAt 4348 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4352 : instrAt 4352 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x09#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4356 : instrAt 4356 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4360 : instrAt 4360 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4364 : instrAt 4364 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i4368 : instrAt 4368 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x02#5) 0x0000000000000014#64) := by decide +kernel
theorem i4372 : instrAt 4372 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x01#5) 0x0000000000000001#64)) := by decide +kernel
theorem i4376 : instrAt 4376 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0c#5) (AddrMode.PostIndex (Reg.gpr 0x09#5) 0x0000000000000001#64)) := by decide +kernel
theorem i4380 : instrAt 4380 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false) := by decide +kernel
theorem i4384 : instrAt 4384 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i4388 : instrAt 4388 = some (Instr.b 0x00000000000000ac#64) := by decide +kernel
theorem i4392 : instrAt 4392 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x1a#5) 0x00000000000000a8#64) := by decide +kernel
theorem i4396 : instrAt 4396 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i4400 : instrAt 4400 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i4404 : instrAt 4404 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i4408 : instrAt 4408 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i4412 : instrAt 4412 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4416 : instrAt 4416 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4420 : instrAt 4420 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i4424 : instrAt 4424 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4428 : instrAt 4428 = some (Instr.bl 0xfffffffffffffce4#64) := by decide +kernel
theorem i4432 : instrAt 4432 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x000000000000008c#64) := by decide +kernel
theorem i4436 : instrAt 4436 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000020#64)) := by decide +kernel
theorem i4440 : instrAt 4440 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4444 : instrAt 4444 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) 0x001#12 false) := by decide +kernel
theorem i4448 : instrAt 4448 = some (Instr.b 0xffffffffffffffc8#64) := by decide +kernel
theorem i4452 : instrAt 4452 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4456 : instrAt 4456 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 2) := by decide +kernel
theorem i4460 : instrAt 4460 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4464 : instrAt 4464 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x18#5) 0x0000#16 0) := by decide +kernel
theorem i4468 : instrAt 4468 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4472 : instrAt 4472 = some (Instr.bCond (CondCode.CS) 0x0000000000000058#64) := by decide +kernel
theorem i4476 : instrAt 4476 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4480 : instrAt 4480 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4484 : instrAt 4484 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) 32 63) := by decide +kernel
theorem i4488 : instrAt 4488 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0d#5) 0x0000000000000050#64) := by decide +kernel
theorem i4492 : instrAt 4492 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4496 : instrAt 4496 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x0000000000000008#64) := by decide +kernel
theorem i4500 : instrAt 4500 = some (Instr.str (MemWidth.W32) (Reg.gpr 0x0c#5) (AddrMode.RegOffset (Reg.gpr 0x1c#5) (Reg.gpr 0x18#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i4504 : instrAt 4504 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i4508 : instrAt 4508 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i4512 : instrAt 4512 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0001#16 0) := by decide +kernel
theorem i4516 : instrAt 4516 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i4520 : instrAt 4520 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4524 : instrAt 4524 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4528 : instrAt 4528 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i4532 : instrAt 4532 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4536 : instrAt 4536 = some (Instr.bl 0xfffffffffffffc78#64) := by decide +kernel
theorem i4540 : instrAt 4540 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000020#64) := by decide +kernel
theorem i4544 : instrAt 4544 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4548 : instrAt 4548 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i4552 : instrAt 4552 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x18#5) 0x001#12 false) := by decide +kernel
theorem i4556 : instrAt 4556 = some (Instr.b 0xffffffffffffffa8#64) := by decide +kernel
theorem i4560 : instrAt 4560 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i4564 : instrAt 4564 = some (Instr.b 0x0000000000000010#64) := by decide +kernel
theorem i4568 : instrAt 4568 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001f#16 0) := by decide +kernel
theorem i4572 : instrAt 4572 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i4576 : instrAt 4576 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4580 : instrAt 4580 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i4584 : instrAt 4584 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i4588 : instrAt 4588 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i4592 : instrAt 4592 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i4596 : instrAt 4596 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i4600 : instrAt 4600 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i4604 : instrAt 4604 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

end Ssz.ARM64.ssz_encode_value
