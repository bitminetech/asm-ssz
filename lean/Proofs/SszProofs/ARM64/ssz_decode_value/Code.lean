import SszModels.ARM64.Decode

/-!
The decoded words of `ssz_decode_value` (text offset 1504, 2036 bytes; the RET at
3536), first part (1504 to 2524), one fact per word, by kernel computation. No word
is a relocation: its six BLs are local calls of itself (target 1504).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

/-- Every word of the function is a plain word. -/
theorem plain_words : ∀ k, k < 509 → relocations.any (·.offset == 1504 + 4 * k) = false := by
  decide +kernel

theorem plain_at (o : Nat) (h1 : 1504 ≤ o) (h2 : o < 3540) (h4 : o % 4 = 0) :
    relocations.any (·.offset == o) = false := by
  have := plain_words ((o - 1504) / 4) (by omega)
  rwa [show 1504 + 4 * ((o - 1504) / 4) = o by omega] at this

theorem i1504 : instrAt 1504 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff40#64)) := by decide +kernel
theorem i1508 : instrAt 1508 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i1512 : instrAt 1512 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i1516 : instrAt 1516 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i1520 : instrAt 1520 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i1524 : instrAt 1524 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i1528 : instrAt 1528 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i1532 : instrAt 1532 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1536 : instrAt 1536 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x14#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1540 : instrAt 1540 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1544 : instrAt 1544 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1548 : instrAt 1548 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i1552 : instrAt 1552 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1556 : instrAt 1556 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x17#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1560 : instrAt 1560 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1564 : instrAt 1564 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000018#64)) := by decide +kernel
theorem i1568 : instrAt 1568 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i1572 : instrAt 1572 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i1576 : instrAt 1576 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1580 : instrAt 1580 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000024#64) := by decide +kernel
theorem i1584 : instrAt 1584 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000030#64)) := by decide +kernel
theorem i1588 : instrAt 1588 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1592 : instrAt 1592 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1596 : instrAt 1596 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i1600 : instrAt 1600 = some (Instr.bCond (CondCode.EQ) 0x00000000000002d0#64) := by decide +kernel
theorem i1604 : instrAt 1604 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1608 : instrAt 1608 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x16#5) (Reg.gpr 0x16#5) 0x008#12 false) := by decide +kernel
theorem i1612 : instrAt 1612 = some (Instr.b 0x0000000000000104#64) := by decide +kernel
theorem i1616 : instrAt 1616 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i1620 : instrAt 1620 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x00000000000000fc#64) := by decide +kernel
theorem i1624 : instrAt 1624 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i1628 : instrAt 1628 = some (Instr.bCond (CondCode.EQ) 0x00000000000002b4#64) := by decide +kernel
theorem i1632 : instrAt 1632 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x007#12 false) := by decide +kernel
theorem i1636 : instrAt 1636 = some (Instr.bCond (CondCode.EQ) 0x0000000000000088#64) := by decide +kernel
theorem i1640 : instrAt 1640 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x19#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1644 : instrAt 1644 = some (Instr.bCond (CondCode.NE) 0x00000000000006d0#64) := by decide +kernel
theorem i1648 : instrAt 1648 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1652 : instrAt 1652 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1656 : instrAt 1656 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i1660 : instrAt 1660 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1664 : instrAt 1664 = some (Instr.bCond (CondCode.HI) 0x00000000000006c4#64) := by decide +kernel
theorem i1668 : instrAt 1668 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x002#12 false) := by decide +kernel
theorem i1672 : instrAt 1672 = some (Instr.bCond (CondCode.NE) 0x0000000000000014#64) := by decide +kernel
theorem i1676 : instrAt 1676 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1680 : instrAt 1680 = some (Instr.addSubImm (RegWidth.W32) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0e#5) 0x001#12 false) := by decide +kernel
theorem i1684 : instrAt 1684 = some (Instr.bCond (CondCode.HI) 0x00000000000006b8#64) := by decide +kernel
theorem i1688 : instrAt 1688 = some (Instr.b 0x0000000000000024#64) := by decide +kernel
theorem i1692 : instrAt 1692 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x005#12 false) := by decide +kernel
theorem i1696 : instrAt 1696 = some (Instr.bCond (CondCode.NE) 0x000000000000001c#64) := by decide +kernel
theorem i1700 : instrAt 1700 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1704 : instrAt 1704 = some (Instr.logicalImm (RegWidth.W64) (LogicalOp.ANDS) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) 0x0000000000000007#64) := by decide +kernel
theorem i1708 : instrAt 1708 = some (Instr.bCond (CondCode.EQ) 0x0000000000000010#64) := by decide +kernel
theorem i1712 : instrAt 1712 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0f#5) (AddrMode.UnscaledOffset (Reg.gpr 0x0c#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i1716 : instrAt 1716 = some (Instr.dataProc2 (RegWidth.W32) (DataProc2Op.LSRV) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x0e#5)) := by decide +kernel
theorem i1720 : instrAt 1720 = some (Instr.cbz (RegWidth.W32) true (Reg.gpr 0x0f#5) 0x000000000000069c#64) := by decide +kernel
theorem i1724 : instrAt 1724 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1728 : instrAt 1728 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1732 : instrAt 1732 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000024#64) := by decide +kernel
theorem i1736 : instrAt 1736 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0f#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1740 : instrAt 1740 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x10#5) (Reg.xzr) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1744 : instrAt 1744 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x11#5) (Reg.xzr) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1748 : instrAt 1748 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x11#5) 0x0000000000000014#64) := by decide +kernel
theorem i1752 : instrAt 1752 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0e#5) (AddrMode.PostIndex (Reg.gpr 0x10#5) 0x0000000000000001#64)) := by decide +kernel
theorem i1756 : instrAt 1756 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0e#5) (AddrMode.PostIndex (Reg.gpr 0x0f#5) 0x0000000000000001#64)) := by decide +kernel
theorem i1760 : instrAt 1760 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 0x001#12 false) := by decide +kernel
theorem i1764 : instrAt 1764 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i1768 : instrAt 1768 = some (Instr.b 0x0000000000000628#64) := by decide +kernel
theorem i1772 : instrAt 1772 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x19#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1776 : instrAt 1776 = some (Instr.bCond (CondCode.NE) 0x000000000000064c#64) := by decide +kernel
theorem i1780 : instrAt 1780 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1784 : instrAt 1784 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1788 : instrAt 1788 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i1792 : instrAt 1792 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i1796 : instrAt 1796 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1800 : instrAt 1800 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1c#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1804 : instrAt 1804 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x1b#5) 0x0000000000000604#64) := by decide +kernel
theorem i1808 : instrAt 1808 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000018#64)) := by decide +kernel
theorem i1812 : instrAt 1812 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i1816 : instrAt 1816 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x17#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1820 : instrAt 1820 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i1824 : instrAt 1824 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i1828 : instrAt 1828 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1832 : instrAt 1832 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1836 : instrAt 1836 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1840 : instrAt 1840 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i1844 : instrAt 1844 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1848 : instrAt 1848 = some (Instr.bl 0xfffffffffffffea8#64) := by decide +kernel
theorem i1852 : instrAt 1852 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000674#64) := by decide +kernel
theorem i1856 : instrAt 1856 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000020#64)) := by decide +kernel
theorem i1860 : instrAt 1860 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1864 : instrAt 1864 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) 0x001#12 false) := by decide +kernel
theorem i1868 : instrAt 1868 = some (Instr.b 0xffffffffffffffc0#64) := by decide +kernel
theorem i1872 : instrAt 1872 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i1876 : instrAt 1876 = some (Instr.bCond (CondCode.NE) 0x0000000000000050#64) := by decide +kernel
theorem i1880 : instrAt 1880 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1884 : instrAt 1884 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i1888 : instrAt 1888 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1892 : instrAt 1892 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0001#16 0) := by decide +kernel
theorem i1896 : instrAt 1896 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i1900 : instrAt 1900 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1904 : instrAt 1904 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1908 : instrAt 1908 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1912 : instrAt 1912 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i1916 : instrAt 1916 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1920 : instrAt 1920 = some (Instr.bl 0xfffffffffffffe60#64) := by decide +kernel
theorem i1924 : instrAt 1924 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x000000000000062c#64) := by decide +kernel
theorem i1928 : instrAt 1928 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1b#5) 0x0001#16 0) := by decide +kernel
theorem i1932 : instrAt 1932 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1936 : instrAt 1936 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i1940 : instrAt 1940 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1944 : instrAt 1944 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1948 : instrAt 1948 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1952 : instrAt 1952 = some (Instr.b 0x0000000000000570#64) := by decide +kernel
theorem i1956 : instrAt 1956 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x004#12 false) := by decide +kernel
theorem i1960 : instrAt 1960 = some (Instr.bCond (CondCode.NE) 0x0000000000000080#64) := by decide +kernel
theorem i1964 : instrAt 1964 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1968 : instrAt 1968 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x19#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1972 : instrAt 1972 = some (Instr.bCond (CondCode.HI) 0x00000000000005a8#64) := by decide +kernel
theorem i1976 : instrAt 1976 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1980 : instrAt 1980 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1984 : instrAt 1984 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i1988 : instrAt 1988 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1992 : instrAt 1992 = some (Instr.bCond (CondCode.HI) 0x000000000000057c#64) := by decide +kernel
theorem i1996 : instrAt 1996 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2000 : instrAt 2000 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2004 : instrAt 2004 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2008 : instrAt 2008 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i2012 : instrAt 2012 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2016 : instrAt 2016 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2020 : instrAt 2020 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2024 : instrAt 2024 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2028 : instrAt 2028 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000024#64) := by decide +kernel
theorem i2032 : instrAt 2032 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0f#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2036 : instrAt 2036 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x10#5) (Reg.xzr) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2040 : instrAt 2040 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x11#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2044 : instrAt 2044 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x11#5) 0x0000000000000014#64) := by decide +kernel
theorem i2048 : instrAt 2048 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0e#5) (AddrMode.PostIndex (Reg.gpr 0x10#5) 0x0000000000000001#64)) := by decide +kernel
theorem i2052 : instrAt 2052 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0e#5) (AddrMode.PostIndex (Reg.gpr 0x0f#5) 0x0000000000000001#64)) := by decide +kernel
theorem i2056 : instrAt 2056 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 0x001#12 false) := by decide +kernel
theorem i2060 : instrAt 2060 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i2064 : instrAt 2064 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0a#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2068 : instrAt 2068 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0x007#12 false) := by decide +kernel
theorem i2072 : instrAt 2072 = some (Instr.logicalImm (RegWidth.W64) (LogicalOp.AND) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0xfffffffffffffff8#64) := by decide +kernel
theorem i2076 : instrAt 2076 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2080 : instrAt 2080 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2084 : instrAt 2084 = some (Instr.b 0x00000000000004ec#64) := by decide +kernel
theorem i2088 : instrAt 2088 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x006#12 false) := by decide +kernel
theorem i2092 : instrAt 2092 = some (Instr.bCond (CondCode.NE) 0x00000000000002cc#64) := by decide +kernel
theorem i2096 : instrAt 2096 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2100 : instrAt 2100 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2104 : instrAt 2104 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i2108 : instrAt 2108 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2112 : instrAt 2112 = some (Instr.bCond (CondCode.HI) 0x0000000000000504#64) := by decide +kernel
theorem i2116 : instrAt 2116 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x19#5) 0x0000000000000520#64) := by decide +kernel
theorem i2120 : instrAt 2120 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0e#5) (AddrMode.UnscaledOffset (Reg.gpr 0x0c#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i2124 : instrAt 2124 = some (Instr.cbz (RegWidth.W32) true (Reg.gpr 0x0e#5) 0x000000000000001c#64) := by decide +kernel
theorem i2128 : instrAt 2128 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0f#5) (Reg.xzr) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2132 : instrAt 2132 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0f#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2136 : instrAt 2136 = some (Instr.bCond (CondCode.CS) 0x0000000000000514#64) := by decide +kernel
theorem i2140 : instrAt 2140 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x10#5) (AddrMode.PostIndex (Reg.gpr 0x0f#5) 0x0000000000000001#64)) := by decide +kernel
theorem i2144 : instrAt 2144 = some (Instr.cbz (RegWidth.W32) false (Reg.gpr 0x10#5) 0xfffffffffffffff4#64) := by decide +kernel
theorem i2148 : instrAt 2148 = some (Instr.b 0x0000000000000510#64) := by decide +kernel
theorem i2152 : instrAt 2152 = some (Instr.dataProc1 (RegWidth.W32) (DataProc1Op.CLZ) (Reg.gpr 0x0f#5) (Reg.gpr 0x0e#5)) := by decide +kernel
theorem i2156 : instrAt 2156 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x001f#16 0) := by decide +kernel
theorem i2160 : instrAt 2160 = some (Instr.addSubShift (RegWidth.W32) (AddSubOp.SUB) (Reg.gpr 0x18#5) (Reg.gpr 0x10#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2164 : instrAt 2164 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x19#5) 0x001#12 false) := by decide +kernel
theorem i2168 : instrAt 2168 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x18#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 3) := by decide +kernel
theorem i2172 : instrAt 2172 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2176 : instrAt 2176 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1a#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2180 : instrAt 2180 = some (Instr.bCond (CondCode.HI) 0x00000000000004d8#64) := by decide +kernel
theorem i2184 : instrAt 2184 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2188 : instrAt 2188 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1a#5) 0x007#12 false) := by decide +kernel
theorem i2192 : instrAt 2192 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) 3 63) := by decide +kernel
theorem i2196 : instrAt 2196 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2200 : instrAt 2200 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2204 : instrAt 2204 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i2208 : instrAt 2208 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2212 : instrAt 2212 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2216 : instrAt 2216 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2220 : instrAt 2220 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2224 : instrAt 2224 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000024#64) := by decide +kernel
theorem i2228 : instrAt 2228 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0f#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2232 : instrAt 2232 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x10#5) (Reg.xzr) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2236 : instrAt 2236 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x11#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2240 : instrAt 2240 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x11#5) 0x0000000000000014#64) := by decide +kernel
theorem i2244 : instrAt 2244 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x0e#5) (AddrMode.PostIndex (Reg.gpr 0x10#5) 0x0000000000000001#64)) := by decide +kernel
theorem i2248 : instrAt 2248 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x0e#5) (AddrMode.PostIndex (Reg.gpr 0x0f#5) 0x0000000000000001#64)) := by decide +kernel
theorem i2252 : instrAt 2252 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 0x001#12 false) := by decide +kernel
theorem i2256 : instrAt 2256 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i2260 : instrAt 2260 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x18#5) 0x0000000000000024#64) := by decide +kernel
theorem i2264 : instrAt 2264 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2268 : instrAt 2268 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x000000000000001c#64) := by decide +kernel
theorem i2272 : instrAt 2272 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2276 : instrAt 2276 = some (Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x11#5) (AddrMode.UnscaledOffset (Reg.gpr 0x10#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i2280 : instrAt 2280 = some (Instr.moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x0e#5) 0x0001#16 0) := by decide +kernel
theorem i2284 : instrAt 2284 = some (Instr.dataProc2 (RegWidth.W32) (DataProc2Op.LSLV) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x18#5)) := by decide +kernel
theorem i2288 : instrAt 2288 = some (Instr.logicalShift (RegWidth.W32) (LogicalOp.BIC) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2292 : instrAt 2292 = some (Instr.str (MemWidth.B8) (Reg.gpr 0x11#5) (AddrMode.UnscaledOffset (Reg.gpr 0x10#5) 0xffffffffffffffff#64)) := by decide +kernel
theorem i2296 : instrAt 2296 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0a#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2300 : instrAt 2300 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0x007#12 false) := by decide +kernel
theorem i2304 : instrAt 2304 = some (Instr.logicalImm (RegWidth.W64) (LogicalOp.AND) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0xfffffffffffffff8#64) := by decide +kernel
theorem i2308 : instrAt 2308 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2312 : instrAt 2312 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2316 : instrAt 2316 = some (Instr.b 0x0000000000000404#64) := by decide +kernel
theorem i2320 : instrAt 2320 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2324 : instrAt 2324 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2328 : instrAt 2328 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i2332 : instrAt 2332 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2336 : instrAt 2336 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i2340 : instrAt 2340 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i2344 : instrAt 2344 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2348 : instrAt 2348 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i2352 : instrAt 2352 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i2356 : instrAt 2356 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1c#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2360 : instrAt 2360 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i2364 : instrAt 2364 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1c#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2368 : instrAt 2368 = some (Instr.bCond (CondCode.CS) 0x0000000000000084#64) := by decide +kernel
theorem i2372 : instrAt 2372 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000018#64)) := by decide +kernel
theorem i2376 : instrAt 2376 = some (Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x000000000000002c#64) := by decide +kernel
theorem i2380 : instrAt 2380 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i2384 : instrAt 2384 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0b#5) 0x0000000000000008#64) := by decide +kernel
theorem i2388 : instrAt 2388 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i2392 : instrAt 2392 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2396 : instrAt 2396 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) 0x004#12 false) := by decide +kernel
theorem i2400 : instrAt 2400 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i2404 : instrAt 2404 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2408 : instrAt 2408 = some (Instr.bCond (CondCode.HI) 0x00000000000003dc#64) := by decide +kernel
theorem i2412 : instrAt 2412 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2416 : instrAt 2416 = some (Instr.b 0x000000000000004c#64) := by decide +kernel
theorem i2420 : instrAt 2420 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2424 : instrAt 2424 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2428 : instrAt 2428 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2432 : instrAt 2432 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2436 : instrAt 2436 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i2440 : instrAt 2440 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x18#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i2444 : instrAt 2444 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000018#64)) := by decide +kernel
theorem i2448 : instrAt 2448 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i2452 : instrAt 2452 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i2456 : instrAt 2456 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i2460 : instrAt 2460 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i2464 : instrAt 2464 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i2468 : instrAt 2468 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2472 : instrAt 2472 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x18#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2476 : instrAt 2476 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i2480 : instrAt 2480 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2484 : instrAt 2484 = some (Instr.bl 0xfffffffffffffc2c#64) := by decide +kernel
theorem i2488 : instrAt 2488 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x00000000000003f8#64) := by decide +kernel
theorem i2492 : instrAt 2492 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) 0x020#12 false) := by decide +kernel
theorem i2496 : instrAt 2496 = some (Instr.b 0xffffffffffffff78#64) := by decide +kernel
theorem i2500 : instrAt 2500 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2504 : instrAt 2504 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i2508 : instrAt 2508 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2512 : instrAt 2512 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i2516 : instrAt 2516 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0d#5) 0x0000000000000010#64) := by decide +kernel
theorem i2520 : instrAt 2520 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x19#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2524 : instrAt 2524 = some (Instr.bCond (CondCode.NE) 0x0000000000000360#64) := by decide +kernel

end Ssz.ARM64.ssz_decode_value
