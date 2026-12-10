import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_subtree_root` (text 1424 to 1908), each checked by the kernel.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i1424 : instrAt 1424 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff80#64)) := by decide +kernel
theorem i1428 : instrAt 1428 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i1432 : instrAt 1432 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i1436 : instrAt 1436 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i1440 : instrAt 1440 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i1444 : instrAt 1444 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i1448 : instrAt 1448 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i1452 : instrAt 1452 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1456 : instrAt 1456 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x14#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1460 : instrAt 1460 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1464 : instrAt 1464 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1468 : instrAt 1468 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1472 : instrAt 1472 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x18#5) (Reg.xzr) (Reg.gpr 0x04#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1476 : instrAt 1476 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1480 : instrAt 1480 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x15#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1484 : instrAt 1484 = some (Arm64.Instr.bCond (CondCode.CC) 0x0000000000000020#64) := by decide +kernel
theorem i1488 : instrAt 1488 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i1492 : instrAt 1492 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1496 : instrAt 1496 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1500 : instrAt 1500 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1504 : instrAt 1504 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1508 : instrAt 1508 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1512 : instrAt 1512 = some (Arm64.Instr.b 0x0000000000000170#64) := by decide +kernel
theorem i1516 : instrAt 1516 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x19#5) (Reg.gpr 0x09#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1520 : instrAt 1520 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x16#5) 0x040#12 false) := by decide +kernel
theorem i1524 : instrAt 1524 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000014#64) := by decide +kernel
theorem i1528 : instrAt 1528 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0001#16 0) := by decide +kernel
theorem i1532 : instrAt 1532 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSLV) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5)) := by decide +kernel
theorem i1536 : instrAt 1536 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x19#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1540 : instrAt 1540 = some (Arm64.Instr.condSelect (RegWidth.W64) (CondSelectOp.CSEL) (Reg.gpr 0x19#5) (Reg.gpr 0x19#5) (Reg.gpr 0x0a#5) (CondCode.CC)) := by decide +kernel
theorem i1544 : instrAt 1544 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x17#5) 0x008#12 false) := by decide +kernel
theorem i1548 : instrAt 1548 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x16#5) 0x001#12 false) := by decide +kernel
theorem i1552 : instrAt 1552 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1556 : instrAt 1556 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1c#5) 0x020#12 false) := by decide +kernel
theorem i1560 : instrAt 1560 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i1564 : instrAt 1564 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1568 : instrAt 1568 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0d#5) 0x0000000000000014#64) := by decide +kernel
theorem i1572 : instrAt 1572 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1576 : instrAt 1576 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1580 : instrAt 1580 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1584 : instrAt 1584 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1588 : instrAt 1588 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1a#5) 0x0000#16 0) := by decide +kernel
theorem i1592 : instrAt 1592 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1a#5) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1596 : instrAt 1596 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000078#64) := by decide +kernel
theorem i1600 : instrAt 1600 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x15#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1604 : instrAt 1604 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i1608 : instrAt 1608 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1612 : instrAt 1612 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1616 : instrAt 1616 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i1620 : instrAt 1620 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x03#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i1624 : instrAt 1624 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x04#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1628 : instrAt 1628 = some (Arm64.Instr.bl 0xfffffffffffffd74#64) := by decide +kernel
theorem i1632 : instrAt 1632 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1636 : instrAt 1636 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1640 : instrAt 1640 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSRV) (Reg.gpr 0x0b#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x0a#5)) := by decide +kernel
theorem i1644 : instrAt 1644 = some (Arm64.Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0b#5) 0 0x0000000000000028#64) := by decide +kernel
theorem i1648 : instrAt 1648 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1652 : instrAt 1652 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x01#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1656 : instrAt 1656 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1660 : instrAt 1660 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1664 : instrAt 1664 = some (Arm64.Instr.bl 0xfffffffffffff980#64) := by decide +kernel
theorem i1668 : instrAt 1668 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1672 : instrAt 1672 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0x001#12 false) := by decide +kernel
theorem i1676 : instrAt 1676 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1680 : instrAt 1680 = some (Arm64.Instr.b 0xffffffffffffffd4#64) := by decide +kernel
theorem i1684 : instrAt 1684 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1688 : instrAt 1688 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1692 : instrAt 1692 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1696 : instrAt 1696 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1700 : instrAt 1700 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1704 : instrAt 1704 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1708 : instrAt 1708 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) 0x001#12 false) := by decide +kernel
theorem i1712 : instrAt 1712 = some (Arm64.Instr.b 0xffffffffffffff88#64) := by decide +kernel
theorem i1716 : instrAt 1716 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1720 : instrAt 1720 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1a#5) 0x0000#16 0) := by decide +kernel
theorem i1724 : instrAt 1724 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1a#5) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1728 : instrAt 1728 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000068#64) := by decide +kernel
theorem i1732 : instrAt 1732 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSRV) (Reg.gpr 0x0a#5) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5)) := by decide +kernel
theorem i1736 : instrAt 1736 = some (Arm64.Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x0000000000000038#64) := by decide +kernel
theorem i1740 : instrAt 1740 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x01#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1744 : instrAt 1744 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1748 : instrAt 1748 = some (Arm64.Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i1752 : instrAt 1752 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x02#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i1756 : instrAt 1756 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1760 : instrAt 1760 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0b#5) 0x0001#16 0) := by decide +kernel
theorem i1764 : instrAt 1764 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1768 : instrAt 1768 = some (Arm64.Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i1772 : instrAt 1772 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1776 : instrAt 1776 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1780 : instrAt 1780 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1784 : instrAt 1784 = some (Arm64.Instr.bl 0xfffffffffffff908#64) := by decide +kernel
theorem i1788 : instrAt 1788 = some (Arm64.Instr.b 0x0000000000000024#64) := by decide +kernel
theorem i1792 : instrAt 1792 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1796 : instrAt 1796 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x000000000000001c#64) := by decide +kernel
theorem i1800 : instrAt 1800 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1804 : instrAt 1804 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1808 : instrAt 1808 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x02#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i1812 : instrAt 1812 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1816 : instrAt 1816 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1820 : instrAt 1820 = some (Arm64.Instr.bl 0xfffffffffffff8e4#64) := by decide +kernel
theorem i1824 : instrAt 1824 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) 0x001#12 false) := by decide +kernel
theorem i1828 : instrAt 1828 = some (Arm64.Instr.b 0xffffffffffffff98#64) := by decide +kernel
theorem i1832 : instrAt 1832 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1836 : instrAt 1836 = some (Arm64.Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0b#5) 0x000000000000001c#64) := by decide +kernel
theorem i1840 : instrAt 1840 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x16#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1844 : instrAt 1844 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1848 : instrAt 1848 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1852 : instrAt 1852 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1856 : instrAt 1856 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1860 : instrAt 1860 = some (Arm64.Instr.b 0x0000000000000014#64) := by decide +kernel
theorem i1864 : instrAt 1864 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1868 : instrAt 1868 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1872 : instrAt 1872 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1876 : instrAt 1876 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1880 : instrAt 1880 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i1884 : instrAt 1884 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i1888 : instrAt 1888 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i1892 : instrAt 1892 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i1896 : instrAt 1896 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i1900 : instrAt 1900 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i1904 : instrAt 1904 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i1908 : instrAt 1908 = some (Arm64.Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

theorem enter_code : EnterCode 1424 128 where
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

theorem leave_code : LeaveCode 1884 128 where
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

end Ssz.ARM64.ssz_subtree_root
