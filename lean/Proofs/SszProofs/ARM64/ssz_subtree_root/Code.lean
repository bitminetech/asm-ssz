import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_subtree_root` (text 1216 to 1700), each checked by the kernel.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i1216 : instrAt 1216 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff80#64)) := by decide +kernel
theorem i1220 : instrAt 1220 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i1224 : instrAt 1224 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i1228 : instrAt 1228 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i1232 : instrAt 1232 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i1236 : instrAt 1236 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i1240 : instrAt 1240 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i1244 : instrAt 1244 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1248 : instrAt 1248 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x14#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1252 : instrAt 1252 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1256 : instrAt 1256 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1260 : instrAt 1260 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1264 : instrAt 1264 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x18#5) (Reg.xzr) (Reg.gpr 0x04#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1268 : instrAt 1268 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i1272 : instrAt 1272 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x15#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1276 : instrAt 1276 = some (Arm64.Instr.bCond (CondCode.CC) 0x0000000000000020#64) := by decide +kernel
theorem i1280 : instrAt 1280 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i1284 : instrAt 1284 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1288 : instrAt 1288 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1292 : instrAt 1292 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1296 : instrAt 1296 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1300 : instrAt 1300 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1304 : instrAt 1304 = some (Arm64.Instr.b 0x0000000000000170#64) := by decide +kernel
theorem i1308 : instrAt 1308 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x19#5) (Reg.gpr 0x09#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1312 : instrAt 1312 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x16#5) 0x040#12 false) := by decide +kernel
theorem i1316 : instrAt 1316 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000014#64) := by decide +kernel
theorem i1320 : instrAt 1320 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0001#16 0) := by decide +kernel
theorem i1324 : instrAt 1324 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSLV) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5)) := by decide +kernel
theorem i1328 : instrAt 1328 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x19#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1332 : instrAt 1332 = some (Arm64.Instr.condSelect (RegWidth.W64) (CondSelectOp.CSEL) (Reg.gpr 0x19#5) (Reg.gpr 0x19#5) (Reg.gpr 0x0a#5) (CondCode.CC)) := by decide +kernel
theorem i1336 : instrAt 1336 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x17#5) 0x008#12 false) := by decide +kernel
theorem i1340 : instrAt 1340 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x16#5) 0x001#12 false) := by decide +kernel
theorem i1344 : instrAt 1344 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1348 : instrAt 1348 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1c#5) 0x020#12 false) := by decide +kernel
theorem i1352 : instrAt 1352 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i1356 : instrAt 1356 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1360 : instrAt 1360 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0d#5) 0x0000000000000014#64) := by decide +kernel
theorem i1364 : instrAt 1364 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1368 : instrAt 1368 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1372 : instrAt 1372 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1376 : instrAt 1376 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1380 : instrAt 1380 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1a#5) 0x0000#16 0) := by decide +kernel
theorem i1384 : instrAt 1384 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1a#5) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1388 : instrAt 1388 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000078#64) := by decide +kernel
theorem i1392 : instrAt 1392 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x15#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1396 : instrAt 1396 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i1400 : instrAt 1400 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1404 : instrAt 1404 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1408 : instrAt 1408 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i1412 : instrAt 1412 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x03#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i1416 : instrAt 1416 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x04#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1420 : instrAt 1420 = some (Arm64.Instr.bl 0xfffffffffffffdb4#64) := by decide +kernel
theorem i1424 : instrAt 1424 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1428 : instrAt 1428 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1432 : instrAt 1432 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSRV) (Reg.gpr 0x0b#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x0a#5)) := by decide +kernel
theorem i1436 : instrAt 1436 = some (Arm64.Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0b#5) 0 0x0000000000000028#64) := by decide +kernel
theorem i1440 : instrAt 1440 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1444 : instrAt 1444 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x01#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1448 : instrAt 1448 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1452 : instrAt 1452 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1456 : instrAt 1456 = some (Arm64.Instr.bl 0xfffffffffffffa50#64) := by decide +kernel
theorem i1460 : instrAt 1460 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1464 : instrAt 1464 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0x001#12 false) := by decide +kernel
theorem i1468 : instrAt 1468 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1472 : instrAt 1472 = some (Arm64.Instr.b 0xffffffffffffffd4#64) := by decide +kernel
theorem i1476 : instrAt 1476 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i1480 : instrAt 1480 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1484 : instrAt 1484 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1488 : instrAt 1488 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1492 : instrAt 1492 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1496 : instrAt 1496 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1500 : instrAt 1500 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) 0x001#12 false) := by decide +kernel
theorem i1504 : instrAt 1504 = some (Arm64.Instr.b 0xffffffffffffff88#64) := by decide +kernel
theorem i1508 : instrAt 1508 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1512 : instrAt 1512 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1a#5) 0x0000#16 0) := by decide +kernel
theorem i1516 : instrAt 1516 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1a#5) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1520 : instrAt 1520 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000068#64) := by decide +kernel
theorem i1524 : instrAt 1524 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSRV) (Reg.gpr 0x0a#5) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5)) := by decide +kernel
theorem i1528 : instrAt 1528 = some (Arm64.Instr.tbz (RegWidth.W32) false (Reg.gpr 0x0a#5) 0 0x0000000000000038#64) := by decide +kernel
theorem i1532 : instrAt 1532 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x01#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1536 : instrAt 1536 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1540 : instrAt 1540 = some (Arm64.Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0b#5) 0x0000000000000018#64) := by decide +kernel
theorem i1544 : instrAt 1544 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x02#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i1548 : instrAt 1548 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1552 : instrAt 1552 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0b#5) 0x0001#16 0) := by decide +kernel
theorem i1556 : instrAt 1556 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1560 : instrAt 1560 = some (Arm64.Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i1564 : instrAt 1564 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1568 : instrAt 1568 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1572 : instrAt 1572 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1576 : instrAt 1576 = some (Arm64.Instr.bl 0xfffffffffffff9d8#64) := by decide +kernel
theorem i1580 : instrAt 1580 = some (Arm64.Instr.b 0x0000000000000024#64) := by decide +kernel
theorem i1584 : instrAt 1584 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1588 : instrAt 1588 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x000000000000001c#64) := by decide +kernel
theorem i1592 : instrAt 1592 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1596 : instrAt 1596 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1600 : instrAt 1600 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x02#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i1604 : instrAt 1604 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1608 : instrAt 1608 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1612 : instrAt 1612 = some (Arm64.Instr.bl 0xfffffffffffff9b4#64) := by decide +kernel
theorem i1616 : instrAt 1616 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) 0x001#12 false) := by decide +kernel
theorem i1620 : instrAt 1620 = some (Arm64.Instr.b 0xffffffffffffff98#64) := by decide +kernel
theorem i1624 : instrAt 1624 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i1628 : instrAt 1628 = some (Arm64.Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0b#5) 0x000000000000001c#64) := by decide +kernel
theorem i1632 : instrAt 1632 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x16#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i1636 : instrAt 1636 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1640 : instrAt 1640 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1644 : instrAt 1644 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x0a#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1648 : instrAt 1648 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1652 : instrAt 1652 = some (Arm64.Instr.b 0x0000000000000014#64) := by decide +kernel
theorem i1656 : instrAt 1656 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1660 : instrAt 1660 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64)) := by decide +kernel
theorem i1664 : instrAt 1664 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1668 : instrAt 1668 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64)) := by decide +kernel
theorem i1672 : instrAt 1672 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i1676 : instrAt 1676 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i1680 : instrAt 1680 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i1684 : instrAt 1684 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i1688 : instrAt 1688 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i1692 : instrAt 1692 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i1696 : instrAt 1696 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i1700 : instrAt 1700 = some (Arm64.Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

theorem enter_code : EnterCode 1216 128 where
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

theorem leave_code : LeaveCode 1676 128 where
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
