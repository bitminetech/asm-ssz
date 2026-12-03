import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 7400 to 7620 (labels 30 to 36), each checked
by the kernel.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i7400 : instrAt 7400 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) 0x000#12 false) := by decide +kernel
theorem i7404 : instrAt 7404 = some (Arm64.Instr.condSelect (RegWidth.W64) (CondSelectOp.CSINC) (Reg.gpr 0x0b#5) (Reg.xzr) (Reg.xzr) (CondCode.NE)) := by decide +kernel
theorem i7408 : instrAt 7408 = some (Arm64.Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 63 62) := by decide +kernel
theorem i7412 : instrAt 7412 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i7416 : instrAt 7416 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x14#5) (Reg.gpr 0x17#5) 0x0a0#12 false) := by decide +kernel
theorem i7420 : instrAt 7420 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7424 : instrAt 7424 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7428 : instrAt 7428 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i7432 : instrAt 7432 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7436 : instrAt 7436 = some (Arm64.Instr.bl 0xfffffffffffff5d4#64) := by decide +kernel
theorem i7440 : instrAt 7440 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x17#5) 0x100#12 false) := by decide +kernel
theorem i7444 : instrAt 7444 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7448 : instrAt 7448 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x100#12 false) := by decide +kernel
theorem i7452 : instrAt 7452 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7456 : instrAt 7456 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1b#5) 0x0000#16 0) := by decide +kernel
theorem i7460 : instrAt 7460 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7464 : instrAt 7464 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000170#64) := by decide +kernel
theorem i7468 : instrAt 7468 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000030#64)) := by decide +kernel
theorem i7472 : instrAt 7472 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000070#64) := by decide +kernel
theorem i7476 : instrAt 7476 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x001#12 false) := by decide +kernel
theorem i7480 : instrAt 7480 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSRV) (Reg.gpr 0x0b#5) (Reg.gpr 0x18#5) (Reg.gpr 0x09#5)) := by decide +kernel
theorem i7484 : instrAt 7484 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) 0x001#12 false) := by decide +kernel
theorem i7488 : instrAt 7488 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7492 : instrAt 7492 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i7496 : instrAt 7496 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 0x018#12 false) := by decide +kernel
theorem i7500 : instrAt 7500 = some (Arm64.Instr.tbz (RegWidth.W32) true (Reg.gpr 0x0b#5) 0 0x0000000000000020#64) := by decide +kernel
theorem i7504 : instrAt 7504 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i7508 : instrAt 7508 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0d#5) 0x000000000000004c#64) := by decide +kernel
theorem i7512 : instrAt 7512 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000038#64)) := by decide +kernel
theorem i7516 : instrAt 7516 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x0c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7520 : instrAt 7520 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x0c#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7524 : instrAt 7524 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.xzr) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x0c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7528 : instrAt 7528 = some (Arm64.Instr.b 0x0000000000000038#64) := by decide +kernel
theorem i7532 : instrAt 7532 = some (Arm64.Instr.cbz (RegWidth.W64) true (Reg.gpr 0x09#5) 0x0000000000000180#64) := by decide +kernel
theorem i7536 : instrAt 7536 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i7540 : instrAt 7540 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0d#5) 0x0000000000000124#64) := by decide +kernel
theorem i7544 : instrAt 7544 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i7548 : instrAt 7548 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000028#64)) := by decide +kernel
theorem i7552 : instrAt 7552 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i7556 : instrAt 7556 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7560 : instrAt 7560 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7564 : instrAt 7564 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i7568 : instrAt 7568 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7572 : instrAt 7572 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x04#5) (Reg.xzr) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7576 : instrAt 7576 = some (Arm64.Instr.bl 0xfffffffffffff988#64) := by decide +kernel
theorem i7580 : instrAt 7580 = some (Arm64.Instr.b 0x00000000000000fc#64) := by decide +kernel
theorem i7584 : instrAt 7584 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7588 : instrAt 7588 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i7592 : instrAt 7592 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000028#64)) := by decide +kernel
theorem i7596 : instrAt 7596 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i7600 : instrAt 7600 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i7604 : instrAt 7604 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i7608 : instrAt 7608 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i7612 : instrAt 7612 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i7616 : instrAt 7616 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i7620 : instrAt 7620 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0b#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel

end Ssz.ARM64.ssz_build_proof
