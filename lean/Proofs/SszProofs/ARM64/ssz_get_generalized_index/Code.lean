import SszProofs.ARM64.ssz_get_generalized_index.Step

/-!
The decoded words of `ssz_get_generalized_index` (offset 2544, 824 bytes in
.text), by kernel computation: one `Code` fact per instruction.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem c2544 : Code 2544 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2548 : Code 2548 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2552 : Code 2552 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000018#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2556 : Code 2556 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2560 : Code 2560 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000028#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2564 : Code 2564 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2568 : Code 2568 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2572 : Code 2572 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2576 : Code 2576 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2580 : Code 2580 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2584 : Code 2584 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0e#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2588 : Code 2588 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2592 : Code 2592 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2596 : Code 2596 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2600 : Code 2600 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2604 : Code 2604 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x00000000000002bc#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2608 : Code 2608 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ExtendType.UXTX) 3)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2612 : Code 2612 (Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x03#5) 0x00000000000002c4#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2616 : Code 2616 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2620 : Code 2620 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x002#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2624 : Code 2624 (Arm64.Instr.bCond (Arm64.CondCode.LS) 0x00000000000002b8#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2628 : Code 2628 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2632 : Code 2632 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000038#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2636 : Code 2636 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2640 : Code 2640 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2644 : Code 2644 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2648 : Code 2648 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2652 : Code 2652 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x008#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2656 : Code 2656 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x00000000000002a0#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2660 : Code 2660 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0e#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2664 : Code 2664 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2668 : Code 2668 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000029c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2672 : Code 2672 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSR) 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2676 : Code 2676 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 63 62) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2680 : Code 2680 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2684 : Code 2684 (Arm64.Instr.b 0x000000000000026c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2688 : Code 2688 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) 0x002#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2692 : Code 2692 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000001c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2696 : Code 2696 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x009#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2700 : Code 2700 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000274#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2704 : Code 2704 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x06#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000038#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2708 : Code 2708 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2712 : Code 2712 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000268#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2716 : Code 2716 (Arm64.Instr.b 0xffffffffffffffc8#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2720 : Code 2720 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x06#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000038#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2724 : Code 2724 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2728 : Code 2728 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000114#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2732 : Code 2732 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2736 : Code 2736 (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.CC)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2740 : Code 2740 (Arm64.Instr.dataProc1 (Arm64.RegWidth.W64) (Arm64.DataProc1Op.CLZ) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2744 : Code 2744 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0040#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2748 : Code 2748 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2752 : Code 2752 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2756 : Code 2756 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x009#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2760 : Code 2760 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000002c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2764 : Code 2764 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2768 : Code 2768 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000240#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2772 : Code 2772 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2776 : Code 2776 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2780 : Code 2780 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2784 : Code 2784 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 5) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2788 : Code 2788 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2792 : Code 2792 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2796 : Code 2796 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2800 : Code 2800 (Arm64.Instr.b 0x000000000000007c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2804 : Code 2804 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2808 : Code 2808 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000220#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2812 : Code 2812 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x003#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2816 : Code 2816 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2820 : Code 2820 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2824 : Code 2824 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2828 : Code 2828 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) 5 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2832 : Code 2832 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2836 : Code 2836 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2840 : Code 2840 (Arm64.Instr.b 0x0000000000000054#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2844 : Code 2844 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x005#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2848 : Code 2848 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2852 : Code 2852 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2856 : Code 2856 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2860 : Code 2860 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) 8 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2864 : Code 2864 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2868 : Code 2868 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2872 : Code 2872 (Arm64.Instr.b 0x0000000000000034#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2876 : Code 2876 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2880 : Code 2880 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2884 : Code 2884 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2888 : Code 2888 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2892 : Code 2892 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0020#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2896 : Code 2896 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x11#5) 0x002#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2900 : Code 2900 (Arm64.Instr.bCond (Arm64.CondCode.HI) 0x0000000000000008#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2904 : Code 2904 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000018#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2908 : Code 2908 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2912 : Code 2912 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMULH) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2916 : Code 2916 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 5 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2920 : Code 2920 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 59) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2924 : Code 2924 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x008#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2928 : Code 2928 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2932 : Code 2932 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x004#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2936 : Code 2936 (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2940 : Code 2940 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2944 : Code 2944 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000000c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2948 : Code 2948 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSR) 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2952 : Code 2952 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 63 62) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2956 : Code 2956 (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x06#5) 0x0000000000000024#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2960 : Code 2960 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0040#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2964 : Code 2964 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2968 : Code 2968 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x07#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2972 : Code 2972 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x11#5) 0x000#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2976 : Code 2976 (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSINC) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.CondCode.EQ)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2980 : Code 2980 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2984 : Code 2984 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x06#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2988 : Code 2988 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2992 : Code 2992 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c2996 : Code 2996 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3000 : Code 3000 (Arm64.Instr.b 0xfffffffffffffe70#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3004 : Code 3004 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x009#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3008 : Code 3008 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000034#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3012 : Code 3012 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000008#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3016 : Code 3016 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3020 : Code 3020 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000144#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3024 : Code 3024 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3028 : Code 3028 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3032 : Code 3032 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 5) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3036 : Code 3036 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000018#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3040 : Code 3040 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 8 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3044 : Code 3044 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3048 : Code 3048 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3052 : Code 3052 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3056 : Code 3056 (Arm64.Instr.b 0x000000000000004c#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3060 : Code 3060 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x006#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3064 : Code 3064 (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000014#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3068 : Code 3068 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) 8 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3072 : Code 3072 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3076 : Code 3076 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3080 : Code 3080 (Arm64.Instr.b 0x0000000000000034#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3084 : Code 3084 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3088 : Code 3088 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0048#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3092 : Code 3092 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3096 : Code 3096 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3100 : Code 3100 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0020#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3104 : Code 3104 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x11#5) 0x002#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3108 : Code 3108 (Arm64.Instr.bCond (Arm64.CondCode.HI) 0x0000000000000008#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3112 : Code 3112 (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000018#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3116 : Code 3116 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3120 : Code 3120 (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMULH) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3124 : Code 3124 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 5 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3128 : Code 3128 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 59) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3132 : Code 3132 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSR) 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3136 : Code 3136 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) 63 62) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3140 : Code 3140 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3144 : Code 3144 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) 0x040#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3148 : Code 3148 (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000020#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3152 : Code 3152 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3156 : Code 3156 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3160 : Code 3160 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3164 : Code 3164 (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000010#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3168 : Code 3168 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3172 : Code 3172 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) 0x002#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3176 : Code 3176 (Arm64.Instr.b 0xffffffffffffffe0#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3180 : Code 3180 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) 1 63) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3184 : Code 3184 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x04#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3188 : Code 3188 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3192 : Code 3192 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3196 : Code 3196 (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 63 62) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3200 : Code 3200 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x07#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3204 : Code 3204 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0040#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3208 : Code 3208 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3212 : Code 3212 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x07#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3216 : Code 3216 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) 0x000#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3220 : Code 3220 (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSINC) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.CondCode.EQ)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3224 : Code 3224 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3228 : Code 3228 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x05#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3232 : Code 3232 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3236 : Code 3236 (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x06#5) 0x0000000000000038#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3240 : Code 3240 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) 0x040#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3244 : Code 3244 (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000010#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3248 : Code 3248 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0001#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3252 : Code 3252 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3256 : Code 3256 (Arm64.Instr.b 0x0000000000000024#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3260 : Code 3260 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0040#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3264 : Code 3264 (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3268 : Code 3268 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x07#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3272 : Code 3272 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) 0x000#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3276 : Code 3276 (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSINC) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.CondCode.EQ)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3280 : Code 3280 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3284 : Code 3284 (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x06#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3288 : Code 3288 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3292 : Code 3292 (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3296 : Code 3296 (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) 0x001#12 false) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3300 : Code 3300 (Arm64.Instr.b 0xfffffffffffffd44#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3304 : Code 3304 (Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x01#5) 0x0000000000000038#64) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3308 : Code 3308 (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3312 : Code 3312 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3316 : Code 3316 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3320 : Code 3320 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0012#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3324 : Code 3324 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3328 : Code 3328 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0013#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3332 : Code 3332 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3336 : Code 3336 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0014#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3340 : Code 3340 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3344 : Code 3344 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0015#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3348 : Code 3348 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3352 : Code 3352 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0016#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3356 : Code 3356 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3360 : Code 3360 (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0017#16 0) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem c3364 : Code 3364 (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

end Ssz.ARM64.ssz_get_generalized_index
