import SszProofs.ARM64.Copy32

/-!
The decoded words of `ssz_verify_merkle_proof` (offset 7968, 364 bytes in
.text), by kernel computation. The function has a 224-byte frame (ENTER 128).
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem enter_code : EnterCode 7968 224 where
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

theorem leave_code : LeaveCode 8304 224 where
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

/-- `COPY32 x9, x0`: the leaf into the node. -/
theorem copy_leaf : CopyCode 8052 0#5 9#5 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  rs16 := by decide
  rs17 := by decide
  rd16 := by decide
  rd17 := by decide
  rs31 := by decide
  rd31 := by decide

/-- Bit set: `COPY32 x9, x19`, the branch node on the left. -/
theorem copy_set1 : CopyCode 8128 19#5 9#5 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  rs16 := by decide
  rs17 := by decide
  rd16 := by decide
  rd17 := by decide
  rs31 := by decide
  rd31 := by decide

/-- Bit set: `COPY32 x10, x11`, the node on the right. -/
theorem copy_set2 : CopyCode 8144 11#5 10#5 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  rs16 := by decide
  rs17 := by decide
  rd16 := by decide
  rd17 := by decide
  rs31 := by decide
  rd31 := by decide

/-- Bit clear: `COPY32 x9, x11`, the node on the left. -/
theorem copy_clear1 : CopyCode 8164 11#5 9#5 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  rs16 := by decide
  rs17 := by decide
  rd16 := by decide
  rd17 := by decide
  rs31 := by decide
  rd31 := by decide

/-- Bit clear: `COPY32 x10, x19`, the branch node on the right. -/
theorem copy_clear2 : CopyCode 8180 19#5 10#5 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  rs16 := by decide
  rs17 := by decide
  rd16 := by decide
  rd17 := by decide
  rs31 := by decide
  rd31 := by decide

/-- The checks of the index and the branch length. -/
theorem check_code :
    instrAt 7996 = some (.ldr .W64 .X64 false (x 21) (.Offset (x 2) 0#64)) ∧
    instrAt 8000 = some (.cbz .W64 false (x 21) 0x11c#64) ∧
    instrAt 8004 = some (.dataProc1 .W64 .CLZ (x 9) (x 21)) ∧
    instrAt 8008 = some (.moveWide .W64 .MOVZ (x 10) 63#16 0) ∧
    instrAt 8012 = some (.addSubShift .W64 .SUB (x 10) (x 10) (x 9) .LSL 0) ∧
    instrAt 8016 = some (.cbz .W64 false (x 10) 0x114#64) ∧
    instrAt 8020 = some (.ldr .W64 .X64 false (x 20) (.Offset (x 1) 16#64)) ∧
    instrAt 8024 = some (.addSubShift .W64 .SUBS .xzr (x 20) (x 10) .LSL 0) ∧
    instrAt 8028 = some (.bCond .NE 0x110#64) := by decide +kernel

/-- The setup before the loop. -/
theorem setup_code :
    instrAt 8032 = some (.ldr .W64 .X64 false (x 9) (.Offset (x 1) 8#64)) ∧
    instrAt 8036 = some (.addSubShift .W64 .ADD (x 19) (x 1) (x 9) .LSL 0) ∧
    instrAt 8040 = some (.logicalShift .W64 .ORR (x 22) .xzr (x 3) .LSL 0) ∧
    instrAt 8044 = some (.logicalShift .W64 .ORR (x 23) .xzr (x 4) .LSL 0) ∧
    instrAt 8048 = some (.addSubImm .W64 .ADD (x 9) .sp 184#12 false) ∧
    instrAt 8068 = some (.addSubImm .W64 .ADD (x 9) .sp 96#12 false) ∧
    instrAt 8072 = some (.moveWide .W64 .MOVZ (x 10) 88#16 0) ∧
    instrAt 8076 = some (.str .X64 (x 10) (.Offset (x 9) 0#64)) ∧
    instrAt 8080 = some (.moveWide .W64 .MOVZ (x 10) 24#16 0) ∧
    instrAt 8084 = some (.str .X64 (x 10) (.Offset (x 9) 8#64)) ∧
    instrAt 8088 = some (.moveWide .W64 .MOVZ (x 10) 64#16 0) ∧
    instrAt 8092 = some (.str .X64 (x 10) (.Offset (x 9) 16#64)) ∧
    instrAt 8096 = some (.moveWide .W64 .MOVZ (x 24) 0#16 0) := by decide +kernel

/-- The loop head and the loop body outside the copies. -/
theorem loop_code :
    instrAt 8100 = some (.addSubShift .W64 .SUBS .xzr (x 24) (x 20) .LSL 0) ∧
    instrAt 8104 = some (.bCond .CS 0x74#64) ∧
    instrAt 8108 = some (.addSubImm .W64 .ADD (x 9) .sp 120#12 false) ∧
    instrAt 8112 = some (.addSubImm .W64 .ADD (x 10) .sp 152#12 false) ∧
    instrAt 8116 = some (.addSubImm .W64 .ADD (x 11) .sp 184#12 false) ∧
    instrAt 8120 = some (.dataProc2 .W64 .LSRV (x 12) (x 21) (x 24)) ∧
    instrAt 8124 = some (.tbz .W32 false (x 12) 0 0x28#64) ∧
    instrAt 8160 = some (.b 0x24#64) ∧
    instrAt 8196 = some (.addSubImm .W64 .ADD (x 0) .sp 96#12 false) ∧
    instrAt 8200 = some (.addSubImm .W64 .ADD (x 1) .sp 184#12 false) ∧
    instrAt 8208 = some (.addSubImm .W64 .ADD (x 19) (x 19) 32#12 false) ∧
    instrAt 8212 = some (.addSubImm .W64 .ADD (x 24) (x 24) 1#12 false) ∧
    instrAt 8216 = some (.b 0xffffffffffffff8c#64) := by decide +kernel

/-- The comparison with the root and the exits. -/
theorem final_code :
    instrAt 8220 = some (.ldp .W64 false (x 9) (x 10) (.Offset .sp 184#64)) ∧
    instrAt 8224 = some (.ldp .W64 false (x 11) (x 12) (.Offset (x 22) 0#64)) ∧
    instrAt 8228 = some (.logicalShift .W64 .EOR (x 9) (x 9) (x 11) .LSL 0) ∧
    instrAt 8232 = some (.logicalShift .W64 .EOR (x 10) (x 10) (x 12) .LSL 0) ∧
    instrAt 8236 = some (.logicalShift .W64 .ORR (x 9) (x 9) (x 10) .LSL 0) ∧
    instrAt 8240 = some (.ldp .W64 false (x 10) (x 11) (.Offset .sp 200#64)) ∧
    instrAt 8244 = some (.ldp .W64 false (x 12) (x 13) (.Offset (x 22) 16#64)) ∧
    instrAt 8248 = some (.logicalShift .W64 .EOR (x 10) (x 10) (x 12) .LSL 0) ∧
    instrAt 8252 = some (.logicalShift .W64 .EOR (x 11) (x 11) (x 13) .LSL 0) ∧
    instrAt 8256 = some (.logicalShift .W64 .ORR (x 10) (x 10) (x 11) .LSL 0) ∧
    instrAt 8260 = some (.logicalShift .W64 .ORR (x 9) (x 9) (x 10) .LSL 0) ∧
    instrAt 8264 = some (.addSubImm .W64 .SUBS .xzr (x 9) 0#12 false) ∧
    instrAt 8268 = some (.condSelect .W64 .CSINC (x 9) .xzr .xzr .NE) ∧
    instrAt 8272 = some (.str .X64 (x 9) (.Offset (x 23) 0#64)) ∧
    instrAt 8276 = some (.moveWide .W64 .MOVZ (x 0) 0#16 0) ∧
    instrAt 8280 = some (.b 0x18#64) ∧
    instrAt 8284 = some (.moveWide .W64 .MOVZ (x 0) 24#16 0) ∧
    instrAt 8288 = some (.b 0x10#64) ∧
    instrAt 8292 = some (.moveWide .W64 .MOVZ (x 0) 29#16 0) ∧
    instrAt 8296 = some (.b 0x8#64) ∧
    instrAt 8300 = some (.moveWide .W64 .MOVZ (x 0) 30#16 0) := by decide +kernel

/-- Every word of the function but the BL is a plain word. -/
theorem plain_words : ∀ k, k < 91 → 7968 + 4 * k ≠ 8204 → relocations.any (·.offset == 7968 + 4 * k) = false := by
  decide +kernel

theorem plain_at (o : Nat) (h1 : 7968 ≤ o) (h2 : o < 8332) (h4 : o % 4 = 0) (h : o ≠ 8204) :
    relocations.any (·.offset == o) = false := by
  have := plain_words ((o - 7968) / 4) (by omega) (by omega)
  rwa [show 7968 + 4 * ((o - 7968) / 4) = o by omega] at this

theorem call_site : relocations.any (·.offset == 8204) = true := by decide +kernel

end Ssz.ARM64.ssz_verify_merkle_proof
