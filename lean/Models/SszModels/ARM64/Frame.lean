import SszModels.ARM64.Layout

/-!
Static frame discipline of every asm-ssz ARM64 function, checked on the decoded
image by closed kernel computations.

A function with calls (a frame function) starts with the ENTER sequence of
asm/core/arm64/ssz.s for one frame size `96 + N`:

    stp x29, x30, [sp, #-(96 + N)]!
    mov x29, sp
    stp x19, x20, [sp, #16] ... stp x27, x28, [sp, #80]

and every RET follows the LEAVE sequence for the same size. Between them no
instruction writes SP or X29, no load writes X29 or X30, and every
SP-relative store lands in the locals `[sp + 96, sp + 96 + N)`. BL writes X30;
LEAVE restores it.

A function without calls (a leaf) writes none of SP, X19 to X30, and makes
no SP-relative access.

These are facts about the instruction words. The execution lemmas in
`SszProofs.ARM64` turn them into register and stack guarantees.
-/

namespace Ssz.ARM64

open Arm64

def x (n : Nat) : Reg := .gpr (BitVec.ofNat 5 n)

/-- The registers an instruction of a permitted class writes, including a
writeback base. BL also writes X30. -/
def writesOf : Instr → List Reg
  | .adr _ rd _ | .addSubImm _ _ rd _ _ _ | .logicalImm _ _ rd _ _ | .moveWide _ _ rd _ _
  | .bitfield _ _ rd _ _ _ | .logicalShift _ _ rd _ _ _ _ | .addSubShift _ _ rd _ _ _ _
  | .addSubExt _ _ rd _ _ _ _ | .condSelect _ _ rd _ _ _ | .dataProc1 _ _ rd _
  | .dataProc2 _ _ rd _ _ | .dataProc3 _ _ rd _ _ _ => [rd]
  | .bl _ => [x 30]
  | .ldr _ _ _ rt (.PreIndex b _) | .ldr _ _ _ rt (.PostIndex b _) => [rt, b]
  | .ldr _ _ _ rt _ => [rt]
  | .ldp _ _ r1 r2 (.PreIndex b _) | .ldp _ _ r1 r2 (.PostIndex b _) => [r1, r2, b]
  | .ldp _ _ r1 r2 _ => [r1, r2]
  | .str _ _ (.PreIndex b _) | .str _ _ (.PostIndex b _)
  | .stp _ _ _ (.PreIndex b _) | .stp _ _ _ (.PostIndex b _) => [b]
  | _ => []

/-- The SP-relative byte range `[lo, hi)` a load or store touches, if any. -/
def spRange : Instr → Option (Bool × Int × Int)
  | .str sz _ (.Offset .sp o) | .str sz _ (.UnscaledOffset .sp o) => some (true, o.toInt, o.toInt + sz.bytes)
  | .stp .W64 _ _ (.Offset .sp o) => some (true, o.toInt, o.toInt + 16)
  | .stp .W32 _ _ (.Offset .sp o) => some (true, o.toInt, o.toInt + 8)
  | .ldr _ sz _ _ (.Offset .sp o) | .ldr _ sz _ _ (.UnscaledOffset .sp o) => some (false, o.toInt, o.toInt + sz.bytes)
  | .ldp .W64 _ _ _ (.Offset .sp o) => some (false, o.toInt, o.toInt + 16)
  | .ldp .W32 _ _ _ (.Offset .sp o) => some (false, o.toInt, o.toInt + 8)
  | _ => none

/-- Any other use of SP as a base: writeback or register offset. -/
def otherSpUse : Instr → Bool
  | .str _ _ (.PreIndex .sp _) | .str _ _ (.PostIndex .sp _) | .str _ _ (.RegOffset .sp _ _ _)
  | .ldr _ _ _ _ (.PreIndex .sp _) | .ldr _ _ _ _ (.PostIndex .sp _) | .ldr _ _ _ _ (.RegOffset .sp _ _ _)
  | .stp _ _ _ (.PreIndex .sp _) | .stp _ _ _ (.PostIndex .sp _)
  | .ldp _ _ _ _ (.PreIndex .sp _) | .ldp _ _ _ _ (.PostIndex .sp _) => true
  | _ => false

def enterSeq (size : Nat) : List Instr := [
  .stp .W64 (x 29) (x 30) (.PreIndex .sp (0 - BitVec.ofNat 64 size)),
  .addSubImm .W64 .ADD (x 29) .sp 0#12 false,
  .stp .W64 (x 19) (x 20) (.Offset .sp 16), .stp .W64 (x 21) (x 22) (.Offset .sp 32),
  .stp .W64 (x 23) (x 24) (.Offset .sp 48), .stp .W64 (x 25) (x 26) (.Offset .sp 64),
  .stp .W64 (x 27) (x 28) (.Offset .sp 80)]

def leaveSeq (size : Nat) : List Instr := [
  .ldp .W64 false (x 27) (x 28) (.Offset .sp 80), .ldp .W64 false (x 25) (x 26) (.Offset .sp 64),
  .ldp .W64 false (x 23) (x 24) (.Offset .sp 48), .ldp .W64 false (x 21) (x 22) (.Offset .sp 32),
  .ldp .W64 false (x 19) (x 20) (.Offset .sp 16),
  .ldp .W64 false (x 29) (x 30) (.PostIndex .sp (BitVec.ofNat 64 size))]

def decodedAt (offsets : List Nat) : Option (List Instr) := offsets.mapM instrAt

/-- The frame size of a frame function: the pre-index amount of its first STP. -/
def frameSizeOf (f : FunctionEntry) : Nat :=
  match instrAt f.offset with
  | some (.stp .W64 _ _ (.PreIndex .sp o)) => (0 - o).toNat
  | _ => 0

def isRet (offset : Nat) : Bool :=
  match instrAt offset with
  | some (.ret _) => true
  | _ => false

def retOffsets (f : FunctionEntry) : List Nat := (offsetsOf f).filter isRet

/-- Offsets of the prologue and of every epilogue, RET included. -/
def frameOffsets (f : FunctionEntry) : List Nat :=
  (List.range 7).map (fun i => f.offset + 4 * i) ++
    (retOffsets f).flatMap fun r => (List.range 7).map fun i => r - 24 + 4 * i

def isCallee (r : Reg) : Bool :=
  match r with
  | .gpr n => 19 ≤ n.toNat && n.toNat ≤ 30
  | .sp => true
  | .xzr => false

/-- Static frame discipline of a frame function. -/
def frameChecked (f : FunctionEntry) : Bool :=
  let size := frameSizeOf f
  96 ≤ size && size % 16 == 0 &&
  decodedAt ((List.range 7).map fun i => f.offset + 4 * i) == some (enterSeq size) &&
  (retOffsets f).all (fun r =>
    decide (f.offset + 28 ≤ r - 24) && decodedAt ((List.range 6).map fun i => r - 24 + 4 * i) == some (leaveSeq size)) &&
  ((offsetsOf f).filter (fun o => !(frameOffsets f).contains o)).all fun o =>
    match instrAt o with
    | none => false
    | some i =>
      !(writesOf i).any (fun r => r == .sp || r == x 29) &&
      (match i with | .ldr .. | .ldp .. => !(writesOf i).contains (x 30) | _ => true) &&
      !otherSpUse i &&
      match spRange i with
      | some (true, lo, hi) => decide (96 ≤ lo) && decide (hi ≤ size)
      | some (false, lo, hi) => decide (0 ≤ lo) && decide (hi ≤ size)
      | none => true

/-- Static discipline of a leaf: no write of SP or X19 to X30, no SP access. -/
def leafChecked (f : FunctionEntry) : Bool :=
  (offsetsOf f).all fun o =>
    match instrAt o with
    | none => false
    | some i => !(writesOf i).any isCallee && (spRange i).isNone && !otherSpUse i

def disciplineChecked (f : FunctionEntry) : Bool :=
  if (calleesOf f).isEmpty then leafChecked f else frameChecked f

/-- Bytes of stack a function uses itself: its frame, or nothing for a leaf. -/
def ownStack (f : FunctionEntry) : Nat := if (calleesOf f).isEmpty then 0 else frameSizeOf f

end Ssz.ARM64
