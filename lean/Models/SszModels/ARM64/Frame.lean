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

/-- Offsets of the prologue and of every epilogue, RET included, given the RET offsets. -/
def frameOffsetsOf (f : FunctionEntry) (rets : List Nat) : List Nat :=
  (List.range 7).map (fun i => f.offset + 4 * i) ++
    rets.flatMap fun r => (List.range 7).map fun i => r - 24 + 4 * i

def frameOffsets (f : FunctionEntry) : List Nat := frameOffsetsOf f (retOffsets f)

def isCallee (r : Reg) : Bool :=
  match r with
  | .gpr n => 19 ≤ n.toNat && n.toNat ≤ 30
  | .sp => true
  | .xzr => false

/-- The conditions of a frame function on its prologue and on its RETs. -/
def frameHead (f : FunctionEntry) (size : Nat) (rets : List Nat) : Bool :=
  96 ≤ size && size % 16 == 0 &&
  decodedAt ((List.range 7).map fun i => f.offset + 4 * i) == some (enterSeq size) &&
  rets.all fun r =>
    decide (f.offset + 28 ≤ r - 24) && decodedAt ((List.range 6).map fun i => r - 24 + 4 * i) == some (leaveSeq size)

/-- The condition on one instruction of a frame function that is not in the prologue
or an epilogue (`frame` lists the offsets of those). -/
def frameBody (size : Nat) (frame : List Nat) (o : Nat) : Bool :=
  frame.contains o ||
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

/-- Static frame discipline of a frame function. -/
def frameChecked (f : FunctionEntry) : Bool :=
  let size := frameSizeOf f
  frameHead f size (retOffsets f) && (offsetsOf f).all (frameBody size (frameOffsets f))

/-- The frame check as first written: the body condition is applied to the
instructions outside the prologue and the epilogues. -/
def frameCheckedFiltered (f : FunctionEntry) : Bool :=
  let size := frameSizeOf f
  frameHead f size (retOffsets f) &&
  ((offsetsOf f).filter (fun o => !(frameOffsets f).contains o)).all fun o =>
    frameBody size [] o

theorem all_or_filter (l : List Nat) (c g : Nat → Bool) :
    (l.all fun o => c o || g o) = (l.filter fun o => !c o).all g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : c a <;>
      simp only [List.all_cons, List.filter_cons, h, Bool.true_or, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Bool.true_and, Bool.false_or, Bool.not_false, ih]

theorem frameBody_split (size : Nat) (fo : List Nat) (o : Nat) :
    frameBody size fo o = (fo.contains o || frameBody size [] o) := by
  cases h : fo.contains o
  · simp only [frameBody, h, Bool.false_or, List.contains_nil]
  · simp only [Bool.true_or, frameBody, h]

theorem frameChecked_eq_filtered (f : FunctionEntry) : frameChecked f = frameCheckedFiltered f := by
  have e : (offsetsOf f).all (frameBody (frameSizeOf f) (frameOffsets f)) =
      (offsetsOf f).all (fun o => (frameOffsets f).contains o || frameBody (frameSizeOf f) [] o) := by
    rw [show frameBody (frameSizeOf f) (frameOffsets f) =
      (fun o => (frameOffsets f).contains o || frameBody (frameSizeOf f) [] o) from
      funext (frameBody_split _ _)]
  simp only [frameChecked, frameCheckedFiltered, e, all_or_filter]

/-- Static discipline of one instruction of a leaf. -/
def leafBody (o : Nat) : Bool :=
  match instrAt o with
  | none => false
  | some i => !(writesOf i).any isCallee && (spRange i).isNone && !otherSpUse i

/-- Static discipline of a leaf: no write of SP or X19 to X30, no SP access. -/
def leafChecked (f : FunctionEntry) : Bool := (offsetsOf f).all leafBody

def disciplineChecked (f : FunctionEntry) : Bool :=
  if (calleesOf f).isEmpty then leafChecked f else frameChecked f

/-- Bytes of stack a function uses itself: its frame, or nothing for a leaf. -/
def ownStack (f : FunctionEntry) : Nat := if (calleesOf f).isEmpty then 0 else frameSizeOf f

/-! Checks in ranges of instructions, so that each range is its own kernel check. -/

def retRange (f : FunctionEntry) (lo n : Nat) : List Nat := (offsetsRange f lo n).filter isRet

def retBlocks (f : FunctionEntry) (lo : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => retRange f lo c ++ retBlocks f (lo + c) cs

def frameRange (f : FunctionEntry) (size : Nat) (frame : List Nat) (lo n : Nat) : Bool :=
  (offsetsRange f lo n).all (frameBody size frame)

def frameBlocks (f : FunctionEntry) (size : Nat) (frame : List Nat) (lo : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => frameRange f size frame lo c && frameBlocks f size frame (lo + c) cs

def leafRange (f : FunctionEntry) (lo n : Nat) : Bool := (offsetsRange f lo n).all leafBody

def leafBlocks (f : FunctionEntry) (lo : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => leafRange f lo c && leafBlocks f (lo + c) cs

theorem retBlocks_eq (f : FunctionEntry) (cs : List Nat) :
    ∀ lo, retBlocks f lo cs = retRange f lo cs.sum := by
  induction cs with
  | nil => intro lo; simp [retBlocks, retRange, offsetsRange]
  | cons c cs ih =>
    intro lo
    rw [retBlocks, ih, List.sum_cons, retRange, retRange, retRange, offsetsRange_add, List.filter_append]

theorem frameBlocks_eq (f : FunctionEntry) (size : Nat) (frame : List Nat) (cs : List Nat) :
    ∀ lo, frameBlocks f size frame lo cs = frameRange f size frame lo cs.sum := by
  induction cs with
  | nil => intro lo; simp [frameBlocks, frameRange, offsetsRange]
  | cons c cs ih =>
    intro lo
    rw [frameBlocks, ih, List.sum_cons, frameRange, frameRange, frameRange, offsetsRange_add, List.all_append]

theorem leafBlocks_eq (f : FunctionEntry) (cs : List Nat) :
    ∀ lo, leafBlocks f lo cs = leafRange f lo cs.sum := by
  induction cs with
  | nil => intro lo; simp [leafBlocks, leafRange, offsetsRange]
  | cons c cs ih =>
    intro lo
    rw [leafBlocks, ih, List.sum_cons, leafRange, leafRange, leafRange, offsetsRange_add, List.all_append]

theorem retOffsets_blocks (f : FunctionEntry) (cs : List Nat) (hb : f.bytes / 4 = cs.sum) :
    retOffsets f = retBlocks f 0 cs := by
  rw [retBlocks_eq]
  simp only [retOffsets, offsetsOf_eq, hb, retRange]

/-- A frame function passes when its size, its RETs, its head and each range of
instructions are checked on their own. -/
theorem frameChecked_blocks (f : FunctionEntry) (size : Nat) (rets cs : List Nat)
    (hs : frameSizeOf f = size) (hr : retOffsets f = rets) (hb : f.bytes / 4 = cs.sum)
    (hh : frameHead f size rets = true)
    (h : frameBlocks f size (frameOffsetsOf f rets) 0 cs = true) : frameChecked f = true := by
  rw [frameBlocks_eq] at h
  simp only [frameChecked, frameOffsets, hs, hr, hh, Bool.true_and, offsetsOf_eq, hb, frameRange] at h ⊢
  exact h

theorem leafChecked_blocks (f : FunctionEntry) (cs : List Nat) (hb : f.bytes / 4 = cs.sum)
    (h : leafBlocks f 0 cs = true) : leafChecked f = true := by
  rw [leafBlocks_eq] at h
  simp only [leafChecked, offsetsOf_eq, hb, leafRange] at h ⊢
  exact h

end Ssz.ARM64
