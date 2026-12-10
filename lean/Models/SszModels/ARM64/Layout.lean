import Arm64.Trusted.ISA.Semantics
import SszModels.ARM64.Image

/-!
Decode coverage and control-flow layout of the asm-ssz ARM64 image under the
pinned imported decoder (`Arm64.decode`, code-verification@b0f729a).

`checkFunction` is a closed Boolean check. For one function of `functions` it
requires that every word from its start to its last instruction:

- decodes under the unchanged imported decoder,
- is a permitted Armv8.0-A integer instruction (`permitted`): no system call,
  hint, barrier, system register, atomic, exclusive, SIMD or floating point
  instruction, and no indirect branch other than `RET X30`,
- names no `X18` (`mentionsX18`),
- keeps every fall-through, branch and jump target inside the same function at
  an instruction start,
- calls only a function start, or `crypto_sha256` through a recorded relocation,
- forms an address (`ADR`) only of the zero hash table.

The proofs that each function passes are in `SszModels.ARM64.Decode`.
-/

namespace Ssz.ARM64

open Arm64

/-- The word at a byte offset of .text. -/
def wordAt (offset : Nat) : BitVec 32 := textWords[offset / 4]!

/-- The decoded instruction at a byte offset of .text. -/
def instrAt (offset : Nat) : Option Instr := decode (wordAt offset)

def findFunction? (name : String) : Option FunctionEntry := functions.find? (·.name == name)

/-- The function whose first instruction is at this offset. -/
def functionAt? (offset : Nat) : Option FunctionEntry := functions.find? (·.offset == offset)

def relocationAt? (offset : Nat) : Option Relocation := relocations.find? (·.offset == offset)

/-- Instruction classes that the image may use. -/
def permitted : Instr → Bool
  | .adr false .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .ret .. | .logicalShift ..
  | .addSubShift .. | .addSubExt .. | .condSelect .. | .dataProc1 .. | .dataProc2 ..
  | .dataProc3 .. | .ldr .. | .str .. | .ldp .. | .stp .. => true
  | _ => false

def regIs18 : Reg → Bool
  | .gpr n => n == 18#5
  | _ => false

def addrRegs : AddrMode → List Reg
  | .Offset r _ | .UnscaledOffset r _ | .PreIndex r _ | .PostIndex r _ => [r]
  | .RegOffset r i _ _ => [r, i]

/-- The registers an instruction of a permitted class names. -/
def regsOf : Instr → List Reg
  | .adr _ rd _ => [rd]
  | .addSubImm _ _ rd rn _ _ => [rd, rn]
  | .logicalImm _ _ rd rn _ => [rd, rn]
  | .moveWide _ _ rd _ _ => [rd]
  | .bitfield _ _ rd rn _ _ => [rd, rn]
  | .cbz _ _ rt _ => [rt]
  | .tbz _ _ rt _ _ => [rt]
  | .ret rn => [rn]
  | .logicalShift _ _ rd rn rm _ _ => [rd, rn, rm]
  | .addSubShift _ _ rd rn rm _ _ => [rd, rn, rm]
  | .addSubExt _ _ rd rn rm _ _ => [rd, rn, rm]
  | .condSelect _ _ rd rn rm _ => [rd, rn, rm]
  | .dataProc1 _ _ rd rn => [rd, rn]
  | .dataProc2 _ _ rd rn rm => [rd, rn, rm]
  | .dataProc3 _ _ rd rn rm ra => [rd, rn, rm, ra]
  | .ldr _ _ _ rt addr => rt :: addrRegs addr
  | .str _ rt addr => rt :: addrRegs addr
  | .ldp _ _ rt1 rt2 addr => rt1 :: rt2 :: addrRegs addr
  | .stp _ rt1 rt2 addr => rt1 :: rt2 :: addrRegs addr
  | _ => []

def mentionsX18 (instr : Instr) : Bool := (regsOf instr).any regIs18

/-- How control leaves one instruction. Targets are byte offsets in .text. -/
inductive Flow where
  | next
  | branch (target : Int)
  | jump (target : Int)
  | call (callee : String)
  | address (target : Int)
  | ret
  deriving DecidableEq, Repr

def flowAt (offset : Nat) : Option Flow := do
  let instr ← instrAt offset
  guard (permitted instr && !mentionsX18 instr)
  let target (d : BitVec 64) : Int := (offset : Int) + d.toInt
  match instr with
  | .b d => some (.jump (target d))
  | .bCond _ d | .cbz _ _ _ d | .tbz _ _ _ _ d => some (.branch (target d))
  | .bl d =>
    match relocationAt? offset with
    | some r => if d = 0 then some (.call r.target) else none
    | none =>
      if 0 ≤ target d then (functionAt? (target d).toNat).map fun f => .call f.name else none
  | .adr _ _ d => some (.address (target d))
  | .ret r => if r == .gpr 30#5 then some .ret else none
  | _ => some .next

/-- A local target: an instruction start inside the function. -/
def inside (f : FunctionEntry) (target : Int) : Bool :=
  decide (f.offset ≤ target) && decide (target < f.offset + f.bytes) && decide (target % 4 = 0)

def flowOk (f : FunctionEntry) (offset : Nat) : Flow → Bool
  | .next | .call _ | .address _ => inside f (offset + 4)
  | .branch t => inside f (offset + 4) && inside f t
  | .jump t => inside f t
  | .ret => true

def addressOk : Flow → Bool
  | .address t => t == (zeroHashesOffset : Int)
  | _ => true

/-- The byte offsets of the instructions of a function. -/
def offsetsOf (f : FunctionEntry) : List Nat :=
  (List.range (f.bytes / 4)).map fun i => f.offset + 4 * i

/-- The layout check of one instruction of function `f`. -/
def checkOffset (f : FunctionEntry) (offset : Nat) : Bool :=
  match flowAt offset with
  | none => false
  | some flow => flowOk f offset flow && addressOk flow

/-- The callee of one instruction, if it is a call. -/
def calleeAt (offset : Nat) : Option String :=
  match flowAt offset with
  | some (.call callee) => some callee
  | _ => none

/-- The alignment and size conditions of a function. -/
def headerOk (f : FunctionEntry) : Bool :=
  f.offset % 16 == 0 && f.bytes % 4 == 0 && 0 < f.bytes

def checkFunction (f : FunctionEntry) : Bool :=
  headerOk f && (offsetsOf f).all (checkOffset f)

/-- The callees of a function, in instruction order. -/
def calleesOf (f : FunctionEntry) : List String :=
  (offsetsOf f).filterMap calleeAt

/-- The byte offsets of `n` instructions of `f` from instruction index `lo`. -/
def offsetsRange (f : FunctionEntry) (lo n : Nat) : List Nat :=
  (List.range' lo n).map fun i => f.offset + 4 * i

/-- The layout check of `n` instructions of `f` from instruction index `lo`. -/
def checkRange (f : FunctionEntry) (lo n : Nat) : Bool :=
  (offsetsRange f lo n).all (checkOffset f)

/-- The callees of `n` instructions of `f` from instruction index `lo`. -/
def calleesRange (f : FunctionEntry) (lo n : Nat) : List String :=
  (offsetsRange f lo n).filterMap calleeAt

/-- Consecutive ranges of the given sizes from instruction index `lo`. -/
def checkBlocks (f : FunctionEntry) (lo : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => checkRange f lo c && checkBlocks f (lo + c) cs

def calleesBlocks (f : FunctionEntry) (lo : Nat) : List Nat → List String
  | [] => []
  | c :: cs => calleesRange f lo c ++ calleesBlocks f (lo + c) cs

theorem offsetsOf_eq (f : FunctionEntry) : offsetsOf f = offsetsRange f 0 (f.bytes / 4) := by
  simp only [offsetsOf, offsetsRange, List.range_eq_range']

theorem offsetsRange_add (f : FunctionEntry) (lo m n : Nat) :
    offsetsRange f lo (m + n) = offsetsRange f lo m ++ offsetsRange f (lo + m) n := by
  simp only [offsetsRange, ← List.map_append, List.range'_append_1]

theorem checkRange_add (f : FunctionEntry) (lo m n : Nat) :
    checkRange f lo (m + n) = (checkRange f lo m && checkRange f (lo + m) n) := by
  simp only [checkRange, offsetsRange_add, List.all_append]

theorem calleesRange_add (f : FunctionEntry) (lo m n : Nat) :
    calleesRange f lo (m + n) = calleesRange f lo m ++ calleesRange f (lo + m) n := by
  simp only [calleesRange, offsetsRange_add, List.filterMap_append]

theorem checkBlocks_eq (f : FunctionEntry) (cs : List Nat) :
    ∀ lo, checkBlocks f lo cs = checkRange f lo cs.sum := by
  induction cs with
  | nil => intro lo; simp [checkBlocks, checkRange, offsetsRange]
  | cons c cs ih =>
    intro lo
    rw [checkBlocks, ih, List.sum_cons, checkRange_add]

theorem calleesBlocks_eq (f : FunctionEntry) (cs : List Nat) :
    ∀ lo, calleesBlocks f lo cs = calleesRange f lo cs.sum := by
  induction cs with
  | nil => intro lo; simp [calleesBlocks, calleesRange, offsetsRange]
  | cons c cs ih =>
    intro lo
    rw [calleesBlocks, ih, List.sum_cons, calleesRange_add]

/-- A function whose instruction count is the sum of the sizes passes the layout check
when its header and each range does. Each range can be its own kernel check. -/
theorem checkFunction_blocks (f : FunctionEntry) (cs : List Nat) (hb : f.bytes / 4 = cs.sum)
    (hh : headerOk f = true) (h : checkBlocks f 0 cs = true) : checkFunction f = true := by
  rw [checkBlocks_eq] at h
  simp only [checkFunction, hh, Bool.true_and, offsetsOf_eq, hb, checkRange] at h ⊢
  exact h

theorem calleesOf_blocks (f : FunctionEntry) (cs : List Nat) (hb : f.bytes / 4 = cs.sum) :
    calleesOf f = calleesBlocks f 0 cs := by
  rw [calleesBlocks_eq]
  simp only [calleesOf, offsetsOf_eq, hb, calleesRange]

/-- The allowed calls of include/ssz.inc, as (caller, callee). -/
def allowedCalls : List (String × String) := [
  ("ssz_serialize", "ssz_encode_value"), ("ssz_serialize_size", "ssz_encode_value"),
  ("ssz_encode_value", "ssz_encode_value"),
  ("ssz_deserialize", "ssz_decode_value"), ("ssz_deserialize_size", "ssz_decode_value"),
  ("ssz_decode_value", "ssz_decode_value"),
  ("ssz_hash_tree_root", "ssz_value_level"), ("ssz_hash_tree_root", "ssz_level_root"),
  ("ssz_build_proof", "ssz_value_level"), ("ssz_build_proof", "ssz_child_level"),
  ("ssz_build_proof", "ssz_subtree_root"), ("ssz_build_proof", "ssz_progressive_root"),
  ("ssz_build_proof", "ssz_active_fields_word"),
  ("ssz_level_root", "ssz_subtree_root"), ("ssz_level_root", "ssz_hash_pair"),
  ("ssz_level_root", "ssz_progressive_root"), ("ssz_level_root", "ssz_active_fields_word"),
  ("ssz_progressive_root", "ssz_subtree_root"), ("ssz_progressive_root", "ssz_hash_pair"),
  ("ssz_subtree_root", "ssz_level_leaf"), ("ssz_subtree_root", "ssz_hash_pair"),
  ("ssz_level_leaf", "ssz_child_level"), ("ssz_level_leaf", "ssz_level_root"),
  ("ssz_child_level", "ssz_value_level"),
  ("ssz_hash_pair", "crypto_sha256"), ("ssz_verify_merkle_proof", "crypto_sha256")]

/-- Every call of the image is an allowed call. -/
def callsAllowed : Bool :=
  functions.all fun f => (calleesOf f).all fun callee => allowedCalls.contains (f.name, callee)

/-- Functions are in offset order, do not overlap, and end before the zero hash table. -/
def functionsDisjoint : List FunctionEntry → Bool
  | f :: g :: rest => decide (f.offset + f.bytes ≤ g.offset) && functionsDisjoint (g :: rest)
  | [f] => decide (f.offset + f.bytes ≤ zeroHashesOffset)
  | [] => true

/-- Each relocation is inside a function. -/
def relocationsInside : Bool :=
  relocations.all fun r => functions.any fun f => inside f r.offset

end Ssz.ARM64
