import SszModels.RISCV64.Image
import SszModels.RISCV64.Program

/-! Static frame and register discipline of every linked function.

Checked by the kernel on the listing (which the Sail certificates prove):

- A function with a frame of `F` bytes starts with `addi sp, sp, -F` and ends
  with `addi sp, sp, F; c.jr ra`. These are the only instructions that write
  `sp`, and the final `c.jr ra` is the only return. `ssz_value_level` has no
  frame and never writes `sp`.
- Every access through `sp` lies inside `[sp, sp + F)` and is aligned to its width.
- The prologue stores `ra, s1, …, s10` to the 11 save slots `F − 96 + 8k` and the
  epilogue loads the same registers from the same slots. No other instruction
  stores to a save slot through `sp`.
- No instruction writes `s0`, `s11`, `gp` or `tp`.

The dynamic statement (register preservation along every execution, including
stores through pointers that alias the frame) is not proved here. -/

namespace Ssz.RISCV64.Frame

open Ssz.RISCV64
open Crypto.RISCV64 (Reg Addr Width)

/-- The register an instruction writes, if any. -/
def Op.dst : Op → Option Reg
  | .base (.scalar ⟨op, _⟩) =>
    match op with
    | .add d _ _ | .addw d _ _ | .and d _ _ | .or d _ _ | .xor d _ _ => some d
    | .addi d _ _ | .andi d _ _ | .slli d _ _ | .srli d _ _ => some d
    | .slliw d _ _ | .srliw d _ _ | .auipc d _ | .load _ d _ _ => some d
    | _ => none
  | .base (.sub d _ _) | .base (.lui d _) | .base (.jal d _) => some d
  | .alu _ d _ _ | .alui _ d _ _ | .mul _ d _ _ | .divu d _ _ | .remu d _ _ | .lwu d _ _ => some d
  | _ => none

/-- A data access through `sp`: (offset, bytes, is a store). -/
def Op.spAccess : Op → Option (Addr × Nat × Bool)
  | .base (.scalar ⟨.load w _ 2 imm, _⟩) => some (imm, w.bytes, false)
  | .base (.scalar ⟨.store w _ 2 imm, _⟩) => some (imm, w.bytes, true)
  | .lwu _ 2 imm => some (imm, 4, false)
  | _ => none

/-- The saved registers in slot order: ra, s1, s2, …, s10. -/
def saved : List Reg := [1, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26]

def isRet (op : Op) : Bool := op == .base (.scalar ⟨.ret, 2⟩)

def addSp (op : Op) (delta : Addr) : Bool := op == .base (.scalar ⟨.addi 2 2 delta, 2⟩)

def prologue (F : Nat) : List Op :=
  .base (.scalar ⟨.addi 2 2 (-(BitVec.ofNat 64 F)), 2⟩) ::
    (saved.zipIdx.map fun (r, k) => .base (.scalar ⟨.store .double r 2 (BitVec.ofNat 64 (F - 96 + 8 * k)), 2⟩))

def epilogue (F : Nat) : List Op :=
  (saved.zipIdx.map fun (r, k) => .base (.scalar ⟨.load .double r 2 (BitVec.ofNat 64 (F - 96 + 8 * k)), 2⟩)) ++
    [.base (.scalar ⟨.addi 2 2 (BitVec.ofNat 64 F), 2⟩), .base (.scalar ⟨.ret, 2⟩)]

def inSlot (F : Nat) (off : Addr) : Bool := F - 96 ≤ off.toNat && off.toNat < F

def Disciplined (program : List (Nat × Op)) (F : Nat) : Bool :=
  let ops := program.map Prod.snd
  let n := ops.length
  let spWrites := (ops.zipIdx.filter fun (op, _) => Op.dst op == some 2).map Prod.snd
  let rets := (ops.zipIdx.filter fun (op, _) => isRet op).map Prod.snd
  -- shape of entry and exit
  (if F = 0 then spWrites = [] && rets = [n - 1]
   else ops.take 12 == prologue F && ops.drop (n - 13) == epilogue F &&
     spWrites == [0, n - 2] && rets == [n - 1]) &&
  -- stack accesses stay in the frame and are aligned
  ops.all (fun op => match Op.spAccess op with
    | some (off, w, _) => off.toNat + w ≤ F && off.toNat % w == 0
    | none => true) &&
  -- save slots are written only by the prologue
  (ops.zipIdx.all fun (op, i) => match Op.spAccess op with
    | some (off, _, true) => !(F ≠ 0 && inSlot F off) || i < 12
    | _ => true) &&
  -- s0, s11, gp and tp are never written
  ops.all (fun op => match Op.dst op with
    | some r => r != 8 && r != 27 && r != 3 && r != 4
    | none => true)

set_option maxRecDepth 100000

theorem encode_value : Disciplined Program.ssz_encode_value 144 = true := by decide +kernel
theorem serialize_size : Disciplined Program.ssz_serialize_size 144 = true := by decide +kernel
theorem serialize : Disciplined Program.ssz_serialize 144 = true := by decide +kernel
theorem decode_value : Disciplined Program.ssz_decode_value 192 = true := by decide +kernel
theorem deserialize_size : Disciplined Program.ssz_deserialize_size 160 = true := by decide +kernel
theorem deserialize : Disciplined Program.ssz_deserialize 160 = true := by decide +kernel
theorem hash_pair : Disciplined Program.ssz_hash_pair 96 = true := by decide +kernel
theorem value_level : Disciplined Program.ssz_value_level 0 = true := by decide +kernel
theorem child_level : Disciplined Program.ssz_child_level 128 = true := by decide +kernel
theorem level_leaf : Disciplined Program.ssz_level_leaf 96 = true := by decide +kernel
theorem level_root : Disciplined Program.ssz_level_root 144 = true := by decide +kernel
theorem subtree_root : Disciplined Program.ssz_subtree_root 128 = true := by decide +kernel
theorem progressive_root : Disciplined Program.ssz_progressive_root 144 = true := by decide +kernel
theorem active_fields_word : Disciplined Program.ssz_active_fields_word 0 = true := by decide +kernel
theorem hash_tree_root : Disciplined Program.ssz_hash_tree_root 128 = true := by decide +kernel
theorem get_generalized_index : Disciplined Program.ssz_get_generalized_index 96 = true := by
  decide +kernel
theorem build_proof : Disciplined Program.ssz_build_proof 208 = true := by decide +kernel
theorem verify_merkle_proof : Disciplined Program.ssz_verify_merkle_proof 224 = true := by
  decide +kernel

end Ssz.RISCV64.Frame
