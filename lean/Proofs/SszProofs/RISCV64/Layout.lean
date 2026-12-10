import SszModels.RISCV64.Image
import SszModels.RISCV64.Program

/-! Control-flow closure of every linked function.

For each function the listed instructions are checked to form a closed
control-flow graph inside the function:

- every instruction has a modeled flow (`Op.flow` is defined);
- every fall-through, branch and jump target is a listed instruction start of
  the same function, so control never leaves the function except by a call or
  a return;
- every call is a `jal ra` whose target is the start of the callee that
  `Image.calls` records for that site (a local function or `crypto_sha256`);
- every return is `c.jr ra` (`jalr x0, 0(ra)`).

These facts are checked by the kernel on the generated listing, whose entries
the Sail decode certificates prove. -/

namespace Ssz.RISCV64.Layout

open Ssz.RISCV64

/-- Linked offset of a callee name. -/
def calleeOffset (name : String) : Option Nat :=
  if name = "crypto_sha256" then some Image.shaOffset
  else (Image.functions.find? (·.name = name)).map (·.offset)

/-- The call sites of a routine: (offset in routine, callee). -/
def callsOf (r : Routine) : List (Nat × String) :=
  Image.calls.filterMap fun (caller, off, callee) => if caller = r.name then some (off, callee) else none

def isStart (program : List (Nat × Op)) (off : Int) : Bool :=
  program.any fun p => (p.1 : Int) = off

/-- One site meets the closure rules. -/
def siteOk (r : Routine) (program : List (Nat × Op)) (site : Nat × Op) : Bool :=
  let (off, op) := site
  let after : Int := off + op.width
  match op.flow with
  | none => false
  | some .next => isStart program after
  | some (.branch d) => isStart program after && isStart program (off + d)
  | some (.jump d) => isStart program (off + d)
  | some (.call d) =>
    isStart program after &&
      (callsOf r).any fun (o, callee) =>
        o = off && match calleeOffset callee with
          | some target => (r.offset : Int) + off + d = target
          | none => false
  | some .ret => op = .base (.scalar ⟨.ret, 2⟩)

/-- The routine's calls are exactly the `jal ra` sites of its listing. -/
def callSites (program : List (Nat × Op)) : List Nat :=
  program.filterMap fun (off, op) => match op.flow with
    | some (.call _) => some off
    | _ => none

def closed (r : Routine) (program : List (Nat × Op)) : Bool :=
  program.all (siteOk r program) && callSites program == (callsOf r).map Prod.fst &&
    isStart program 0

def Closed (r : Routine) (program : List (Nat × Op)) : Prop := closed r program = true

instance (r : Routine) (program : List (Nat × Op)) : Decidable (Closed r program) :=
  inferInstanceAs (Decidable (closed r program = true))

set_option maxRecDepth 100000

theorem encode_value : Closed Image.ssz_encode_value Program.ssz_encode_value := by decide +kernel
theorem serialize_size : Closed Image.ssz_serialize_size Program.ssz_serialize_size := by decide +kernel
theorem serialize : Closed Image.ssz_serialize Program.ssz_serialize := by decide +kernel
theorem decode_value : Closed Image.ssz_decode_value Program.ssz_decode_value := by decide +kernel
theorem deserialize_size : Closed Image.ssz_deserialize_size Program.ssz_deserialize_size := by decide +kernel
theorem deserialize : Closed Image.ssz_deserialize Program.ssz_deserialize := by decide +kernel
theorem hash_pair : Closed Image.ssz_hash_pair Program.ssz_hash_pair := by decide +kernel
theorem value_level : Closed Image.ssz_value_level Program.ssz_value_level := by decide +kernel
theorem child_level : Closed Image.ssz_child_level Program.ssz_child_level := by decide +kernel
theorem level_leaf : Closed Image.ssz_level_leaf Program.ssz_level_leaf := by decide +kernel
theorem level_root : Closed Image.ssz_level_root Program.ssz_level_root := by decide +kernel
theorem subtree_root : Closed Image.ssz_subtree_root Program.ssz_subtree_root := by decide +kernel
theorem progressive_root : Closed Image.ssz_progressive_root Program.ssz_progressive_root := by decide +kernel
theorem active_fields_word : Closed Image.ssz_active_fields_word Program.ssz_active_fields_word := by decide +kernel
theorem hash_tree_root : Closed Image.ssz_hash_tree_root Program.ssz_hash_tree_root := by decide +kernel
theorem get_generalized_index :
    Closed Image.ssz_get_generalized_index Program.ssz_get_generalized_index := by decide +kernel
theorem build_proof : Closed Image.ssz_build_proof Program.ssz_build_proof := by decide +kernel
theorem verify_merkle_proof :
    Closed Image.ssz_verify_merkle_proof Program.ssz_verify_merkle_proof := by decide +kernel

end Ssz.RISCV64.Layout
