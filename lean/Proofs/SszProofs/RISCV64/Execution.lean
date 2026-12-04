import SszModels.RISCV64.Image
import SszModels.RISCV64.Program
import Proofs.RISCV64.CallResults
import Proofs.RISCV64.SailControlFlow

/-! Deterministic symbolic execution of the linked asm-ssz image.

The image is placed at `base` (the address of `ssz_encode_value`) and
`crypto_sha256` at `base + Image.shaOffset`, as the Linux runner places them.
An instruction inside an asm-ssz function executes as its listed `Op` (the
Sail decode certificates prove the listing); an instruction inside
`crypto_sha256` executes through asm-crypto's checked `checkedStep`, and only at
the instruction starts of its checked image (`shaStarts`). Every
access must be aligned and permitted, or the step fails.

`runCall` runs from a function entry until the return at call depth zero.
Calls are `jal ra` (depth + 1); returns are `c.jr ra` in asm-ssz code and the
first return of `crypto_sha256` (depth − 1). -/

namespace Ssz.RISCV64

open Crypto.RISCV64 (Addr CPU Access checkedStep)

/-- Every function with its listing. -/
def linked : List (Routine × List (Nat × Op)) := [
  (Image.ssz_encode_value, Program.ssz_encode_value),
  (Image.ssz_serialize_size, Program.ssz_serialize_size),
  (Image.ssz_serialize, Program.ssz_serialize),
  (Image.ssz_decode_value, Program.ssz_decode_value),
  (Image.ssz_deserialize_size, Program.ssz_deserialize_size),
  (Image.ssz_deserialize, Program.ssz_deserialize),
  (Image.ssz_hash_pair, Program.ssz_hash_pair),
  (Image.ssz_value_level, Program.ssz_value_level),
  (Image.ssz_child_level, Program.ssz_child_level),
  (Image.ssz_level_leaf, Program.ssz_level_leaf),
  (Image.ssz_level_root, Program.ssz_level_root),
  (Image.ssz_subtree_root, Program.ssz_subtree_root),
  (Image.ssz_progressive_root, Program.ssz_progressive_root),
  (Image.ssz_active_fields_word, Program.ssz_active_fields_word),
  (Image.ssz_hash_tree_root, Program.ssz_hash_tree_root),
  (Image.ssz_get_generalized_index, Program.ssz_get_generalized_index),
  (Image.ssz_build_proof, Program.ssz_build_proof),
  (Image.ssz_verify_merkle_proof, Program.ssz_verify_merkle_proof)]

def routineBase (base : Addr) (r : Routine) : Addr := base + BitVec.ofNat 64 r.offset

def shaBase (base : Addr) : Addr := base + BitVec.ofNat 64 Image.shaOffset

/-- The linked bytes of every routine (functions, padding and the zero table)
and the asm-crypto `crypto_sha256` image are in memory. -/
def Loaded (base : Addr) (m : Crypto.RISCV64.Memory) : Prop :=
  (∀ r ∈ Image.routines, ∀ i < r.image.size,
      m.read8 (routineBase base r + BitVec.ofNat 64 i) = r.read i) ∧
    Crypto.RISCV64.ImageLoaded (shaBase base) m

/-- The listed asm-ssz instruction at an image offset. -/
def localAt (off : Nat) : Option Op :=
  linked.findSome? fun (r, program) =>
    if r.offset ≤ off ∧ off < r.offset + r.image.size then program.lookup (off - r.offset) else none

/-- What an executed instruction does to the call depth. -/
inductive Kind
  | plain | call | ret
  deriving DecidableEq

def Op.kind (op : Op) : Kind :=
  match op.flow with
  | some (.call _) => .call
  | some .ret => .ret
  | _ => .plain

/-- One instruction of the linked program. -/
def step (base : Addr) (s : CPU) : Option (CPU × List Access × Kind) :=
  match localAt (s.pc - base).toNat with
  | some op =>
    let trace := op.accesses s
    if trace.all (Access.permitted s.mem) then some (op.step s, trace, op.kind) else none
  | none =>
    if (s.pc - shaBase base).toNat ∈ Crypto.RISCV64.SailPort.shaStarts then
      match checkedStep (shaBase base) s with
      | some (after, trace, returned) => some (after, trace, if returned then .ret else .plain)
      | none => none
    else none

/-- One executed instruction: its accesses, its call-depth effect and the state after it. -/
abbrev Event := List Access × Kind × CPU

/-- The call depth after an instruction, or `none` when it is the return at depth zero. -/
def nextDepth (depth : Nat) : Kind → Option Nat
  | .ret => if depth = 0 then none else some (depth - 1)
  | .call => some (depth + 1)
  | .plain => some depth

/-- Run until the return at depth zero. The result is the final state and the
accesses of each executed instruction, in order. -/
def runWith (next : CPU → Option (CPU × List Access × Kind)) (s : CPU) (depth : Nat) :
    Nat → Option (CPU × List Event)
  | 0 => none
  | fuel + 1 =>
    match next s with
    | none => none
    | some (after, trace, kind) =>
      match nextDepth depth kind with
      | none => some (after, [(trace, kind, after)])
      | some d => (runWith next after d fuel).map fun r => (r.1, (trace, kind, after) :: r.2)

def runCall (base : Addr) : CPU → Nat → Nat → Option (CPU × List Event) :=
  runWith (step base)

/-- More fuel never changes a finished run. -/
theorem runWith_more_fuel {next : CPU → Option (CPU × List Access × Kind)} {s : CPU} {depth fuel : Nat} {r : CPU × List Event}
    (h : runWith next s depth fuel = some r) : runWith next s depth (fuel + 1) = some r := by
  induction fuel generalizing s depth r with
  | zero => simp [runWith] at h
  | succ n ih =>
    unfold runWith at h ⊢
    cases hs : next s with
    | none => rw [hs] at h; cases h
    | some v =>
      obtain ⟨after, trace, kind⟩ := v
      simp only [hs] at h ⊢
      try dsimp only at h ⊢
      cases hd : nextDepth depth kind with
      | none => simp only [hd] at h ⊢; exact h
      | some d =>
        simp only [hd] at h ⊢
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ih hv]
        rfl

theorem runWith_fuel_le {next : CPU → Option (CPU × List Access × Kind)} {s : CPU} {depth fuel fuel' : Nat} {r : CPU × List Event}
    (h : runWith next s depth fuel = some r) (le : fuel ≤ fuel') : runWith next s depth fuel' = some r := by
  induction le with
  | refl => exact h
  | step _ ih => exact runWith_more_fuel ih

/-- A run's result does not depend on the fuel that finishes it. -/
theorem runWith_unique {next : CPU → Option (CPU × List Access × Kind)} {s : CPU} {depth f g : Nat} {r t : CPU × List Event}
    (hf : runWith next s depth f = some r) (hg : runWith next s depth g = some t) : r = t := by
  rcases Nat.le_total f g with le | le
  · have := runWith_fuel_le hf le
    rw [hg] at this
    exact (Option.some.inj this).symm
  · have := runWith_fuel_le hg le
    rw [hf] at this
    exact Option.some.inj this

/-- Each executed instruction contributes one access list, so the trace length
is the modeled instruction count, and it never exceeds the fuel. -/
theorem runWith_length {next : CPU → Option (CPU × List Access × Kind)} {s : CPU} {depth fuel : Nat} {r : CPU × List Event}
    (h : runWith next s depth fuel = some r) : r.2.length ≤ fuel := by
  induction fuel generalizing s depth r with
  | zero => simp [runWith] at h
  | succ n ih =>
    unfold runWith at h
    cases hs : next s with
    | none => rw [hs] at h; cases h
    | some v =>
      obtain ⟨after, trace, kind⟩ := v
      rw [hs] at h
      try dsimp only at h
      cases hd : nextDepth depth kind with
      | none => rw [hd] at h; cases h; simp
      | some d =>
        rw [hd] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih hv
        simp only [List.length_cons]
        omega

end Ssz.RISCV64
