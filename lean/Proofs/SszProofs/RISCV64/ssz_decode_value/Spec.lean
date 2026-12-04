import SszProofs.RISCV64.MachineL
import SszReference.Contract.ssz_decode_value
import SszProofs.Reference.CallSiteDecodeBounds

/-! The statement layer of the RISC-V `ssz_decode_value` proof.

The routine calls itself (`DE_CHILD`, six call sites). A call uses one 192-byte frame
(`ENTER 96`), and its children use the rest of its stack. The reference measure
`decRank` (`frames`) counts the frames of a call, the call itself included, so a call
of rank `r` needs `192 × r` bytes of stack, and a child call has a smaller rank
(`CallSite.DecodeBounds.call_frames`).

So the proof is against the machine with stack bound `B` for every `B` with
`192 × rank ≤ B ≤ 4608` (`DecAt`, `DecAll`). A child call at `sp − 192` gets the bound
`B − 192`, whose region lies inside the parent's. The contract machine is the one with
`B = 4608` (`DecodeValue.decodeStack .riscv64`).

`DecStep` is the one step of the recursion: `DecAt` at one entry from `DecAt` at every
entry of a smaller rank. `decAll_of_step` and `equal_of_step` close the induction, so
what is left is `DecStep` itself (the path lemmas of the routine).

The step bound is a function of the rank only: every loop of the routine runs fewer than
2^64 times (its counter is one register) and makes at most one child call per turn. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.MachineL (Admissible EqualAt)
open Ssz.Proofs.Reference.CallSite.DecodeBounds (decRank decStack dvFrame frames extra)

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.cursor]

/-- One frame: ENTER 96. -/
def frameBytes : Nat := 192

/-- The contract machine's stack bound: 24 frames. -/
def bound : Nat := 4608

theorem bound_eq : bound = decodeStack .riscv64 := rfl

/-- The general machine with stack bound `B`. -/
def machineB (B : Nat) : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_decode_value args B readable writable

/-- The contract machine. -/
def machine : Ssz.Contract.Machine Args := machineB bound

abbrev AdmB (B : Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_decode_value (args a) B (readable m a) (writable m a) e m

/-- The recursion measure of a call: its frames (the reference `decRank`). -/
def rank (m : Bytes) (a : Args) : Nat := decRank (D m a) (nodeIndex m a) (slotRef m a)

/-- The step bound of a call of rank `r`. -/
def stepsFor (r : Nat) : Nat := 2 ^ (72 * (r + 1))

def stepBound (m : Bytes) (a : Args) : Nat := stepsFor (rank m a)

/-- What the recursion proves at one entry and one stack bound. -/
def DecAt (B : Nat) (m : Bytes) (a : Args) : Prop :=
  EqualAt spec .riscv64 stepBound (machineB B) m a

/-- Every entry of rank below `r`, at every bound that holds its frames. -/
def DecBelow (r : Nat) : Prop :=
  ∀ B m a, rank m a < r → entry m a → frameBytes * rank m a ≤ B → B ≤ bound → DecAt B m a

/-- The statement the recursion proves: every entry and every bound that holds its frames. -/
def DecAll : Prop :=
  ∀ B m a, entry m a → frameBytes * rank m a ≤ B → B ≤ bound → DecAt B m a

/-- **The step of the recursion**: `DecAt` at one entry and bound, given `DecAt` at every
entry of a smaller rank (the child calls). This is what the path lemmas prove. -/
def DecStep : Prop :=
  ∀ B m a, entry m a → frameBytes * rank m a ≤ B → B ≤ bound → DecBelow (rank m a) → DecAt B m a

/-! ## The closing argument -/

theorem decAll_of_step (h : DecStep) : DecAll := by
  suffices ∀ n, DecBelow n by
    intro B m a he hB hb
    exact this (rank m a + 1) B m a (Nat.lt_succ_self _) he hB hb
  intro n
  induction n with
  | zero => intro B m a hr; omega
  | succ n ih =>
    intro B m a hr he hB hb
    exact h B m a he hB hb fun B' m' a' hr' => ih B' m' a' (by omega)

/-- Every entry's frames fit the contract's bound. -/
theorem rank_fits {m : Bytes} {a : Args} (he : entry m a) : frameBytes * rank m a ≤ bound := by
  have h := Ssz.Proofs.Reference.CallSite.DecodeBounds.dv_stack_spec .riscv64 he
  have e1 : spec.stackBound .riscv64 m a = bound := rfl
  rw [e1] at h
  unfold decStack at h
  have e2 : dvFrame .riscv64 = frameBytes := rfl
  rw [e2] at h
  unfold rank decRank
  rw [Nat.mul_comm]; exact h

/-- **`equal` from the step.** -/
theorem equal_of_step (h : DecStep) : spec.Equal .riscv64 stepBound machine := by
  rw [MachineL.equal_iff]
  intro m a he
  exact decAll_of_step h bound m a he (rank_fits he) (Nat.le_refl _)

/-! ## Facts of the measure and the step bound -/

theorem rank_pos (m : Bytes) (a : Args) : 1 ≤ rank m a := by
  unfold rank decRank frames; omega

theorem frame_le {m : Bytes} {a : Args} {B : Nat} (hB : frameBytes * rank m a ≤ B) : frameBytes ≤ B := by
  have := rank_pos m a
  have : frameBytes * 1 ≤ frameBytes * rank m a := Nat.mul_le_mul_left _ this
  omega

/-- A child of rank below `r` at the bound `B − 192`. -/
theorem child_bound {r r' B : Nat} (hr : r' < r) (hB : frameBytes * r ≤ B) :
    frameBytes * r' ≤ B - frameBytes := by
  have : frameBytes * (r' + 1) ≤ frameBytes * r := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem stepsFor_mono {r r' : Nat} (h : r ≤ r') : stepsFor r ≤ stepsFor r' := by
  unfold stepsFor
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The budget of one call: its own instructions (fewer than 2^71) and fewer than 2^64
child calls, each with the step bound of a smaller rank, fit the step bound. -/
theorem stepsFor_split {r own k child : Nat} (hown : own ≤ 2 ^ 71) (hk : k ≤ 2 ^ 64)
    (hc : child ≤ stepsFor r) : own + k * child ≤ stepsFor (r + 1) := by
  unfold stepsFor at *
  have e : 72 * (r + 1 + 1) = 72 * (r + 1) + 72 := by omega
  rw [e, Nat.pow_add]
  have h1 : k * child ≤ 2 ^ 64 * 2 ^ (72 * (r + 1)) := Nat.mul_le_mul hk hc
  have h2 : 1 ≤ 2 ^ (72 * (r + 1)) := Nat.one_le_two_pow
  have h3 : own ≤ 2 ^ 71 * 2 ^ (72 * (r + 1)) := by
    have := Nat.mul_le_mul hown h2; rw [Nat.mul_one] at this; exact this
  have h4 : 2 ^ 64 * 2 ^ (72 * (r + 1)) + 2 ^ 71 * 2 ^ (72 * (r + 1)) ≤ 2 ^ (72 * (r + 1)) * 2 ^ 72 := by
    rw [← Nat.add_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  omega

end Ssz.RISCV64.ssz_decode_value
