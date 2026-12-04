import SszProofs.ARM64.MerkleRecBase
import SszProofs.Reference.CallSiteDecodeBounds

/-!
The self recursion of `ssz_decode_value` with a stack grant by frames.

- `machine`: the ARM64 machine of the contract (text offset 5200, arguments ctx, node,
  slot, cursor).
- `rank m a`: the recursion measure, `decRank` of the call (frames of the call:
  `max (2 levels − 2) 1 + extra`, `CallSiteDecodeBounds`).
- `levelStack m a`: `decStack` of the call, `rank × 192` bytes.
- `bspec`: the contract with stack bound `levelStack` and callee list
  `["ssz_decode_value"]`; `bmachine` its machine.
- `equal_of_step`: the contract's `Equal` from one step of strong induction on `rank`
  for `bspec`: `EqualAt` at an entry from `EqualAt` at every entry of smaller rank. The
  lift from the frame grant to the contract's constant grant (4608 bytes) is
  `shrink_adm` and `equalAt_lift`.
-/

namespace Ssz.ARM64.ssz_decode_value

set_option maxHeartbeats 1000000

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.Proofs.Reference.CallSite.DecodeBounds (decRank decStack dv_stack_spec)

/-- Argument registers in ABI order (`desc` and `room` are ghosts). -/
def argList (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.cursor]

/-- The ARM64 machine of `ssz_decode_value`: text offset 5200. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 5200 argList

/-- The recursion measure: the frames of the call. -/
def rank (m : Bytes) (a : Args) : Nat := decRank (D m a) (nodeIndex m a) (slotRef m a)

/-- The stack grant by frames. -/
@[irreducible] def levelStack (m : Bytes) (a : Args) : Nat :=
  decStack .arm64 (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) (nodeIndex m a))
    (Ssz.Proofs.Reference.CallSite.DecodeBounds.extra (D m a) (nodeIndex m a) (slotRef m a))

theorem levelStack_eq (m : Bytes) (a : Args) : levelStack m a = rank m a * 192 := by
  unfold levelStack; rfl

/-- The contract with the stack grant by frames. -/
def bspec : Ssz.Contract.Spec Args := withStack spec levelStack ["ssz_decode_value"]

def bmachine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine bspec 5200 argList

theorem levelStack_le {m : Bytes} {a : Args} (he : entry m a) :
    levelStack m a ≤ spec.stackBound .arm64 m a := by
  unfold levelStack; exact Nat.le_of_eq (dv_stack_spec .arm64 m a).symm

/-- An admissible entry with a smaller stack grant `B`. -/
theorem shrink_adm {e : Env} {m : Bytes} {a : Args} {B : Nat}
    (A : Admissible 5200 (argList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hB : B ≤ spec.stackBound .arm64 m a) :
    Admissible 5200 (argList a) B (spec.readable m a) (spec.writable m a) { e with stackBytes := B } m := by
  have sub : ∀ p, Contract.stack { e with stackBytes := B } p → Contract.stack e p := by
    intro p hp; unfold Contract.stack at hp ⊢; simp only at hp; rw [A.stackBytes]; omega
  exact { linked := A.linked, placed := A.placed, running := A.running, pc := A.pc, memory := A.memory,
          argRegs := A.argRegs, argFit := A.argFit, spAligned := A.spAligned, stackBytes := rfl,
          stackRoom := Nat.le_trans hB A.stackRoom,
          stackApart := fun p hp => A.stackApart p (sub p hp), dataApart := A.dataApart,
          stackPerm := fun p hp => A.stackPerm p (sub p hp), readPerm := A.readPerm, writePerm := A.writePerm }

/-- The induction step of `bspec`: `EqualAt` at an admissible entry from `EqualAt` at
every admissible entry of smaller rank. -/
def Step (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a →
    (∀ e' m' a', rank m' a' < rank m a → entry m' a' → bmachine.admissible e' m' a' →
      EqualAt bspec stB bmachine e' m' a') →
    EqualAt bspec stB bmachine e m a

/-- `Equal` of the contract from the induction step of `bspec`. -/
theorem equal_of_step (stB : Bytes → Args → Nat) (step : Step stB) :
    spec.Equal .arm64 stB machine := by
  have beq : bspec.Equal .arm64 stB bmachine :=
    equal_of_induction (spec := bspec) (stepBound := stB) (M := bmachine) rank step
  intro e m a he adm
  have A : Admissible 5200 (argList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m :=
    adm
  have hB := levelStack_le he
  have A' : bmachine.admissible { e with stackBytes := levelStack m a } m a := shrink_adm A hB
  have ea : EqualAt bspec stB bmachine { e with stackBytes := levelStack m a } m a := beq _ m a he A'
  have hn : ∀ c ∈ ["ssz_decode_value"], c ∈ spec.callees := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; simp [spec]
  exact equalAt_lift (spec := spec) (B := levelStack) (names := ["ssz_decode_value"]) (st := stB) (st' := stB)
    (offset := 5200) (args := argList) adm hB hn (Nat.le_refl _) ea

end Ssz.ARM64.ssz_decode_value
