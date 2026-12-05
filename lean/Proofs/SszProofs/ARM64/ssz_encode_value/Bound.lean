import SszProofs.ARM64.ssz_encode_value.Call
import SszProofs.Reference.CallSiteEncodeLevels

/-!
The self recursion of `ssz_encode_value` with a stack grant by levels.

- `machine`: the ARM64 machine of the contract (text offset 3632, arguments ctx, node,
  slot, cursor).
- `bspec`: the contract with stack bound `encStack (encMeasure m a)` (144 bytes per
  level of the node) and callee list `["ssz_encode_value"]`; `bmachine` its machine.
- `equal_of_step`: the contract's `Equal` from one step of strong induction on
  `encMeasure` for `bspec`: `EqualAt` at an entry from `EqualAt` at every entry of
  fewer levels. The lift from the level grant to the contract's constant grant is
  `shrink_adm` and `equalAt_lift`.
-/

namespace Ssz.ARM64.ssz_encode_value

set_option maxHeartbeats 1000000

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure encStack enc_stack)

/-- Argument registers in ABI order (`desc` is a ghost). -/
def argList (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.cursor]

/-- The ARM64 machine of `ssz_encode_value`: text offset 3632. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 3632 argList

/-- The stack grant by levels. -/
@[irreducible] def levelStack (m : Bytes) (a : Args) : Nat := encStack (encMeasure m a)

/-- The contract with the stack grant by levels. -/
def bspec : Ssz.Contract.Spec Args := withStack spec levelStack ["ssz_encode_value"]

def bmachine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine bspec 3632 argList

/-- An admissible entry with a smaller stack grant `B`. -/
theorem shrink_adm {e : Env} {m : Bytes} {a : Args} {B : Nat}
    (A : Admissible 3632 (argList a) (Ssz.Layout.Builder.maxLevels * 144) (spec.readable m a) (spec.writable m a) e m)
    (hB : B ≤ Ssz.Layout.Builder.maxLevels * 144) :
    Admissible 3632 (argList a) B (spec.readable m a) (spec.writable m a) { e with stackBytes := B } m := by
  have sub : ∀ p, Contract.stack { e with stackBytes := B } p → Contract.stack e p := by
    intro p hp; unfold Contract.stack at hp ⊢; simp only at hp; rw [A.stackBytes]; omega
  exact { linked := A.linked, placed := A.placed, running := A.running, pc := A.pc, memory := A.memory,
          argRegs := A.argRegs, argFit := A.argFit, spAligned := A.spAligned, stackBytes := rfl,
          stackRoom := Nat.le_trans hB A.stackRoom,
          stackApart := fun p hp => A.stackApart p (sub p hp), dataApart := A.dataApart,
          stackPerm := fun p hp => A.stackPerm p (sub p hp), readPerm := A.readPerm, writePerm := A.writePerm }

/-- `Equal` of the contract from the induction step of `bspec`. -/
theorem equal_of_step (stB : Bytes → Args → Nat)
    (step : ∀ e m a, entry m a → bmachine.admissible e m a →
      (∀ e' m' a', encMeasure m' a' < encMeasure m a → entry m' a' → bmachine.admissible e' m' a' →
        EqualAt bspec stB bmachine e' m' a') →
      EqualAt bspec stB bmachine e m a) :
    spec.Equal .arm64 stB machine := by
  have beq : bspec.Equal .arm64 stB bmachine :=
    equal_of_induction (spec := bspec) (stepBound := stB) (M := bmachine) encMeasure step
  intro e m a he adm
  have A : Admissible 3632 (argList a) (Ssz.Layout.Builder.maxLevels * 144) (spec.readable m a) (spec.writable m a) e m :=
    adm
  have hB : levelStack m a ≤ Ssz.Layout.Builder.maxLevels * 144 := by
    have h1 := (enc_stack .arm64 he).2
    have h2 : levelStack m a = encStack (encMeasure m a) := by unfold levelStack; rfl
    have h3 : spec.stackBound .arm64 m a = Ssz.Layout.Builder.maxLevels * 144 := rfl
    rw [h2, ← h3]; exact h1
  have A' : bmachine.admissible { e with stackBytes := levelStack m a } m a := shrink_adm A hB
  have ea : EqualAt bspec stB bmachine { e with stackBytes := levelStack m a } m a := beq _ m a he A'
  have hn : ∀ c ∈ ["ssz_encode_value"], c ∈ spec.callees := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; simp [spec]
  have h3 : spec.stackBound .arm64 m a = Ssz.Layout.Builder.maxLevels * 144 := rfl
  exact equalAt_lift (spec := spec) (B := levelStack) (names := ["ssz_encode_value"]) (st := stB) (st' := stB)
    (offset := 3632) (args := argList) adm (by rw [h3]; exact hB) hn (Nat.le_refl _) ea

end Ssz.ARM64.ssz_encode_value
