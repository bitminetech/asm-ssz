import SszReference.Layout.Buffers
import SszReference.Layout.Status
import Proofs.Borrow

/-!
The shape of an asm-ssz function contract (ARCHITECTURE.md section 8).

Each file `Contract/<function>.lean` defines one `Spec`. A `Spec` is ISA
independent: it speaks of the shared baseline memory `Crypto.Baseline.Memory`
before and after the call, and of argument values. Each ISA `equal` proof
instantiates `Spec.Equal` with its own `Machine`: the entry environment, the
admissible entry assumptions, the stack region, and the modeled execution
`exec`, which abstracts one call of the assembled function into a `Run`.

What a `Spec` fixes, by guarantee group of section 8:

- Reference behaviour: `result` (status and memory after, in terms of the
  reference), `sufficient` and `Spec.CapacityRulesOutTooSmall`, and
  `Spec.Guarantees.unchanged` with `Spec.Guarantees.writes` for the write footprint.
- State preservation: `state` and `Spec.Guarantees.rollback`.
- Memory and resource safety: `readable`, `writable` and `Spec.Guarantees.reads`.
  No asm-ssz function owns, retains or releases a resource; the borrowed
  regions are released on return, which `Spec.borrow` states for the
  concurrency proof (asm-crypto `Crypto.Baseline.BorrowScope`).
- Calls and concurrency: `callees` and `Spec.Guarantees.calls`; register and
  calling-convention preservation at return is the ISA's `Machine.returned`.
- Termination and bounds: `stackBound`, and an instruction bound that each
  ISA proof supplies as the parameter `stepBound` of `Spec.Equal`. The stack
  region is the ISA's `Machine.stack`; `Guarantees.unchanged` excludes it.
- Confidentiality: `secret`. asm-ssz requirements name no secret data; every
  byte an asm-ssz function reads is public, so `secret` is empty and every
  branch and address may depend on any input byte.
- Effects: no asm-ssz function makes an OS call, queues an action or leaves
  pending work, so the effect group holds with an empty action list; a `Run`
  records calls only to the declared callees.
-/
namespace Ssz.Contract

open Crypto.Baseline Ssz.Layout

/-- The three core ISAs. -/
inductive Isa where
  | x86_64
  | arm64
  | riscv64
  deriving DecidableEq, Repr

/-- One modeled call, abstracted by an ISA proof. Addresses in `reads` and
`writes` exclude the function's own stack, code and constants; `calls` names
each callee in order; `stack` is the most stack used, callees included;
`steps` counts modeled instructions, callees included. -/
structure Run where
  status : Nat
  after : Memory
  reads : List Address
  writes : List Address
  calls : List String
  stack : Nat
  steps : Nat

/-- An asm-ssz contract over argument values `Args`. -/
structure Spec (Args : Type) where
  /-- The symbol, without the macOS underscore. -/
  name : String
  /-- Caller must: the entry conditions over memory at entry. -/
  entry : Memory → Args → Prop
  /-- Bytes the function may read, besides its stack, code and constants. -/
  readable : Memory → Args → Address → Prop
  /-- Bytes the function may write, besides its stack (the write footprint). -/
  writable : Memory → Args → Address → Prop
  /-- Bytes of `state` arguments, unchanged on every non-zero status. -/
  state : Memory → Args → Address → Prop
  /-- The reference result: the status and the memory after the call. -/
  result : Memory → Args → Nat → Memory → Prop
  /-- The documented sufficient capacities. -/
  sufficient : Memory → Args → Prop
  /-- Secret bytes. Empty for every asm-ssz function. -/
  secret : Memory → Args → Address → Prop
  /-- Functions the function may call. -/
  callees : List String
  /-- The stack bound of each ISA, callees included. -/
  stackBound : Isa → Memory → Args → Nat

/-- One ISA's machine view of a call, supplied by each ISA proof.

- `Env`: the machine state at entry, with the load placement of the code and the
  memory authority.
- `Final`: the machine state at return.
- `admissible e m a`: the ISA entry assumptions that tie `e` to the memory `m` and
  the argument values `a`: the code loaded and executable at its base, the stack
  pointer and a stack region of the bound's size apart from the arguments and the
  code, the return address and ABI registers, read and write permissions on the
  argument buffers, and the platform mapping. It must not mention the result.
- `stack e`: the stack bytes the call may use, its own frame and its callees'.
- `exec e f run`: one terminated modeled call from `e` to `f`, and its abstraction.
- `returned e f`: the ABI at return: the return address reached, the stack pointer
  restored and the callee-saved registers kept.
- `samePublic e₁ e₂`: two entries with the same public machine state. -/
structure Machine (Args : Type) where
  Env : Type
  Final : Type
  admissible : Env → Memory → Args → Prop
  stack : Env → Address → Prop
  exec : Env → Final → Run → Prop
  returned : Env → Final → Prop
  samePublic : Env → Env → Prop

namespace Spec

variable {Args : Type}

/-- The guarantees one run must meet. `stack` is the stack region of the call, whose
bytes the call and its callees may change. -/
structure Guarantees (spec : Spec Args) (isa : Isa) (stepBound : Memory → Args → Nat)
    (stack : Address → Prop) (m : Memory) (a : Args) (run : Run) : Prop where
  /-- The status and the memory after match the reference. -/
  result : spec.result m a run.status run.after
  /-- Every write is in the footprint. -/
  writes : ∀ p ∈ run.writes, spec.writable m a p
  /-- Every read is of a readable byte or of a byte the call may write. -/
  reads : ∀ p ∈ run.reads, spec.readable m a p ∨ spec.writable m a p
  /-- No byte outside the footprint and the stack region changes. -/
  unchanged : ∀ p, ¬spec.writable m a p → ¬stack p → run.after p = m p
  /-- On a non-zero status every state byte is as it was at entry. -/
  rollback : run.status ≠ 0 → ∀ p, spec.state m a p → run.after p = m p
  /-- Only the declared callees are called. -/
  calls : ∀ c ∈ run.calls, c ∈ spec.callees
  /-- The stack bound holds. -/
  stack : run.stack ≤ spec.stackBound isa m a
  /-- The instruction bound holds. -/
  steps : run.steps ≤ stepBound m a

/-- The expected `equal` statement of one ISA: from every admissible entry state
that meets the contract's entry conditions, the modeled call terminates, every run
meets the guarantees, and the call returns under the ABI. -/
def Equal (spec : Spec Args) (isa : Isa) (stepBound : Memory → Args → Nat) (M : Machine Args) : Prop :=
  ∀ e m a, spec.entry m a → M.admissible e m a →
    (∃ f run, M.exec e f run) ∧
    ∀ f run, M.exec e f run → spec.Guarantees isa stepBound (M.stack e) m a run ∧ M.returned e f

/-- Section 8: the sufficient capacities rule out `BUFFER_TOO_SMALL`. -/
def CapacityRulesOutTooSmall (spec : Spec Args) : Prop :=
  ∀ m a s m', spec.entry m a → spec.sufficient m a → spec.result m a s m' → s ≠ Status.BUFFER_TOO_SMALL

/-- Section 8: decisions and addresses depend only on public data. Two runs
from memories that agree on every non-secret readable byte have the same
read and write addresses, calls and step count. With `secret` empty this is
the statement that the trace is a function of the readable bytes. -/
def PublicTrace (spec : Spec Args) (M : Machine Args) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂, spec.entry m₁ a → spec.entry m₂ a →
    M.admissible e₁ m₁ a → M.admissible e₂ m₂ a → M.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    M.exec e₁ f₁ r₁ → M.exec e₂ f₂ r₂ →
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧ r₁.steps = r₂.steps

/-- The borrow of one call: readable bytes shared, writable bytes exclusive. -/
def borrow (spec : Spec Args) (m : Memory) (a : Args) : BorrowScope :=
  ⟨spec.readable m a, spec.writable m a⟩

end Spec

/-- The bytes `[base, base + n)`. -/
def bytes (base n : Nat) (p : Address) : Prop := Within base n p

end Ssz.Contract
