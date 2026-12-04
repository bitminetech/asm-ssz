import SszProofs.RISCV64.Machine

/-! The general RISC-V contract machine of asm-ssz: it admits local callers and recursion.

`Machine.Admissible` asks the entry return address to lie outside the linked image
(`raOutside`). A local `jal ra` puts a return address inside the image, so no `equal`
proved against `Machine` applies to a call from another asm-ssz function. The general
machine drops that field and keeps every other one:

- `Admissible`: the fields of `Machine.Admissible` without `raOutside`. The return
  address must still be even (`raEven`): the return `c.jr ra` needs it.
- `Exec`: one finished call. It is `Machine.Exec`: the symbolic run `runCall` from depth
  0 and the Sail hart loop `sailCall` from depth 0 both stop at the first return at call
  depth 0 (calls `jal ra` count up, returns count down). The end of a call is decided by
  the call depth, never by the address, so an inner call that returns to the same
  address as the outer one (recursion) does not end the outer call.
- `Returned`, `SamePublic`: as in `Machine`.
- `machine`: the `Ssz.Contract.Machine` of a routine from these pieces.

`EqualAt` is `Spec.Equal` at one memory and one argument value; `equal_iff` splits
`Spec.Equal` into it. A proof by strong induction on a measure proves `EqualAt` for
smaller measures first and hands it to the local call lemma (`LocalCallL`).

Transfer: every `Machine.Admissible` entry is a general one (`Admissible.ofMachine`), so a
theorem against the general machine gives the same theorem against the old one
(`equal_restrict`, `publicTrace_restrict`). -/

namespace Ssz.RISCV64.MachineL

open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.RISCV64.SailPort (StateAgrees ScalarBoard)
open Ssz.RISCV64 (Routine routineBase shaBase Event Kind runCall)
open Ssz.RISCV64.SailRun (Placed imageSpan sailCall)
open Ssz.RISCV64.Machine (Env Final Bytes Address image stack project)

/-- LP64D entry, load placement and authority for a call of `r` with integer arguments
`args`, stack bound `bound`, and the contract's readable and writable bytes. The fields
of `Machine.Admissible` without `raOutside`: the return address may be anywhere. -/
structure Admissible (r : Routine) (args : List Nat) (bound : Nat)
    (readable writable : Address → Prop) (e : Env) (m : Bytes) : Prop where
  /-- The Sail machine runs on the scalar board profile. -/
  board : ScalarBoard e.sail
  /-- The symbolic view describes the Sail machine. -/
  view : StateAgrees e.sail e.cpu
  /-- The linked image is loaded, executable and in RAM; every mapped byte is in RAM. -/
  placed : Placed e.base e.cpu.mem
  /-- The image is readable (constants and the SHA-256 tables are read). -/
  imageRead : e.cpu.mem.canRead e.base imageSpan = true
  /-- The memory holds the contract's bytes. -/
  memory : ∀ p, e.cpu.mem.read8 p = m p
  /-- The call starts at the function. -/
  pc : e.cpu.pc = routineBase e.base r
  /-- The arguments are in a0, a1, …. -/
  argRegs : ∀ i (h : i < args.length), e.cpu.reg (BitVec.ofNat 5 (10 + i)) = BitVec.ofNat 64 args[i]
  /-- The arguments are addresses (below 2^64). -/
  argFit : ∀ x ∈ args, x < 2 ^ 64
  /-- The stack pointer is 16-byte aligned. -/
  spAligned : (e.cpu.reg 2).toNat % 16 = 0
  /-- The stack region lies in RAM. -/
  stackRAM : 0x80000000 + bound ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000
  /-- The return address is even. -/
  raEven : (e.cpu.reg 1).toNat % 2 = 0
  /-- The stack is apart from the image and from the contract's bytes. -/
  stackApart : ∀ p, stack bound e p → ¬image e p ∧ ¬readable p ∧ ¬writable p
  /-- The contract's writable bytes are apart from the image. Readable bytes may lie in the
  image (the zero hash table); `Machine.dataBytes` drops image bytes from the trace. -/
  dataApart : ∀ p, writable p → ¬image e p
  /-- Authority: the stack is readable and writable. -/
  stackPerm : ∀ p, stack bound e p → e.cpu.mem.canRead p 1 = true ∧ e.cpu.mem.canWrite p 1 = true
  /-- Authority: readable bytes are readable. -/
  readPerm : ∀ p, readable p → e.cpu.mem.canRead p 1 = true
  /-- Authority: writable bytes are readable and writable. -/
  writePerm : ∀ p, writable p → e.cpu.mem.canRead p 1 = true ∧ e.cpu.mem.canWrite p 1 = true

/-- Every entry the old machine admits, the general machine admits. -/
theorem Admissible.ofMachine {r : Routine} {args : List Nat} {bound : Nat}
    {readable writable : Address → Prop} {e : Env} {m : Bytes}
    (h : Machine.Admissible r args bound readable writable e m) :
    Admissible r args bound readable writable e m :=
  { board := h.board, view := h.view, placed := h.placed, imageRead := h.imageRead,
    memory := h.memory, pc := h.pc, argRegs := h.argRegs, argFit := h.argFit,
    spAligned := h.spAligned, stackRAM := h.stackRAM, raEven := h.raEven,
    stackApart := h.stackApart, dataApart := h.dataApart, stackPerm := h.stackPerm,
    readPerm := h.readPerm, writePerm := h.writePerm }

/-- One finished call and its abstraction: the run ends at the first return at call
depth 0, counted from the entry (`runCall … 0`, `sailCall 0`). -/
abbrev Exec (bound : Nat) (e : Env) (f : Final) (run : Ssz.Contract.Run) : Prop :=
  Machine.Exec bound e f run

/-- The ABI at return: control is at the entry `ra`, `sp` and s0–s11 are restored. -/
abbrev Returned (e : Env) (f : Final) : Prop := Machine.Returned e f

/-- The same placement, entry point, stack pointer, return address and argument registers. -/
abbrev SamePublic (e e' : Env) : Prop := Machine.SamePublic e e'

/-- The general contract machine of routine `r`. -/
def machine {Args : Type} (r : Routine) (args : Args → List Nat) (bound : Nat)
    (readable writable : Bytes → Args → Address → Prop) : Ssz.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible e m a := Admissible r (args a) bound (readable m a) (writable m a) e m
  stack := stack bound
  exec := Exec bound
  returned := Returned
  samePublic := SamePublic

/-- The old contract machine of routine `r` (`Machine.Admissible`, with `raOutside`). -/
def machine0 {Args : Type} (r : Routine) (args : Args → List Nat) (bound : Nat)
    (readable writable : Bytes → Args → Address → Prop) : Ssz.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible e m a := Machine.Admissible r (args a) bound (readable m a) (writable m a) e m
  stack := stack bound
  exec := Machine.Exec bound
  returned := Machine.Returned
  samePublic := Machine.SamePublic

/-- A finished symbolic run from a general entry gives a finished Sail run. -/
theorem exec_of_runCall {r : Routine} {args : List Nat} {bound : Nat}
    {readable writable : Address → Prop} {e : Env} {m : Bytes}
    (adm : Admissible r args bound readable writable e m) {fuel : Nat} {out : CPU}
    {trace : List Event} (run : runCall e.base e.cpu 0 fuel = some (out, trace)) :
    ∃ f, Exec bound e f (project bound e out trace) ∧ f.cpu = out := by
  obtain ⟨final, ran, view, -⟩ := Ssz.RISCV64.SailRun.sail_of_runCall run adm.placed adm.board adm.view
  exact ⟨⟨final, out⟩, ⟨fuel, trace, run, ran, view, rfl⟩, rfl⟩

/-- Every `Exec` of an entry has the trace and final state of the unique symbolic run. -/
theorem exec_unique {bound : Nat} {e : Env} {f : Final} {run : Ssz.Contract.Run}
    (h : Exec bound e f run) {fuel : Nat} {out : CPU} {trace : List Event}
    (known : runCall e.base e.cpu 0 fuel = some (out, trace)) :
    f.cpu = out ∧ run = project bound e out trace :=
  Machine.exec_unique h known

/-! ## `Spec.Equal` at one entry -/

section
variable {Args : Type}

/-- `Spec.Equal` at the memory `m` and the arguments `a`. -/
def EqualAt (spec : Ssz.Contract.Spec Args) (isa : Ssz.Contract.Isa) (stepBound : Bytes → Args → Nat)
    (M : Ssz.Contract.Machine Args) (m : Bytes) (a : Args) : Prop :=
  ∀ e, M.admissible e m a →
    (∃ f run, M.exec e f run) ∧
    ∀ f run, M.exec e f run → spec.Guarantees isa stepBound (M.stack e) m a run ∧ M.returned e f

theorem equal_iff (spec : Ssz.Contract.Spec Args) (isa : Ssz.Contract.Isa) (stepBound : Bytes → Args → Nat)
    (M : Ssz.Contract.Machine Args) :
    spec.Equal isa stepBound M ↔ ∀ m a, spec.entry m a → EqualAt spec isa stepBound M m a :=
  ⟨fun h m a ent e adm => h e m a ent adm, fun h e m a ent adm => h m a ent e adm⟩

/-- Strong induction on a measure: `EqualAt` for every entry of a smaller measure gives
`EqualAt` at this one, so `Spec.Equal` holds. -/
theorem equal_of_induction (spec : Ssz.Contract.Spec Args) (isa : Ssz.Contract.Isa)
    (stepBound : Bytes → Args → Nat) (M : Ssz.Contract.Machine Args) (μ : Bytes → Args → Nat)
    (step : ∀ m a, spec.entry m a →
      (∀ m' a', μ m' a' < μ m a → spec.entry m' a' → EqualAt spec isa stepBound M m' a') →
      EqualAt spec isa stepBound M m a) :
    spec.Equal isa stepBound M := by
  rw [equal_iff]
  suffices ∀ n m a, μ m a < n → spec.entry m a → EqualAt spec isa stepBound M m a from
    fun m a ent => this _ m a (Nat.lt_succ_self _) ent
  intro n
  induction n with
  | zero => intro m a h; omega
  | succ n ih =>
    intro m a h ent
    exact step m a ent fun m' a' lt ent' => ih m' a' (by omega) ent'

/-! ## Transfer to the old machine -/

/-- The general machine's `equal` gives the old machine's `equal`. -/
theorem equal_restrict {spec : Ssz.Contract.Spec Args} {isa : Ssz.Contract.Isa}
    {stepBound : Bytes → Args → Nat} {r : Routine} {args : Args → List Nat} {bound : Nat}
    (h : spec.Equal isa stepBound (machine r args bound spec.readable spec.writable)) :
    spec.Equal isa stepBound (machine0 r args bound spec.readable spec.writable) :=
  fun e m a ent adm => h e m a ent (Admissible.ofMachine adm)

/-- The general machine's `public_trace` gives the old machine's. -/
theorem publicTrace_restrict {spec : Ssz.Contract.Spec Args} {r : Routine} {args : Args → List Nat}
    {bound : Nat}
    (h : spec.PublicTrace (machine r args bound spec.readable spec.writable)) :
    spec.PublicTrace (machine0 r args bound spec.readable spec.writable) :=
  fun e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ =>
    h e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ (Admissible.ofMachine adm₁) (Admissible.ofMachine adm₂)

end

end Ssz.RISCV64.MachineL
