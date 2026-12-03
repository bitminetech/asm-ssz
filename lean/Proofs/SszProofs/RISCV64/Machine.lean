import SszProofs.RISCV64.SailRun
import SszReference.Contract.Common

/-! The RISC-V machine pieces of the asm-ssz contract (`Contract/Common.lean`,
`Machine` shape), shared by all 16 functions.

- `Env`: the Sail machine at entry, the symbolic view of the same state (registers,
  memory and the permissions that are the call's authority), and the load base.
- `Admissible`: the LP64D entry and placement assumptions. It ties `Env` to the
  contract memory and arguments and never mentions the result.
- `Exec`: one finished call: the symbolic run `runCall` finishes, the Sail hart loop
  `sailCall` finishes with an agreeing final state, and `project` abstracts it.
- `Returned`: the ABI at return.

Each piece is a definition only; correctness claims are theorems about them. -/

namespace Ssz.RISCV64.Machine

open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.RISCV64.SailPort (StateAgrees ScalarBoard)
open Ssz.RISCV64 (Routine routineBase shaBase Event Kind runCall)
open Ssz.RISCV64.SailRun (Placed imageSpan sailCall)

abbrev Bytes := Crypto.Baseline.Memory
abbrev Address := Crypto.Baseline.Address

/-- Machine entry state. -/
structure Env where
  sail : Crypto.RISCV64.SailPort.Machine
  cpu : CPU
  base : Addr

/-- Machine state at return. -/
structure Final where
  sail : Crypto.RISCV64.SailPort.Machine
  cpu : CPU

/-- The bytes of the linked image (code, constants and `crypto_sha256`). -/
def image (e : Env) (p : Address) : Prop :=
  (p - e.base).toNat < imageSpan

/-- The stack bytes the call may use, its own frame and its callees': the `bound`
bytes below the entry `sp`. -/
def stack (bound : Nat) (e : Env) (p : Address) : Prop :=
  0 < (e.cpu.reg 2 - p).toNat ∧ (e.cpu.reg 2 - p).toNat ≤ bound

instance (e : Env) (p : Address) : Decidable (image e p) := by unfold image; infer_instance

instance (bound : Nat) (e : Env) (p : Address) : Decidable (stack bound e p) := by
  unfold stack; infer_instance

/-- LP64D entry, load placement and authority for a call of `r` with integer
arguments `args` (a0, a1, …), stack bound `bound`, and the contract's readable and
writable bytes. -/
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
  /-- The return address is outside the image, so the return at depth 0 is the call's end. -/
  raOutside : ¬image e (e.cpu.reg 1)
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

/-! ## Projection of a finished run -/

def Access.bytes : Access → List Address
  | .read a w | .write a w => (List.range w.bytes).map fun i => a + BitVec.ofNat 64 i
  | .fetch .. => []

def Access.isWrite : Access → Bool
  | .write .. => true
  | _ => false

def Access.isRead : Access → Bool
  | .read .. => true
  | _ => false

/-- Every access of a trace, in order. -/
def accesses (trace : List Event) : List Access := trace.flatMap (·.1)

/-- Data bytes outside the stack and the image. -/
def dataBytes (bound : Nat) (e : Env) (pick : Access → Bool) (trace : List Event) : List Address :=
  (((accesses trace).filter pick).flatMap Access.bytes).filter fun p =>
    decide (¬stack bound e p) && decide (¬image e p)

/-- The name of the code at a call target. -/
def calleeName (base pc : Addr) : String :=
  if pc = shaBase base then "crypto_sha256"
  else ((Image.functions.find? fun r => routineBase base r = pc).map (·.name)).getD "?"

def calls (base : Addr) (trace : List Event) : List String :=
  trace.filterMap fun ev => if ev.2.1 = .call then some (calleeName base ev.2.2.pc) else none

/-- The deepest stack use: the largest distance from the entry `sp` down to a stack
byte that any instruction of the run (callees included) reads or writes. Accesses
outside the stack region are data accesses and appear in `reads` and `writes`. -/
def stackUse (bound : Nat) (e : Env) (trace : List Event) : Nat :=
  ((accesses trace).flatMap Access.bytes).foldl
    (fun acc p => if stack bound e p then max acc (e.cpu.reg 2 - p).toNat else acc) 0

theorem stackUse_le (bound : Nat) (e : Env) (trace : List Event) : stackUse bound e trace ≤ bound := by
  unfold stackUse
  generalize (accesses trace).flatMap Access.bytes = l
  suffices ∀ a, a ≤ bound → l.foldl
      (fun acc p => if stack bound e p then max acc (e.cpu.reg 2 - p).toNat else acc) a ≤ bound from
    this 0 (Nat.zero_le _)
  induction l with
  | nil => intro a h; exact h
  | cons p l ih =>
    intro a h
    apply ih
    show (if stack bound e p then max a (e.cpu.reg 2 - p).toNat else a) ≤ bound
    split
    · next hs => exact Nat.max_le.mpr ⟨h, hs.2⟩
    · exact h

def project (bound : Nat) (e : Env) (out : CPU) (trace : List Event) : Ssz.Contract.Run where
  status := (out.reg 10).toNat
  after := fun p => out.mem.read8 p
  reads := dataBytes bound e Access.isRead trace
  writes := dataBytes bound e Access.isWrite trace
  calls := calls e.base trace
  stack := stackUse bound e trace
  steps := trace.length

/-- One finished call and its abstraction. -/
def Exec (bound : Nat) (e : Env) (f : Final) (run : Ssz.Contract.Run) : Prop :=
  ∃ fuel trace, runCall e.base e.cpu 0 fuel = some (f.cpu, trace) ∧
    (sailCall 0 fuel).run e.sail = .ok true f.sail ∧ StateAgrees f.sail f.cpu ∧
    run = project bound e f.cpu trace

/-- The callee-saved registers of LP64D: s0–s11. -/
def calleeSaved : List Crypto.RISCV64.Reg := [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The ABI at return: control is at the entry `ra`, `sp` and s0–s11 are restored. -/
def Returned (e : Env) (f : Final) : Prop :=
  f.cpu.pc = e.cpu.reg 1 ∧ f.cpu.reg 2 = e.cpu.reg 2 ∧ ∀ r ∈ calleeSaved, f.cpu.reg r = e.cpu.reg r

/-- Public parts of two entries: the same placement, entry point, stack pointer,
return address and argument registers. -/
def SamePublic (e e' : Env) : Prop :=
  e.base = e'.base ∧ e.cpu.pc = e'.cpu.pc ∧
    ∀ r ∈ ([1, 2, 10, 11, 12, 13, 14, 15, 16, 17] : List Crypto.RISCV64.Reg), e.cpu.reg r = e'.cpu.reg r

/-- A finished symbolic run gives a finished Sail run: `Exec` is inhabited
whenever `runCall` finishes from an admissible entry. -/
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
    f.cpu = out ∧ run = project bound e out trace := by
  obtain ⟨fuel', trace', run', -, -, rfl⟩ := h
  have := Ssz.RISCV64.runWith_unique run' known
  simp only [Prod.mk.injEq] at this
  obtain ⟨h1, h2⟩ := this
  exact ⟨h1, by rw [h1, h2]⟩

end Ssz.RISCV64.Machine
