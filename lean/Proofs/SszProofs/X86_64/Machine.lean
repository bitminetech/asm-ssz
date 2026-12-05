import SszProofs.X86_64.ShaCall
import SszReference.Contract.Common

/-! The x86-64 machine pieces of the asm-ssz contract (`Contract/Common.lean`,
`Machine` shape), shared by all 16 functions.

- `Env`: the x86lean `Cpu` at entry, the load placement `Link` of the asm-ssz
  text and of `crypto_sha256`, and the memory authority of the call.
- `Admissible`: the System V AMD64 entry and placement assumptions. It ties
  `Env` to the contract memory and arguments and never mentions the result.
- `Exec`: one finished call: a run of the linked machine from the entry to the
  first `ret` at call depth 0, and its projection `project`.
- `Returned`: the ABI at return.

Each piece is a definition only; correctness claims are theorems about them. -/
namespace Ssz.X86_64.Machine

open X86
open Crypto.ARM64.Imported (DataAccess)

abbrev Bytes := Crypto.Baseline.Memory
abbrev Address := Crypto.Baseline.Address

/-- Machine entry state. -/
structure Env where
  link : Link
  cpu : Cpu
  authority : Crypto.Baseline.Authority
  /-- The size of the stack region the caller grants. -/
  bound : Nat

/-- The bytes of the linked code and constants: the asm-ssz text (with the zero
hash table) and the asm-crypto SHA-256 image. -/
def code (link : Link) (p : Address) : Prop :=
  (p - link.base).toNat < textSize ∨ (p - link.sha).toNat < Crypto.X86_64.image.size

instance (link : Link) (p : Address) : Decidable (code link p) := by unfold code; infer_instance

/-- The lowest stack byte the call may use: `e.bound` bytes below the end of the
return slot. -/
def stackLow (e : Env) : Val := e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound

/-- The stack bytes the call may use, its own frame and its callees': the
`e.bound` bytes that end with the return slot `[rsp, rsp + 8)`. -/
def stack (e : Env) (p : Address) : Prop :=
  (p - stackLow e).toNat < e.bound

instance (e : Env) (p : Address) : Decidable (stack e p) := by
  unfold stack; infer_instance

/-- The System V integer argument registers, in order. -/
def argRegs : List GPR := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- The callee-saved registers of System V AMD64 besides RSP. -/
def calleeSaved : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- System V entry, load placement and authority for a call of routine `r` with
integer arguments `args`, and the contract's readable and writable bytes. -/
structure Admissible (r : Routine) (args : List Nat)
    (readable writable : Address → Prop) (e : Env) (m : Bytes) : Prop where
  /-- The two images fit, do not overlap, are canonical, and each call operand
  reaches `crypto_sha256`. -/
  valid : e.link.Valid
  /-- The text, the zero hash table and the SHA-256 image are in memory. -/
  loaded : Loaded e.link e.cpu.mem
  /-- The machine runs. -/
  live : e.cpu.ms = none
  /-- The call starts at the routine. -/
  pc : e.cpu.rip = e.link.base + BitVec.ofNat 64 r.offset
  /-- The machine memory is the contract memory. -/
  memory : ∀ p, e.cpu.mem.read p = m p
  /-- At most six integer arguments, each below 2^64, in RDI, RSI, RDX, RCX, R8, R9. -/
  argCount : args.length ≤ 6
  argFit : ∀ x ∈ args, x < 2 ^ 64
  argValues : ∀ i (h : i < args.length), e.cpu.regs.get (argRegs[i]!) = BitVec.ofNat 64 args[i]
  /-- The direction flag is clear. -/
  direction : e.cpu.flags.df = false
  /-- After the call pushed the return address, RSP is 8 modulo 16. -/
  aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8
  /-- The stack region `[rsp + 8 - e.bound, rsp + 8)` does not wrap. -/
  stackFits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64
  /-- The return address is canonical. -/
  returnCanonical : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true
  /-- The stack region is apart from the code and from the contract's bytes. -/
  stackApart : ∀ p, stack e p → ¬code e.link p ∧ ¬readable p ∧ ¬writable p
  /-- The contract's writable bytes are apart from the code. Readable bytes may lie
  in the text (the zero hash table follows the routines); reads of code bytes are
  left out of `dataBytes`. -/
  dataApart : ∀ p, writable p → ¬code e.link p
  /-- Authority: the code is readable and executable. -/
  codePerm : ∀ p, code e.link p → e.authority.readable p ∧ e.authority.executable p
  /-- Authority: the stack region is readable and writable. -/
  stackPerm : ∀ p, stack e p → e.authority.readable p ∧ e.authority.writable p
  /-- Authority: readable bytes are readable. -/
  readPerm : ∀ p, readable p → e.authority.readable p
  /-- Authority: writable bytes are readable and writable. -/
  writePerm : ∀ p, writable p → e.authority.readable p ∧ e.authority.writable p

/-! ## Projection of a finished run -/

/-- Data accesses of the forms asm-crypto's `dataAccesses` leaves out: the
return address push of `call`, and the operand forms of `cmov`, `setcc`, `bt`,
`shrd`, `imul`, `mul`, `div`, `bsr`, and one iteration of `rep movsb`. -/
def extraAccesses (i : Instr) (s : Cpu) : List DataAccess :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let src := Crypto.X86_64.operandAccess s nr false
  let dst := Crypto.X86_64.operandAccess s nr true
  match i.op with
  | .call _ => [⟨true, s.regs.get .rsp - 8, 8⟩]
  | .cmov _ sz _ v => src sz v
  | .setcc _ d => dst .b d
  | .bit k sz (.mem ea) (.reg r h8) =>
    let a := bitStringByte s sz ea r h8 nr
    match k with
    | .bt => [⟨false, a, 1⟩]
    | _ => [⟨false, a, 1⟩, ⟨true, a, 1⟩]
  | .bit k sz d _ =>
    match k with
    | .bt => src sz d
    | _ => src sz d ++ dst sz d
  | .dshift _ sz d _ _ => src sz d ++ dst sz d
  | .imulr sz _ v _ => src sz v
  | .muldiv _ sz v => src sz v
  | .bitcnt _ sz _ v => src sz v
  | .repstrop _ .movs sz =>
    if s.regs.get .rcx = 0 then []
    else [⟨false, s.regs.get .rsi, sz.bytes⟩, ⟨true, s.regs.get .rdi, sz.bytes⟩]
  | _ => []

/-- The data accesses of instruction `i` at state `s`. -/
def accessOf (i : Instr) (s : Cpu) : List DataAccess :=
  match Crypto.X86_64.dataAccesses i s with
  | some a => a
  | none => extraAccesses i s

/-- Each byte of one access. -/
def accessBytes (a : DataAccess) : List Address :=
  (List.range a.bytes).map fun j => a.address + BitVec.ofNat 64 j

/-- The state before each instruction of a run, paired with the instruction. -/
def observe : Cpu → List Instr → List (Cpu × Instr)
  | _, [] => []
  | s, i :: rest => (s, i) :: observe (X86.step i s) rest

/-- The data accesses of a run, in order. -/
def accessList (obs : List (Cpu × Instr)) : List DataAccess :=
  obs.flatMap fun x => accessOf x.2 x.1

/-- Data bytes, read (`write = false`) or written, outside the stack and the code. -/
def dataBytes (e : Env) (write : Bool) (obs : List (Cpu × Instr)) : List Address :=
  (((accessList obs).filter (·.write == write)).flatMap accessBytes).filter
    fun p => !(decide (stack e p)) && !(decide (code e.link p))

def isCall (i : Instr) : Bool := match i.op with
  | .call _ => true
  | _ => false

/-- The name of the code at a call target. -/
def calleeName (link : Link) (target : Val) : String :=
  if target = link.sha then "crypto_sha256"
  else ((routines.find? fun r => link.base + BitVec.ofNat 64 r.offset == target).map (·.name)).getD "?"

/-- The callee name of a `call` at state `s`. -/
def callName (link : Link) (s : Cpu) (i : Instr) : Option String := match i.op with
  | .call (.rel d) => some (calleeName link (s.rip + BitVec.ofNat 64 i.len + d))
  | .call _ => some "?"
  | _ => none

def calls (link : Link) (obs : List (Cpu × Instr)) : List String :=
  obs.filterMap fun x => callName link x.1 x.2

/-- The deepest stack use: the largest distance from the end of the return slot
to the RSP before any instruction. -/
def stackUse (e : Env) (obs : List (Cpu × Instr)) : Nat :=
  obs.foldl (fun acc x => max acc (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) 0

def project (e : Env) (f : Cpu) (trace : List (Val × Instr)) : Ssz.Contract.Run :=
  let obs := observe e.cpu (trace.map Prod.snd)
  { status := (f.regs.get .rax).toNat
    after := f.mem.read
    reads := dataBytes e false obs
    writes := dataBytes e true obs
    calls := calls e.link obs
    stack := stackUse e obs
    steps := trace.length }

/-- The run ends at its first `ret` at call depth `d` = 0: each `call` adds one
level and each other `ret` removes one. -/
def closes : Nat → List (Val × Instr) → Bool
  | _, [] => false
  | d, (_, i) :: rest =>
    if Crypto.X86_64.isReturn i then
      match d with
      | 0 => rest.isEmpty
      | d + 1 => closes d rest
    else if isCall i then closes (d + 1) rest
    else closes d rest

/-- One finished call and its abstraction. -/
def Exec (e : Env) (f : Cpu) (run : Ssz.Contract.Run) : Prop :=
  ∃ trace, Ssz.X86_64.Run e.link e.cpu trace f ∧ closes 0 trace = true ∧ run = project e f trace

/-- The ABI at return: control is at the return address, RSP is past the return
slot, RBX, RBP, R12 to R15 are kept, and the direction flag is clear. -/
def Returned (e : Env) (f : Cpu) : Prop :=
  f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧ f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
    (∀ g ∈ calleeSaved, f.regs.get g = e.cpu.regs.get g) ∧ f.flags.df = false

/-- Public parts of two entries: the same placement, stack bound, entry point,
stack pointer, direction flag and argument registers. -/
def SamePublic (e e' : Env) : Prop :=
  e.link = e'.link ∧ e.bound = e'.bound ∧ e.cpu.rip = e'.cpu.rip ∧ e.cpu.regs.get .rsp = e'.cpu.regs.get .rsp ∧
    e.cpu.flags.df = e'.cpu.flags.df ∧ ∀ g ∈ argRegs, e.cpu.regs.get g = e'.cpu.regs.get g

/-- The machine of a function: routine `r`, argument list `args`, and the
contract's stack bound, readable and writable bytes. -/
def machine {Args : Type} (r : Routine) (args : Args → List Nat) (bound : Bytes → Args → Nat)
    (readable writable : Bytes → Args → Address → Prop) : Ssz.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible e m a := Admissible r (args a) (readable m a) (writable m a) e m ∧ e.bound = bound m a
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

end Ssz.X86_64.Machine
