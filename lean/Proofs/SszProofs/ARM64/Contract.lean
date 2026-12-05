import SszProofs.ARM64.Trace
import SszReference.Contract.Common

/-!
The ARM64 machine pieces of the asm-ssz contract (`Contract/Common.lean`,
`Machine`), shared by all 16 functions.

- `Env`: the imported Arm64 state at entry, the load addresses of the asm-ssz
  text and of `crypto_sha256`, and the stack bytes the caller grants below SP.
  Memory permissions in the state are the call's authority.
- `Admissible`: the AAPCS64 entry, placement and authority assumptions. It ties
  `Env` to the contract memory and arguments and never mentions the result.
- `Exec`: one call, ended by call depth (`DWalk`), and its projection to `Run`.
- `Returned`: the ABI at return.

Each piece is a definition; claims about them are theorems.
-/

namespace Ssz.ARM64.Contract

open Arm64 Crypto.ARM64.Imported Ssz.ARM64

abbrev Bytes := Crypto.Baseline.Memory
abbrev Address := Crypto.Baseline.Address

/-- Machine entry state. -/
structure Env where
  state : Arm64.State
  base : BitVec 64
  sha : BitVec 64
  stackBytes : Nat

/-- The bytes of both loaded images: the asm-ssz text (code and the zero hash
table) and `crypto_sha256` with its constants. -/
def image (e : Env) (p : Address) : Prop :=
  Ssz.Layout.Within e.base.toNat textBytes p ∨ Ssz.Layout.Within e.sha.toNat 896 p

/-- The stack bytes the call may use, its own frame and its callees': the
`stackBytes` bytes below the entry SP. -/
def stack (e : Env) (p : Address) : Prop :=
  e.state.sp.toNat - e.stackBytes ≤ p.toNat ∧ p.toNat < e.state.sp.toNat

instance (e : Env) (p : Address) : Decidable (image e p) := by unfold image; infer_instance
instance (e : Env) (p : Address) : Decidable (stack e p) := by unfold stack; infer_instance

/-- The caller's return address. -/
def ret (e : Env) : BitVec 64 := e.state.readReg64 (x 30)

/-- AAPCS64 entry, load placement and authority for a call of the function at
text offset `offset`, with integer arguments `args` in X0, X1, …, stack bound
`bound`, and the contract's readable and writable bytes. -/
structure Admissible (offset : Nat) (args : List Nat) (bound : Nat)
    (readable writable : Address → Prop) (e : Env) (m : Bytes) : Prop where
  /-- Both images are loaded read-execute at their addresses and every
  relocated BL reaches `crypto_sha256`. -/
  linked : Linked e.base e.sha e.state.mem
  /-- Both images lie below 2^64 and apart. -/
  placed : e.base.toNat + textBytes ≤ 2 ^ 64 ∧ e.sha.toNat + 896 ≤ 2 ^ 64 ∧
    (e.base.toNat + textBytes ≤ e.sha.toNat ∨ e.sha.toNat + 896 ≤ e.base.toNat)
  /-- The machine runs. -/
  running : e.state.status = .Running
  /-- The call starts at the function. -/
  pc : e.state.pc = e.base + BitVec.ofNat 64 offset
  /-- The memory holds the contract's bytes. -/
  memory : ∀ p, e.state.mem.read8 p = m p
  /-- The arguments are in X0, X1, …. -/
  argRegs : ∀ i (h : i < args.length), e.state.readReg64 (x i) = BitVec.ofNat 64 args[i]
  /-- The arguments are addresses (below 2^64). -/
  argFit : ∀ a ∈ args, a < 2 ^ 64
  /-- SP is 16-byte aligned. -/
  spAligned : e.state.sp.toNat % 16 = 0
  /-- The caller grants `bound` stack bytes below SP, without wrap. -/
  stackBytes : e.stackBytes = bound
  stackRoom : bound ≤ e.state.sp.toNat
  /-- The stack is apart from the images and from the contract's bytes. -/
  stackApart : ∀ p, stack e p → ¬image e p ∧ ¬readable p ∧ ¬writable p
  /-- The writable contract bytes are apart from the images. Readable bytes may lie
  in the text (the zero hash table that an L2 caller passes as `ctx.zero`); loads
  from image bytes drop out of `Run.reads` (`dataBytes`). -/
  dataApart : ∀ p, writable p → ¬image e p
  /-- Authority: the stack is readable and writable. -/
  stackPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true
  /-- Authority: readable bytes are readable. -/
  readPerm : ∀ p, readable p → e.state.mem.canRead p 1 = true
  /-- Authority: writable bytes are readable and writable. -/
  writePerm : ∀ p, writable p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true

/-! ## Projection of a call to `Run` -/

/-- The bytes of one access. -/
def DataAccess.addresses (a : DataAccess) : List Address :=
  (List.range a.bytes).map fun i => a.address + BitVec.ofNat 64 i

/-- An event of asm-ssz code. Events of `crypto_sha256` code are counted as
steps; their accesses are the footprint recorded at the BL that calls it. -/
def own (e : Env) (ev : Event) : Bool := !decide ((ev.pc - e.sha).toNat < 896)

/-- Data bytes outside the stack and the images, read (`write = false`) or
written (`write = true`), in trace order. -/
def dataBytes (e : Env) (write : Bool) (evs : List Event) : List Address :=
  ((((evs.filter (own e)).flatMap Event.accesses).filter fun a => a.write == write).flatMap
    DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (image e p)

/-- The name of the code at a call target. -/
def calleeName (e : Env) (target : BitVec 64) : String :=
  if target = e.sha then "crypto_sha256"
  else ((functions.find? fun f => e.base + BitVec.ofNat 64 f.offset = target).map (·.name)).getD "?"

def calls (e : Env) (evs : List Event) : List String :=
  (evs.filter (own e)).filterMap fun ev => ev.target.map (calleeName e)

/-- The deepest stack use: the largest distance from the entry SP to the SP of an
asm-ssz instruction or the stack base of a `crypto_sha256` call. -/
def stackUse (e : Env) (evs : List Event) : Nat :=
  ((evs.filter (own e)).map fun ev => (e.state.sp - ev.low).toNat).foldl max 0

def project (e : Env) (f : Arm64.State) (evs : List Event) : Ssz.Contract.Run where
  status := (f.readReg64 (x 0)).toNat
  after := fun p => f.mem.read8 p
  reads := dataBytes e false evs
  writes := dataBytes e true evs
  calls := calls e evs
  stack := stackUse e evs
  steps := evs.length

/-- One call and its abstraction: the steps from the entry up to the RET that
takes the call depth below its entry level (each BL or BLR adds one level, each
RET removes one). Where that RET goes is `Returned`'s concern, so a local caller
or a recursive call is admitted. -/
def Exec (e : Env) (f : Arm64.State) (run : Ssz.Contract.Run) : Prop :=
  ∃ evs, DWalk e.base e.sha 0 e.state f evs ∧ run = project e f evs

/-- The ABI at return: control at the entry X30, SP restored, X19 to X29 kept,
X18 untouched. -/
def Returned (e : Env) (f : Arm64.State) : Prop :=
  f.pc = ret e ∧ f.sp = e.state.sp ∧
    (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (x k) = e.state.readReg64 (x k)) ∧
    f.readReg64 (x 18) = e.state.readReg64 (x 18)

/-- Public parts of two entries: the same placement, stack grant, entry point,
stack pointer, return address and argument registers. -/
def SamePublic (e e' : Env) : Prop :=
  e.base = e'.base ∧ e.sha = e'.sha ∧ e.stackBytes = e'.stackBytes ∧ e.state.pc = e'.state.pc ∧
    e.state.sp = e'.state.sp ∧ ∀ k, (k < 8 ∨ k = 30) → e.state.readReg64 (x k) = e'.state.readReg64 (x k)

/-- The ARM64 `Machine` of one function: its text offset and its argument list. -/
def machine {Args : Type} (spec : Ssz.Contract.Spec Args) (offset : Nat) (args : Args → List Nat) :
    Ssz.Contract.Machine Args where
  Env := Env
  Final := Arm64.State
  admissible e m a := Admissible offset (args a) (spec.stackBound .arm64 m a) (spec.readable m a)
    (spec.writable m a) e m
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

/-- Every `Exec` of an entry is the unique call of that entry. -/
theorem exec_unique {e : Env} {f f' : Arm64.State} {run : Ssz.Contract.Run} {evs : List Event}
    (h : Exec e f run) (known : Walk e.base e.sha (ret e) e.state f' evs) :
    f = f' ∧ run = project e f' evs := by
  obtain ⟨evs', w, rfl⟩ := h
  obtain ⟨h1, h2⟩ := w.unique known.1
  subst h1; subst h2
  exact ⟨rfl, rfl⟩

end Ssz.ARM64.Contract
