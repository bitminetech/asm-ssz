import SszProofs.X86_64.ssz_decode_value.Steps

/-! The self call of `ssz_decode_value` on x86-64: the statement every group with a child
call (c, d, e, f) uses. The proof is `selfCallOK` (SelfCall5.lean, every step bound).

- `CallAt e m a u J j t sc st'`: the state at the `call` at offset `J` (346, 436, 996, 1304,
  1534, 1946) for the child `(j, t, sc)` of the caller's top step from the walk state `st'`
  (`TopCall`, a `DecCall` at the caller's entry state): the facts of every label (`Core`,
  `CurAt st'`), the four arguments (RDI = ctx, RSI = the child's node address, RDX = SP the
  child slot, RCX = cursor) and the child slot words at SP + 0, 8, 16, 24.
- `RegionOffStack e m a`: in write mode the caller's value region lies off its stack region.
  The child's entry needs it (`DecodeChild.ChildSetup.slVal`: the child's value region,
  inside the caller's, lies apart from the child slot `[SP, SP + 32)` in the caller's frame).
  `Setup` does not give it: the induction machine `machineW` keeps only `writableW` (the
  walk's stores) off the stack, and the value region's bytes that no store covers (in-place
  padding, `roundUp8` gaps, the room) are free. The contract's `Admissible` gives it at the
  top (`writable` ⊇ the value region). Measure mode: always (`regionOffStack_measure`).
  REQUEST (handoff note, "Self call C D run (x86-64)"): carry it in `Setup`.
- `SelfCallOK SB`: from `CallAt`, `RegionOffStack`, the induction hypothesis `IH SB`, a bound
  `K` on the step bound of every smaller rank, and (write mode) the child's stores among the
  caller's (`ChildIn`): one piece of at most `K + 1` steps (the `call` and the child's run up
  to its `ret`) to a state at `J + 5` with the frame of the caller kept, RAX the child's
  status, and on acceptance `CurAt` of the caller's walk state after the call
  (`kid m a j t sc st'`).
-/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

/-- The state at a `call` of the routine. -/
structure CallAt (e : Env) (m : Bytes) (a : Args) (u : Cpu) (J j : Nat) (t : SlotRef) (sc : Nat)
    (st' : DState) : Prop where
  core : Core e m a u
  cur : CurAt e m a u st'
  rip : u.rip = pcOf dv e.link J
  top : TopCall m a j t sc st'
  rdi : u.regs.get .rdi = nv a.ctx
  rsi : u.regs.get .rsi = nv ((D m a).nodeAddr j)
  rdx : u.regs.get .rdx = SP e
  rcx : u.regs.get .rcx = nv a.cursor
  slotP : u.mem.readSize .q (SP e) = nv t.p
  slotB : u.mem.readSize .q (SP e + 8) = nv t.b
  slotF : u.mem.readSize .q (SP e + 0x10) = nv t.form
  slotS : u.mem.readSize .q (SP e + 0x18) = nv sc
  fit : t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64

/-- In write mode, every byte the child call stores is a byte the caller's walk stores. -/
def ChildIn (m : Bytes) (a : Args) (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState) : Prop :=
  writes m a = true → ∀ r, kid m a j t sc st' = .ok r → ∀ p, InStores r.writes p → writableW m a p

/-- The caller's result and cursor invariant after the child returns. -/
abbrev AfterResult (e : Env) (m : Bytes) (a : Args) (v : Cpu) (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState) :
    Prop :=
  match kid m a j t sc st' with
  | .error c => v.regs.get .rax = nv c ∧ c < 2 ^ 64 ∧ (writes m a = false → KeepM e m a v.mem)
  | .ok r => v.regs.get .rax = 0 ∧ CurAt e m a v r

/-- The state after the self call returned to `J + 5`. -/
structure AfterCall (e : Env) (m : Bytes) (a : Args) (u v : Cpu) (J : Nat) (j : Nat) (t : SlotRef)
    (sc : Nat) (st' : DState) : Prop where
  core : Core e m a v
  rip : v.rip = pcOf dv e.link (J + 5)
  regs : ∀ g ∈ calleeSaved, v.regs.get g = u.regs.get g
  frame : ∀ q, stack e q → (SP e).toNat ≤ q.toNat → v.mem.read q = u.mem.read q
  res : match kid m a j t sc st' with
    | .error c => v.regs.get .rax = nv c ∧ c < 2 ^ 64 ∧ (writes m a = false → KeepM e m a v.mem)
    | .ok r => v.regs.get .rax = 0 ∧ CurAt e m a v r

/-- In write mode the caller's value region lies off its stack region. -/
def RegionOffStack (e : Env) (m : Bytes) (a : Args) : Prop :=
  writes m a = true → ∀ p, InRegion m a p → ¬stack e p

theorem Setup.regionOffStack {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) : RegionOffStack e m a :=
  fun hw _ hp => h.region_not_stack hw hp

theorem regionOffStack_measure {e : Env} {m : Bytes} {a : Args} (hw : writes m a = false) :
    RegionOffStack e m a := fun h => by rw [hw] at h; cases h

/-- **The self call** (statement; proof `selfCallOK`, SelfCall5.lean). -/
def SelfCallOK (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → RegionOffStack e m a → IH SB m a →
    ∀ K, (∀ m' a', rank m' a' < rank m a → SB m' a' ≤ K) →
    ∀ J, J ∈ [352, 442, 1014, 1322, 1552, 1973] →
    ∀ u j t sc st', CallAt e m a u J j t sc st' → ChildIn m a j t sc st' →
      ∃ tr v k, DPiece e m a u v tr k ∧ k ≤ K + 1 ∧ AfterCall e m a u v J j t sc st'

end Ssz.X86_64.ssz_decode_value
