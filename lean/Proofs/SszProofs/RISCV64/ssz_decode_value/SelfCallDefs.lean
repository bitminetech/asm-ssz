import SszProofs.RISCV64.ssz_decode_value.Paths
import SszProofs.Reference.DecodeRequests
import SszProofs.Reference.CallSiteDecodeWrite2

/-! The statements of the self call (`DE_CHILD`'s `jal`), shared by the groups with child
calls (C, D, E, F).

**Per-state runs.** `RunC` (Base.lean) fixes the access list `A` and the step count before
the start state. A run over a child call has the callee's accesses in `A`, and those depend
on the call memory, which the memory predicate does not fix (stack bytes below `sp`,
writable bytes not yet stored, the callee's own reads of its stack). The induction
hypothesis (`DecBelow`, only `EqualAt`) gives no trace uniformity. So a run over a call is
stated per state: `RunP` (for every start state there is a segment with some `A`, `n`,
`cs`). `RunC` gives `RunP` (`RunP.ofC`), `RunP` composes, and `done_of_run` (Step.lean)
uses only the entry state, so `RunP` suffices for `equal`. `OutcomeP`, `Out20P`, `Out30P`,
`GroupCP`, `GroupDP` are the label outcomes and groups with `RunP`.

**The hypotheses of the call** (reference requests, see the handoff note):
- `HoldsOfResult`: an accepted contract result in write mode holds the walk's stores.
- `CallErrPos`: a child walk refusal of a `TopCall` is a code in `(0, 2^64)`.
- `WriteCallF` (per call): `write_call` plus: the caller's earlier stores lie in its
  writable bytes and outside the child's. `writeCallF_nil`: it holds when the caller has
  made no store yet (from `write_call`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.Proofs.Reference.CallSite.DecodeChild (ChildSetup childArgs TopCall)

local notation "ofN" => BitVec.ofNat 64

/-! ## Per-state runs -/

/-- A run from `N` to `N'` of at most `k` instructions, its trace chosen per start state. -/
def RunP (C : Call) (N : Nat) (R : Regs) (M : Memory → Prop) (N' : Nat) (R' : Regs) (M' : Memory → Prop)
    (k : Nat) : Prop :=
  Placed C.e.base C.e.cpu.mem → ∀ s, St C.e.base C.e.cpu.mem N R M s →
    ∃ t A n cs, n ≤ k ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Seg C.e.base C.e.cpu.mem s 0 t 0 A n cs ∧ St C.e.base C.e.cpu.mem N' R' M' t

namespace RunP
variable {C : Call}

theorem ofC {N N' : Nat} {R R' : Regs} {M M' : Memory → Prop} {k : Nat} (h : RunC C N R M N' R' M' k) :
    RunP C N R M N' R' M' k := by
  intro pl s st
  obtain ⟨A, n, cs, hn, hc, hq, hr⟩ := h
  obtain ⟨t, sg, st'⟩ := hr pl s st
  exact ⟨t, A, n, cs, hn, hc, hq, sg, st'⟩

theorem trans {N N1 N2 : Nat} {R R1 R2 : Regs} {M M1 M2 : Memory → Prop} {k1 k2 : Nat}
    (h1 : RunP C N R M N1 R1 M1 k1) (h2 : RunP C N1 R1 M1 N2 R2 M2 k2) : RunP C N R M N2 R2 M2 (k1 + k2) := by
  intro pl s st
  obtain ⟨t, A1, n1, c1, l1, k1', q1, g1, s1⟩ := h1 pl s st
  obtain ⟨u, A2, n2, c2, l2, k2', q2, g2, s2⟩ := h2 pl t s1
  refine ⟨u, A1 ++ A2, n1 + n2, c1 ++ c2, by omega, fun x hx => ?_, fun x hx => ?_, g1.trans g2, s2⟩
  · rcases List.mem_append.mp hx with h | h
    · exact k1' x h
    · exact k2' x h
  · rcases List.mem_append.mp hx with h | h
    · exact q1 x h
    · exact q2 x h

theorem le {N N' : Nat} {R R' : Regs} {M M' : Memory → Prop} {k k' : Nat} (h : RunP C N R M N' R' M' k)
    (hk : k ≤ k') : RunP C N R M N' R' M' k' := by
  intro pl s st
  obtain ⟨t, A, n, c, l, k1, q, g, s1⟩ := h pl s st
  exact ⟨t, A, n, c, by omega, k1, q, g, s1⟩

theorem mono {N N' : Nat} {R R1 R2 R0 : Regs} {M M1 M2 M0 : Memory → Prop} {k : Nat}
    (h : RunP C N R1 M1 N' R2 M2 k)
    (hR : ∀ x v, R1 x = some v → R x = some v) (hM : ∀ mem, M mem → M1 mem)
    (hR' : ∀ x v, R0 x = some v → R2 x = some v) (hM' : ∀ mem, M2 mem → M0 mem) :
    RunP C N R M N' R0 M0 k := by
  intro pl s st
  obtain ⟨t, A, n, c, l, k1, q, g, s1⟩ :=
    h pl s ⟨st.pc, st.auth, fun x v hx => st.known x v (hR x v hx), hM _ st.mem⟩
  exact ⟨t, A, n, c, l, k1, q, g, ⟨s1.pc, s1.auth, fun x v hx => s1.known x v (hR' x v hx), hM' _ s1.mem⟩⟩

/-- Case split on a fact. -/
theorem cases {N N' : Nat} {R R' : Regs} {M M' : Memory → Prop} {k : Nat} (P : Prop)
    (h1 : P → RunP C N R M N' R' M' k) (h2 : ¬P → RunP C N R M N' R' M' k) : RunP C N R M N' R' M' k := by
  by_cases hp : P
  · exact h1 hp
  · exact h2 hp

/-- Case split on a fact of the start state's memory. -/
theorem split {N N' : Nat} {R R' : Regs} {M M' : Memory → Prop} {k : Nat} (P : Memory → Prop)
    (h1 : RunP C N R (fun mem => M mem ∧ P mem) N' R' M' k) (h2 : RunP C N R (fun mem => M mem ∧ ¬P mem) N' R' M' k) :
    RunP C N R M N' R' M' k := by
  intro pl s st
  by_cases hp : P s.mem
  · exact h1 pl s ⟨st.pc, st.auth, st.known, st.mem, hp⟩
  · exact h2 pl s ⟨st.pc, st.auth, st.known, st.mem, hp⟩

end RunP

/-! ## Label outcomes with per-state runs -/

def OutcomeP (C : Call) (N : Nat) (R : Regs) (M : Memory → Prop) (v : Except Nat DState) (k : Nat) : Prop :=
  (∀ st, v = .ok st → RunP C N R M 0x18a2 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) k) ∧
  (∀ c, v = .error c → c < 2 ^ 64 ∧ RunP C N R M 0x18fe (viewErr C c) (Frm C) k)

theorem OutcomeP.ofC {C : Call} {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {k : Nat}
    (h : Outcome C N R M v k) : OutcomeP C N R M v k :=
  ⟨fun st hs => RunP.ofC (h.1 st hs), fun c hc => ⟨(h.2 c hc).1, RunP.ofC (h.2 c hc).2⟩⟩

def Out20P (C : Call) (k : Nat) : Prop :=
  OutcomeP C 0x1260 (V20 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) (vec20 C) k

def Out30P (C : Call) (k : Nat) : Prop :=
  OutcomeP C 0x12a8 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem)
    (decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C) (scope C.m C.a)
      (endAddr C.m C.a) (stA C)) k

/-- **Group C** with per-state runs. -/
def GroupCP : Prop := ∀ C, Good C → Is20 C → Out20P C (kL C)

/-- **Group D** with per-state runs. -/
def GroupDP : Prop := ∀ C, Good C → Is30 C → (nd C).kind = kindContainer → Out30P C (kL C)

/-! ## The hypotheses of the call -/

/-- Reference request: an accepted contract result in write mode holds every store of the
walk (the converse of `decodeValue_link_entry`'s store part). -/
def HoldsOfResult : Prop :=
  ∀ (m : Bytes) (a : Args), entry m a → writes m a = true → ∀ m'' : Bytes, result m a 0 m'' →
    ∀ st, decWalk (D m a) m (endAddr m a) (valueFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a)
      ⟨pos m a, next m a, []⟩ = .ok st → Ssz.Proofs.Reference.DecodeWalk.HoldsStores m'' st.writes

/-- Reference request: a refusal of a child walk is a code in `(0, 2^64)` (the routine tests
`a0 ≠ 0` after the call). -/
def CallErrPos : Prop :=
  ∀ (m : Bytes) (a : Args) (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState) (c : Nat), entry m a →
    TopCall m a j t sc st' →
    decWalk (D m a) m (endAddr m a) (Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D m a)) j t sc st' =
      .error c → c ≠ 0 ∧ c < 2 ^ 64

/-- Write mode, one call: `write_call`'s entry, reads and writes, and the caller's earlier
stores lie in its writable bytes and outside the child's. -/
def WriteCallF (m : Bytes) (a : Args) (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState) : Prop :=
  ∀ (m' : Bytes) (sl : Nat), ChildSetup m m' a sl t sc st' → ∃ room,
    entry m' (childArgs m a j sl room) ∧
    (∀ p, readable m' (childArgs m a j sl room) p → readable m a p ∨ Within sl 32 p) ∧
    (∀ p, writable m' (childArgs m a j sl room) p → writable m a p) ∧
    ∀ x, Ssz.Proofs.Reference.DecodeWalk.lastStore st'.writes x ≠ none →
      writable m a (addr x) ∧ ¬writable m' (childArgs m a j sl room) (addr x)

/-- With no store made yet, `WriteCallF` is `write_call`. -/
theorem writeCallF_nil {m : Bytes} {a : Args} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (he : entry m a) (hw : writes m a = true) (h : TopCall m a j t sc st') (hn : st'.writes = []) :
    WriteCallF m a j t sc st' := by
  intro m' sl hs
  obtain ⟨v, N, _, hent, _, hrd, hwr⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.write_call he hw hs h
  refine ⟨_, hent, hrd, hwr, fun x hx => ?_⟩
  rw [hn] at hx
  exact absurd rfl hx

/-! ## The state at the `jal` and after it -/

/-- The memory at the `jal`: the frame, the cursor of the walk state `st'`, the child slot
`(t, sc)` at `sp`, and a property `P` of the frame bytes. -/
def CallM (C : Call) (t : SlotRef) (sc : Nat) (st' : DState) (P : Memory → Prop) (mem : Memory) : Prop :=
  Frm C mem ∧ Cur C st' mem ∧ mem.read64 (sp1 C + ofN 0) = ofN t.p ∧ mem.read64 (sp1 C + ofN 8) = ofN t.b ∧
    mem.read64 (sp1 C + ofN 16) = ofN t.form ∧ mem.read64 (sp1 C + ofN 24) = ofN sc ∧ P mem

/-- The memory after the call: the frame, on acceptance the cursor of the new walk state,
and `P`. -/
def AfterM (C : Call) (v : Except Nat DState) (P : Memory → Prop) (mem : Memory) : Prop :=
  Frm C mem ∧ (∀ st, v = .ok st → Cur C st mem) ∧ P mem

/-- The status of a verdict: 0 on acceptance. -/
def codeOf : Except Nat DState → Nat
  | .ok _ => 0
  | .error c => c

/-- The registers a call keeps: `sp` and s0–s11. -/
def KeepR (x : Reg) : Prop := x = 2 ∨ x ∈ Machine.calleeSaved

instance (x : Reg) : Decidable (KeepR x) := by unfold KeepR; infer_instance

/-- The view after the call: the kept registers of `R`, and the status in a0. -/
def callView (R : Regs) (c : Nat) : Regs := fun x => if x = 10 then some (ofN c) else if KeepR x then R x else none

/-- `P` depends only on the frame bytes `[sp1, sp1 + 192)`. -/
def FrameProp (C : Call) (P : Memory → Prop) : Prop :=
  ∀ m1 m2 : Memory, (∀ k < 192, m2.read8 (sp1 C + ofN k) = m1.read8 (sp1 C + ofN k)) → P m1 → P m2

end Ssz.RISCV64.ssz_decode_value
