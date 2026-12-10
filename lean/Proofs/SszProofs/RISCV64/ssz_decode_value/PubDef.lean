import SszProofs.RISCV64.ssz_decode_value.PathsP

/-! The shared definitions of the RISC-V `ssz_decode_value` public trace proof
(`spec.PublicTrace machine`). Definitions only, plus the reduction of `PublicTrace` to
`DecTraceAll` (`publicTrace_of_traceAll`). The plan and the piece list are in the handoff note
(section "Public trace plan").

The shape follows `ssz_encode_value` (`TraceAt`, `EncAll`, `public_trace`):

- `pubRead m a`: the bytes the trace may depend on. It is a subset of the contract's `readable`
  (`pubRead_readable`): the descriptor, the first 32 bytes of the `Ctx` (the routine loads
  `nodes`, `fields`, `write`, `end` only), the slot, the cursor and the encoded bytes.
- `DecTraceAt B m a`: the accesses, the length and the calls of every finished run from an
  admissible entry with the load base `base`, the entry `sp`, and memory `m'` that agrees with `m`
  on `pubRead m a`, are fixed by `base`, `sp`, `m`, `a`. The registers other than `sp` are not
  fixed (a call passes its callee-saved registers on; the routine only saves and restores them).
- `DecTraceAll`: `DecTraceAt B m a` at every entry and every bound `192 * rank <= B <= 4608`.

The pieces of the proof are stated for two calls. `Agree2 C₁ C₂`: the same stack bound, arguments,
load base and `sp`, memories that agree on `pubRead`. `RunPair` is a run of both calls from two
start states with the same accesses, step count and calls (the shared witness is what the single
call run `RunC` / `RunP` does not give). `OutcomePair` is the label outcome of both calls (the two
verdicts are equal). `BodyPair`, `Out20Pair`, `Out30Pair`, `Out40Pair` and the six group statements
`GroupAT` .. `GroupFT` are the pair forms of `BodyP` and `GroupAP` .. `GroupFP`. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.MachineL (Admissible EqualAt)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St)

/-- The arguments with another ghost `room`. -/
def _root_.Ssz.Contract.DecodeValue.Args.setRoom (a : Args) (r : Nat) : Args := { a with room := r }

/-! ## The bytes the trace depends on -/

/-- The bytes the trace may depend on: the descriptor, the four `Ctx` words the routine loads
(`nodes`, `fields`, `write`, `end`: bytes 0 to 31), the slot, the cursor and the encoded bytes. -/
def pubRead (m : Bytes) (a : Args) (p : Crypto.Baseline.Address) : Prop :=
  Within a.desc (descriptorAt m a.desc).size p ∨ Within a.ctx 32 p ∨ Within a.slot 32 p ∨
    Within a.cursor 16 p ∨ Within (pos m a) (endAddr m a - pos m a) p

/-- The cursor's initial next word is used only for a slot whose form is `formPlace`. -/
def pubReadTop (m : Bytes) (a : Args) (p : Crypto.Baseline.Address) : Prop :=
  Within a.desc (descriptorAt m a.desc).size p ∨ Within a.ctx 32 p ∨ Within a.slot 32 p ∨
    (Within a.cursor 8 p ∨ (slotRef m a).form = formPlace ∧ Within (a.cursor + 8) 8 p) ∨
    Within (pos m a) (endAddr m a - pos m a) p

theorem pubReadTop_of_pubRead {m : Bytes} {a : Args} {p : Crypto.Baseline.Address}
    (h : pubReadTop m a p) : pubRead m a p := by
  rcases h with h | h | h | (h | ⟨_, h⟩) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold Within at *
    omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold Within at *
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem pubRead_readable {m : Bytes} {a : Args} {p : Crypto.Baseline.Address} (h : pubRead m a p) :
    readable m a p := by
  rcases h with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · refine Or.inl (Or.inr (Or.inl ?_)); unfold Within at *; omega
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-! ## The count of a run from its accesses -/

/-- The number of instruction fetches in an access list. -/
def fetchCount (A : List Access) : Nat :=
  (A.filter fun x => match x with | Access.fetch _ _ => true | _ => false).length

/-! `SegCount` (a `Seg` fixes its step count from its accesses) is false as a statement about `Seg`
alone: `Seg` only speaks about finishing continuations, so it holds with any count when none
exists. The true statement is for a finished run (`PubACount.done_counts`): the step count is
`fetchCount` of the accesses and the number of calls is `callCount`. `RunPair` therefore shares
only the accesses; the counts and the calls of the two runs are equal at the end, where both
are finished runs. -/

/-! ## The statement of the trace -/

/-- The trace of every finished run from an admissible entry with memory `m'` that agrees with `m`
on `pubRead` is fixed by `base` and the entry `sp`. The arguments of the run may differ from `a`
in the ghost field `room` only (the code does not read it, and the child call of a write-mode run
picks its room by an existential). -/
def DecTraceAtOn (reads : Bytes → Args → Crypto.Baseline.Address → Prop) (B : Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ base sp : Addr, ∃ (A : List Access) (n : Nat) (cs : List String),
    ∀ (e : Env) (m' : Bytes) (a' : Args), (∃ r, a' = a.setRoom r) → e.base = base →
      e.cpu.reg 2 = sp → entry m' a' → AdmB B e m' a' →
      (∀ p, reads m a p → m' p = m p) →
      ∀ fuel out trace, Ssz.RISCV64.runCall e.base e.cpu 0 fuel = some (out, trace) →
        Machine.accesses trace = A ∧ trace.length = n ∧ Machine.calls e.base trace = cs

abbrev DecTraceAt := DecTraceAtOn pubRead

/-- A completed call's trace agrees even when the initial next word is private for a non-place slot. -/
abbrev DecTraceTopAt := DecTraceAtOn pubReadTop

/-- `DecTraceAt` at every entry and every bound that holds the frames of the call. -/
def DecTraceAll : Prop :=
  ∀ B m a, entry m a → frameBytes * rank m a ≤ B → B ≤ bound → DecTraceAt B m a

/-- The trace part of the recursion step: `DecTraceAt` at the tight bound, from `DecTraceAt` at
every entry of a smaller rank and every bound that holds its frames (the child calls). -/
def DecTraceStep : Prop :=
  ∀ B m a, entry m a → B = frameBytes * rank m a →
    (∀ B' mc ca, rank mc ca < rank m a → entry mc ca → frameBytes * rank mc ca ≤ B' → B' ≤ bound →
      DecTraceAt B' mc ca) → DecTraceAt B m a

/-- A larger stack bound keeps the trace: an entry admissible at `B'` is admissible at `B ≤ B'`. -/
def DecTraceMono : Prop :=
  ∀ B B' m a, B ≤ B' → entry m a → DecTraceAt B m a → DecTraceAt B' m a

/-- `DecTraceAll` from the step and the monotonicity: induction on the rank. -/
theorem decTraceAll_of_steps (hT : DecTraceStep) (hM : DecTraceMono) : DecTraceAll := by
  have key : ∀ r B m a, rank m a = r → entry m a → frameBytes * rank m a ≤ B → B ≤ bound →
      DecTraceAt B m a := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro B m a hr ent h1 h2
      have tight : DecTraceAt (frameBytes * rank m a) m a :=
        hT _ m a ent rfl fun B' mc ca hlt ent' h1' h2' => ih (rank mc ca) (by omega) B' mc ca rfl ent' h1' h2'
      exact hM _ B m a h1 ent tight
  exact fun B m a ent h1 h2 => key _ B m a rfl ent h1 h2

/-- **`PublicTrace` from `DecTraceAll`.** Two runs from entries with the same public machine state
(load base, `sp`) and memories that agree on the readable bytes have the same reads, writes, calls
and step count. -/
theorem publicTrace_of_traceAll (T : DecTraceAll) : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  obtain ⟨A, n, cs, H⟩ := T bound m₁ a ent₁ (by have := rank_fits ent₁; exact this) le_rfl e₁.base (e₁.cpu.reg 2)
  have hrm : (∃ r, a = a.setRoom r) := ⟨a.room, rfl⟩
  have agree' : ∀ p, pubRead m₁ a p → m₂ p = m₁ p := fun p hp =>
    (agree p (pubRead_readable hp) (fun h => h)).symm
  obtain ⟨fuel₁, tr₁, run₁, -, -, rfl⟩ := ex₁
  obtain ⟨fuel₂, tr₂, run₂, -, -, rfl⟩ := ex₂
  obtain ⟨acc₁, len₁, calls₁⟩ := H e₁ m₁ a hrm rfl rfl ent₁ adm₁ (fun _ _ => rfl) fuel₁ _ tr₁ run₁
  obtain ⟨acc₂, len₂, calls₂⟩ := H e₂ m₂ a hrm hb.symm hsp.symm ent₂ adm₂ agree' fuel₂ _ tr₂ run₂
  have hacc : Machine.accesses tr₁ = Machine.accesses tr₂ := by rw [acc₁, acc₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Footprint.dataBytes_congr hacc hsp hb
  · exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base tr₁ = Machine.calls e₂.base tr₂
    rw [calls₁, calls₂]
  · show tr₁.length = tr₂.length
    rw [len₁, len₂]

/-! ## Two calls -/

/-! The numbers of a call do not read the ghost `room`. -/
section room
variable (m : Bytes) (a : Args) (r : Nat)
theorem D_room : D m (a.setRoom r) = D m a := rfl
theorem nodeIndex_room : nodeIndex m (a.setRoom r) = nodeIndex m a := rfl
theorem slotRef_room : slotRef m (a.setRoom r) = slotRef m a := rfl
theorem scope_room : scope m (a.setRoom r) = scope m a := rfl
theorem pos_room : pos m (a.setRoom r) = pos m a := rfl
theorem next_room : next m (a.setRoom r) = next m a := rfl
theorem endAddr_room : endAddr m (a.setRoom r) = endAddr m a := rfl
theorem writes_room : writes m (a.setRoom r) = writes m a := rfl
theorem inPlace_room : inPlace m (a.setRoom r) = inPlace m a := rfl
theorem rank_room : rank m (a.setRoom r) = rank m a := rfl
end room

/-- Two calls with the same stack bound, arguments (up to the ghost `room`), load base and entry `sp`, whose memories agree
on `pubReadTop`. The registers other than `sp` may differ. -/
structure Agree2 (C₁ C₂ : Call) : Prop where
  B : C₂.B = C₁.B
  a : C₂.a = C₁.a.setRoom C₂.a.room
  base : C₂.e.base = C₁.e.base
  sp : C₂.e.cpu.reg 2 = C₁.e.cpu.reg 2
  mem : ∀ p, pubReadTop C₁.m C₁.a p → C₂.m p = C₁.m p

theorem Agree2.ctx {C₁ C₂ : Call} (h : Agree2 C₁ C₂) : C₂.a.ctx = C₁.a.ctx := by rw [h.a]; rfl
theorem Agree2.node {C₁ C₂ : Call} (h : Agree2 C₁ C₂) : C₂.a.node = C₁.a.node := by rw [h.a]; rfl
theorem Agree2.slot {C₁ C₂ : Call} (h : Agree2 C₁ C₂) : C₂.a.slot = C₁.a.slot := by rw [h.a]; rfl
theorem Agree2.cursor {C₁ C₂ : Call} (h : Agree2 C₁ C₂) : C₂.a.cursor = C₁.a.cursor := by rw [h.a]; rfl
theorem Agree2.desc {C₁ C₂ : Call} (h : Agree2 C₁ C₂) : C₂.a.desc = C₁.a.desc := by rw [h.a]; rfl

/-- The trace statement at every entry of a smaller rank and every bound that holds its frames (the
induction hypothesis of `DecTraceStep`, for the child calls). -/
def DecTraceBelow (r : Nat) : Prop :=
  ∀ B' mc ca, rank mc ca < r → entry mc ca → frameBytes * rank mc ca ≤ B' → B' ≤ bound → DecTraceAt B' mc ca

/-- Two good calls that agree, with the trace induction hypothesis (`tr`: the child calls have a trace
fixed by their public bytes; the pieces with a self call need it). -/
structure GoodPair (C₁ C₂ : Call) : Prop where
  g₁ : Good C₁
  g₂ : Good C₂
  agree : Agree2 C₁ C₂
  tr : DecTraceBelow (rank C₁.m C₁.a)

/-! ## Runs of two calls with one witness -/

/-- A run of both calls: from every pair of start states (the views and memory predicates of the
two calls) the code runs the same accesses `A` (and its own count and calls, which are fixed by `A`
at the end of a finished run, `PubACount.done_counts`), and reaches states that meet the target
views and predicates. -/
def RunPair (C₁ C₂ : Call) (N : Nat) (R₁ R₂ : Regs) (M₁ M₂ : Memory → Prop) (N' : Nat)
    (R₁' R₂' : Regs) (M₁' M₂' : Memory → Prop) : Prop :=
  Placed C₁.e.base C₁.e.cpu.mem → Placed C₂.e.base C₂.e.cpu.mem →
  ∀ s₁ s₂, St C₁.e.base C₁.e.cpu.mem N R₁ M₁ s₁ → St C₂.e.base C₂.e.cpu.mem N R₂ M₂ s₂ →
    ∃ t₁ t₂ A n₁ n₂ cs₁ cs₂, (∀ x ∈ cs₁, x = "ssz_decode_value") ∧ (∀ x ∈ cs₂, x = "ssz_decode_value") ∧
      Seg C₁.e.base C₁.e.cpu.mem s₁ 0 t₁ 0 A n₁ cs₁ ∧ Seg C₂.e.base C₂.e.cpu.mem s₂ 0 t₂ 0 A n₂ cs₂ ∧
      St C₁.e.base C₁.e.cpu.mem N' R₁' M₁' t₁ ∧ St C₂.e.base C₂.e.cpu.mem N' R₂' M₂' t₂

namespace RunPair
variable {C₁ C₂ : Call}

theorem trans {N N1 N2 : Nat} {R₁ R₂ R₁1 R₂1 R₁2 R₂2 : Regs} {M₁ M₂ M₁1 M₂1 M₁2 M₂2 : Memory → Prop}
    (h1 : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ N1 R₁1 R₂1 M₁1 M₂1)
    (h2 : RunPair C₁ C₂ N1 R₁1 R₂1 M₁1 M₂1 N2 R₁2 R₂2 M₁2 M₂2) :
    RunPair C₁ C₂ N R₁ R₂ M₁ M₂ N2 R₁2 R₂2 M₁2 M₂2 := by
  intro p₁ p₂ s₁ s₂ st₁ st₂
  obtain ⟨t₁, t₂, A1, n1, m1, c1, d1, k1, l1, g1, g2, u1, u2⟩ := h1 p₁ p₂ s₁ s₂ st₁ st₂
  obtain ⟨v₁, v₂, A2, n2, m2, c2, d2, k2, l2, g3, g4, w1, w2⟩ := h2 p₁ p₂ t₁ t₂ u1 u2
  refine ⟨v₁, v₂, A1 ++ A2, n1 + n2, m1 + m2, c1 ++ c2, d1 ++ d2, fun x hx => ?_, fun x hx => ?_,
    g1.trans g3, g2.trans g4, w1, w2⟩
  · rcases List.mem_append.mp hx with h | h
    · exact k1 x h
    · exact k2 x h
  · rcases List.mem_append.mp hx with h | h
    · exact l1 x h
    · exact l2 x h

theorem mono {N N' : Nat} {R₁ R₂ R₁a R₂a R₁b R₂b R₁0 R₂0 : Regs}
    {M₁ M₂ M₁a M₂a M₁b M₂b M₁0 M₂0 : Memory → Prop}
    (h : RunPair C₁ C₂ N R₁a R₂a M₁a M₂a N' R₁b R₂b M₁b M₂b)
    (hR₁ : ∀ x v, R₁a x = some v → R₁ x = some v) (hR₂ : ∀ x v, R₂a x = some v → R₂ x = some v)
    (hM₁ : ∀ mem, M₁ mem → M₁a mem) (hM₂ : ∀ mem, M₂ mem → M₂a mem)
    (hR₁' : ∀ x v, R₁0 x = some v → R₁b x = some v) (hR₂' : ∀ x v, R₂0 x = some v → R₂b x = some v)
    (hM₁' : ∀ mem, M₁b mem → M₁0 mem) (hM₂' : ∀ mem, M₂b mem → M₂0 mem) :
    RunPair C₁ C₂ N R₁ R₂ M₁ M₂ N' R₁0 R₂0 M₁0 M₂0 := by
  intro p₁ p₂ s₁ s₂ st₁ st₂
  obtain ⟨t₁, t₂, A, n₁, n₂, cs₁, cs₂, k₁, k₂, g1, g2, u1, u2⟩ := h p₁ p₂ s₁ s₂
    ⟨st₁.pc, st₁.auth, fun x v hx => st₁.known x v (hR₁ x v hx), hM₁ _ st₁.mem⟩
    ⟨st₂.pc, st₂.auth, fun x v hx => st₂.known x v (hR₂ x v hx), hM₂ _ st₂.mem⟩
  exact ⟨t₁, t₂, A, n₁, n₂, cs₁, cs₂, k₁, k₂, g1, g2,
    ⟨u1.pc, u1.auth, fun x v hx => u1.known x v (hR₁' x v hx), hM₁' _ u1.mem⟩,
    ⟨u2.pc, u2.auth, fun x v hx => u2.known x v (hR₂' x v hx), hM₂' _ u2.mem⟩⟩

end RunPair

/-- Two single-call runs with the same accesses make a run of both. -/
theorem RunPair.ofRun {C₁ C₂ : Call} {N N' : Nat} {R₁ R₂ R₁' R₂' : Regs} {M₁ M₂ M₁' M₂' : Memory → Prop}
    {A : List Access} {n₁ n₂ : Nat} {cs₁ cs₂ : List String}
    (hc₁ : ∀ x ∈ cs₁, x = "ssz_decode_value") (hc₂ : ∀ x ∈ cs₂, x = "ssz_decode_value")
    (h₁ : Ssz.RISCV64.ssz_encode_value.E.Run C₁.e.base C₁.e.cpu.mem N R₁ M₁ N' R₁' M₁' A n₁ cs₁)
    (h₂ : Ssz.RISCV64.ssz_encode_value.E.Run C₂.e.base C₂.e.cpu.mem N R₂ M₂ N' R₂' M₂' A n₂ cs₂) :
    RunPair C₁ C₂ N R₁ R₂ M₁ M₂ N' R₁' R₂' M₁' M₂' := by
  intro p₁ p₂ s₁ s₂ st₁ st₂
  obtain ⟨t₁, g₁, u₁⟩ := h₁ p₁ s₁ st₁
  obtain ⟨t₂, g₂, u₂⟩ := h₂ p₂ s₂ st₂
  exact ⟨t₁, t₂, A, n₁, n₂, cs₁, cs₂, hc₁, hc₂, g₁, g₂, u₁, u₂⟩


/-! ## Label outcomes of two calls -/

/-- The label outcome of both calls: the verdicts are equal, and an accepted walk state leads to
label 288 with the target of each call, a refusal to label 280. -/
def OutcomePair (C₁ C₂ : Call) (N : Nat) (R₁ R₂ : Regs) (M₁ M₂ : Memory → Prop)
    (v₁ v₂ : Except Nat DState) : Prop :=
  v₁ = v₂ ∧
  (∀ st, v₁ = .ok st → RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x1c62 (viewOk C₁) (viewOk C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ st mem) (fun mem => Frm C₂ mem ∧ Cur C₂ st mem)) ∧
  (∀ c, v₁ = .error c → RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x1cbe (viewErr C₁ c) (viewErr C₂ c) (Frm C₁) (Frm C₂))

/-- The body of both calls, from 0x1582. -/
def BodyPair (C₁ C₂ : Call) : Prop :=
  OutcomePair C₁ C₂ 0x1582 (view0 C₁) (view0 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (st0 C₁) mem)
    (fun mem => Frm C₂ mem ∧ Cur C₂ (st0 C₂) mem) (inner C₁) (inner C₂)

/-- Label 20 (a vector of fixed size in place). -/
def Out20Pair (C₁ C₂ : Call) : Prop :=
  OutcomePair C₁ C₂ 0x1620 (V20 C₁) (V20 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (st0 C₁) mem)
    (fun mem => Frm C₂ mem ∧ Cur C₂ (st0 C₂) mem) (vec20 C₁) (vec20 C₂)

/-- Label 30 (a variable-size value in place, or a value not in place that is no container). -/
def Out30Pair (C₁ C₂ : Call) : Prop :=
  OutcomePair C₁ C₂ 0x1668 (V30 C₁) (V30 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (stA C₁) mem)
    (fun mem => Frm C₂ mem ∧ Cur C₂ (stA C₂) mem)
    (decPart (D C₁.m C₁.a) C₁.m (childOf C₁) (nodeIndex C₁.m C₁.a) (nd C₁) (rA C₁) (bA C₁) (scope C₁.m C₁.a)
      (endAddr C₁.m C₁.a) (stA C₁))
    (decPart (D C₂.m C₂.a) C₂.m (childOf C₂) (nodeIndex C₂.m C₂.a) (nd C₂) (rA C₂) (bA C₂) (scope C₂.m C₂.a)
      (endAddr C₂.m C₂.a) (stA C₂))

/-- Label 40 (a container). -/
def Out40Pair (C₁ C₂ : Call) : Prop :=
  OutcomePair C₁ C₂ 0x17e8 (V40 C₁) (V40 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (stA C₁) mem)
    (fun mem => Frm C₂ mem ∧ Cur C₂ (stA C₂) mem) (verdF C₁) (verdF C₂)

/-! ## The path groups for two calls -/

/-- **Group A**, two calls: the leaf and the dispatch (the pair form of `GroupAP`). -/
def GroupAT : Prop := ∀ C₁ C₂, GoodPair C₁ C₂ →
  (IsLeaf C₁ → BodyPair C₁ C₂) ∧
  (Is20 C₁ → Out20Pair C₁ C₂ → BodyPair C₁ C₂) ∧
  (Is30 C₁ → Out30Pair C₁ C₂ → BodyPair C₁ C₂) ∧
  (Is40 C₁ → Out40Pair C₁ C₂ → BodyPair C₁ C₂)

/-- **Group B**, two calls: ByteList (label 31) and BitList (label 33). -/
def GroupBT : Prop := ∀ C₁ C₂, GoodPair C₁ C₂ → Is30 C₁ → (nd C₁).kind ≠ kindContainer →
  ((nd C₁).kind = kindByteList ∨ (nd C₁).kind = kindBitList) → Out30Pair C₁ C₂

/-- **Group C**, two calls: a vector of fixed size in place (label 20). -/
def GroupCT : Prop := ∀ C₁ C₂, GoodPair C₁ C₂ → Is20 C₁ → Out20Pair C₁ C₂

/-- **Group D**, two calls: a container at label 30 (variable size in place, or not in place). -/
def GroupDT : Prop := ∀ C₁ C₂, GoodPair C₁ C₂ → Is30 C₁ → (nd C₁).kind = kindContainer → Out30Pair C₁ C₂

/-- **Group E**, two calls: the other kinds at label 30 (loops 52 and 68). -/
def GroupET : Prop := ∀ C₁ C₂, GoodPair C₁ C₂ → Is30 C₁ → (nd C₁).kind ≠ kindContainer →
  (nd C₁).kind ≠ kindByteList → (nd C₁).kind ≠ kindBitList → Out30Pair C₁ C₂

/-- **Group F**, two calls: a container at label 40. -/
def GroupFT : Prop := ∀ C₁ C₂, GoodPair C₁ C₂ → Is40 C₁ → Out40Pair C₁ C₂

/-! ## The head, the tails and the self call for two calls -/

/-- ENTER and the setup, 0x1540 to 0x1582. -/
def HeadPair : Prop := ∀ C₁ C₂, GoodPair C₁ C₂ →
  RunPair C₁ C₂ 0x1540 (viewIn C₁) (viewIn C₂) (fun mem => mem = C₁.e.cpu.mem) (fun mem => mem = C₂.e.cpu.mem)
    0x1582 (view0 C₁) (view0 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (st0 C₁) mem)
    (fun mem => Frm C₂ mem ∧ Cur C₂ (st0 C₂) mem)

/-- Label 288 (accepted) to 0x1cca. -/
def Tail288Pair : Prop := ∀ C₁ C₂, GoodPair C₁ C₂ → ∀ st, SizeOk C₁ st → SizeOk C₂ st →
  RunPair C₁ C₂ 0x1c62 (viewOk C₁) (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ st mem)
    (fun mem => Frm C₂ mem ∧ Cur C₂ st mem) 0x1cca (viewEnd C₁ 0) (viewEnd C₂ 0)
    (fun mem => Frm C₁ mem ∧ Cur C₁ (finOf C₁ st) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (finOf C₂ st) mem)

/-- Label 280 (refused) to 0x1cca. -/
def Tail280Pair : Prop := ∀ C₁ C₂, GoodPair C₁ C₂ → ∀ c,
  RunPair C₁ C₂ 0x1cbe (viewErr C₁ c) (viewErr C₂ c) (Frm C₁) (Frm C₂) 0x1cca (viewEnd C₁ c) (viewEnd C₂ c)
    (Rst C₁) (Rst C₂)

/-! ## The body from the groups -/

theorem out30T_of (hB : GroupBT) (hD : GroupDT) (hE : GroupET) {C₁ C₂ : Call} (g : GoodPair C₁ C₂)
    (h : Is30 C₁) : Out30Pair C₁ C₂ := by
  by_cases k1 : (nd C₁).kind = kindContainer
  · exact hD C₁ C₂ g h k1
  · by_cases k2 : (nd C₁).kind = kindByteList
    · exact hB C₁ C₂ g h k1 (Or.inl k2)
    · by_cases k3 : (nd C₁).kind = kindBitList
      · exact hB C₁ C₂ g h k1 (Or.inr k3)
      · exact hE C₁ C₂ g h k1 k2 k3

/-- **`BodyPair` from the path groups** (the pair form of `body_of_pathsP`). -/
theorem bodyPair_of_groups (hA : GroupAT) (hB : GroupBT) (hC : GroupCT) (hD : GroupDT) (hE : GroupET)
    (hF : GroupFT) : ∀ C₁ C₂, GoodPair C₁ C₂ → BodyPair C₁ C₂ := by
  intro C₁ C₂ g
  obtain ⟨aLeaf, a20, a30, a40⟩ := hA C₁ C₂ g
  by_cases hp : (sl C₁).form = formPlace
  · by_cases hs : (nd C₁).sszSize = 0
    · exact a30 (Or.inl ⟨hp, hs⟩) (out30T_of hB hD hE g (Or.inl ⟨hp, hs⟩))
    · by_cases hk : (nd C₁).kind = kindContainer
      · exact a40 (Or.inl ⟨hp, hs, hk⟩) (hF C₁ C₂ g (Or.inl ⟨hp, hs, hk⟩))
      · by_cases hv : (nd C₁).kind = kindVector
        · exact a20 ⟨hp, hs, hk, hv⟩ (hC C₁ C₂ g ⟨hp, hs, hk, hv⟩)
        · exact aLeaf ⟨hp, hs, hk, hv⟩
  · by_cases hk : (nd C₁).kind = kindContainer
    · exact a40 (Or.inr ⟨hp, hk⟩) (hF C₁ C₂ g (Or.inr ⟨hp, hk⟩))
    · exact a30 (Or.inr ⟨hp, hk⟩) (out30T_of hB hD hE g (Or.inr ⟨hp, hk⟩))

end Ssz.RISCV64.ssz_decode_value.Pub
