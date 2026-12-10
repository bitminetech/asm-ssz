import SszProofs.RISCV64.ssz_decode_value.PathF0
import SszProofs.RISCV64.ssz_decode_value.SelfCallDefs

/-! Group F, the frame of the proof: the states of the container passes, the hypotheses the
group carries, and the composition of label outcomes.

Group F has child calls, so it is proved with per-state runs (`RunP`, `OutcomeP`,
SelfCallDefs.lean): `Out40P`, `GroupFP` (see the handoff note, "Paths.lean change requests").

- `verdF C`: the verdict of label 40 (`decFields`), the same at every loop state.
- `SIn C st`: in write mode every stored byte of `st` lies in the value region (so a store
  to the stack or to the cursor keeps the stored bytes); `CurF = Cur ∧ SIn`.
- `LocW C l mem`: the frame words `sp + j` named in `l` (the pass locals at 64 to 88).
- `KidF`: the child calls of the call (the caller's `TopCall`).
- Hypotheses: `PassPos` (pass 1 moves `cursor.pos` by the widths of the fields, within
  `ctx.end`), `KidStoresIn` (a child's stores lie in the caller's value region),
  `KidWrite` (`WriteCallF` at every child call).
- `OutcomeP.pre`, `OutcomeP.le`, `OutcomeP.weak`, `OutcomeP.ofErr`, `OutcomeP.ofOk`.
-/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall FieldsAt)
open Ssz.Proofs.Reference.EncodeComposes (fw)

local notation "ofN" => BitVec.ofNat 64

/-- The verdict of label 40. -/
def verdF (C : Call) : Except Nat DState :=
  decFields (D C.m C.a) C.m (childOf C) (nd C) (sl C).p (scope C.m C.a) (endAddr C.m C.a) (stA C)

/-- Label 40 with per-state runs. -/
def Out40P (C : Call) (k : Nat) : Prop :=
  OutcomeP C 0x17e8 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) (verdF C) k

/-- **Group F** with per-state runs. -/
def GroupFP : Prop := ∀ C, Good C → Is40 C → Out40P C (kL C)

/-- In write mode every stored byte of `st` lies in the value region. -/
def SIn (C : Call) (st : DState) : Prop :=
  writes C.m C.a = true → ∀ p x, lastStore st.writes p = some x → VR C (ofN p)

/-- The cursor and stores of `st`, the stores in the value region. -/
def CurF (C : Call) (st : DState) (mem : Memory) : Prop := Cur C st mem ∧ SIn C st

/-- The frame words `sp + j` named in `l`. -/
def LocW (C : Call) (l : List (Nat × Addr)) (mem : Memory) : Prop :=
  ∀ jv ∈ l, mem.read64 (sp1 C + ofN jv.1) = jv.2

/-- The child calls of the call: the walk's `DecCall` relation at the call's entry. -/
abbrev KidF (C : Call) (j : Nat) (t : SlotRef) (sc : Nat) (st : DState) : Prop :=
  DecCall (D C.m C.a) C.m (endAddr C.m C.a) (childFuel (D C.m C.a)) (nodeIndex C.m C.a) (sl C)
    (scope C.m C.a) (st0 C) j t sc st

/-- **Hypothesis** (reference): after `k` fields of pass 1 `cursor.pos` is the start plus the
widths of the fields read, within `ctx.end`. -/
def PassPos : Prop := ∀ C, Good C → Is40 C → ∀ k, k ≤ (fRecs C).length → ∀ st,
  decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) ((fRecs C).take k) (stA C) = .ok st →
  st.pos = (stA C).pos + (((fRecs C).take k).map (fw (D C.m C.a))).sum ∧ st.pos ≤ endAddr C.m C.a

/-- **Hypothesis** (reference): the stores of an accepted child call lie in the caller's value
region when the caller's earlier ones do. -/
def KidStoresIn : Prop := ∀ C, Good C → ∀ j t sc st st', KidF C j t sc st → SIn C st →
  childOf C j t sc st = .ok st' → SIn C st'

/-- **Hypothesis** (reference, `DecodeRequests2.write_call_fresh`): `WriteCallF` at every child call
whose earlier stores lie in the value region (write mode). -/
def KidWrite : Prop := ∀ C, Good C → writes C.m C.a = true → ∀ j t sc st, KidF C j t sc st →
  Ssz.Proofs.Reference.DecodeRequests.WalkStoresIn C.m C.a st → WriteCallF C.m C.a j t sc st

/-! ## Label outcomes after a run -/

section
variable {C : Call}

theorem OutcomeP.pre {N N1 : Nat} {R R1 : Regs} {M M1 : Memory → Prop} {v : Except Nat DState} {k1 k2 : Nat}
    (h1 : RunP C N R M N1 R1 M1 k1) (h2 : OutcomeP C N1 R1 M1 v k2) : OutcomeP C N R M v (k1 + k2) :=
  ⟨fun st hv => h1.trans (h2.1 st hv), fun c hv => ⟨(h2.2 c hv).1, h1.trans (h2.2 c hv).2⟩⟩

theorem OutcomeP.le {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {k k' : Nat}
    (h : OutcomeP C N R M v k) (hk : k ≤ k') : OutcomeP C N R M v k' :=
  ⟨fun st hv => (h.1 st hv).le hk, fun c hv => ⟨(h.2 c hv).1, (h.2 c hv).2.le hk⟩⟩

theorem OutcomeP.weak {N : Nat} {R R1 : Regs} {M M1 : Memory → Prop} {v : Except Nat DState} {k : Nat}
    (h : OutcomeP C N R1 M1 v k) (hR : ∀ x w, R1 x = some w → R x = some w) (hM : ∀ mem, M mem → M1 mem) :
    OutcomeP C N R M v k :=
  ⟨fun st hv => (h.1 st hv).mono hR hM (fun _ _ h => h) (fun _ h => h),
    fun c hv => ⟨(h.2 c hv).1, (h.2 c hv).2.mono hR hM (fun _ _ h => h) (fun _ h => h)⟩⟩

/-- A refusal run gives the outcome of a verdict that is that refusal. -/
theorem OutcomeP.ofErr {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {c k : Nat}
    (hv : v = .error c) (hc : c < 2 ^ 64) (h : RunP C N R M 0x1cbe (viewErr C c) (Frm C) k) :
    OutcomeP C N R M v k := by
  subst hv
  refine ⟨fun st hst => (by cases hst), fun c' hc' => ?_⟩
  injection hc' with e; subst e; exact ⟨hc, h⟩

/-- An accepting run gives the outcome of a verdict that is that acceptance. -/
theorem OutcomeP.ofOk {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {st : DState} {k : Nat}
    (hv : v = .ok st) (h : RunP C N R M 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) k) :
    OutcomeP C N R M v k := by
  subst hv
  refine ⟨fun st' hst => ?_, fun c' hc' => (by cases hc')⟩
  injection hst with e; subst e; exact h

/-- Case split on a fact. -/
theorem OutcomeP.cases {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {k : Nat} (P : Prop)
    (h1 : P → OutcomeP C N R M v k) (h2 : ¬P → OutcomeP C N R M v k) : OutcomeP C N R M v k := by
  by_cases hp : P
  · exact h1 hp
  · exact h2 hp

end

/-! ## Views as lists -/

/-- Weaken a run's end view to a view list, `rfl` first (`decide` on symbolic values unfolds
the descriptor reads). -/
macro "wkrF" : tactic => `(tactic| (apply Ssz.RISCV64.MerkleRec.regsOf_weaken; simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; and_intros <;> first | rfl | decide))

theorem lookup_cons' {a : Nat} {w : Addr} {l : List (Nat × Addr)} {n : Nat} :
    ((a, w) :: l).lookup n = if n = a then some w else l.lookup n := by
  rw [List.lookup_cons]
  by_cases h : n = a
  · subst h; simp
  · have hb : (n == a) = false := by simpa using h
    rw [hb, if_neg h]

theorem regsOf_app_left {l1 l2 : List (Nat × Addr)} {x : Reg} {v : Addr}
    (h : MerkleRec.regsOf l1 x = some v) : MerkleRec.regsOf (l1 ++ l2) x = some v := by
  unfold MerkleRec.regsOf at h ⊢
  induction l1 with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, w⟩ := p
    rw [List.cons_append, lookup_cons']
    rw [lookup_cons'] at h
    split
    · rwa [if_pos (by assumption)] at h
    · rw [if_neg (by assumption)] at h; exact ih h

theorem regsOf_app_cases {l1 l2 : List (Nat × Addr)} {x : Reg} {v : Addr}
    (h : MerkleRec.regsOf (l1 ++ l2) x = some v) :
    MerkleRec.regsOf l1 x = some v ∨ MerkleRec.regsOf l2 x = some v := by
  unfold MerkleRec.regsOf at h ⊢
  induction l1 with
  | nil => exact Or.inr h
  | cons p l ih =>
    obtain ⟨a, w⟩ := p
    rw [List.cons_append, lookup_cons'] at h
    rw [lookup_cons']
    split
    · rw [if_pos (by assumption)] at h; exact Or.inl h
    · rw [if_neg (by assumption)] at h; exact ih h

end Ssz.RISCV64.ssz_decode_value
