import SszProofs.RISCV64.ssz_decode_value.PathF0

/-! Group F, the frame of the proof: the states of the container passes, the two
hypotheses the group carries, and the composition of label outcomes.

- `verdF C`: the verdict of label 40 (`decFields`), the same at every loop state.
- `SIn C st`: in write mode every stored byte of `st` lies in the value region (so a store
  to the stack or to the cursor keeps the stored bytes); `CurF = Cur ∧ SIn`.
- `LocW C l mem`: the frame words `sp + j` named in `l` (the pass locals at 64 to 88).
- `FCall N` (hypothesis): one `DE_CHILD` with `SSZ_FORM_PLACE` from its first store at `N`
  to `N + 0x1a` (after `bnez a0`), for any child call `DecCall` of the walk; the callee
  keeps the callee-saved registers named in `L` and the frame words in `Lw`. Group F uses
  it at 0x80c (label 42) and 0x98e (label 491).
- `PassPos` (hypothesis): after `k` fields of pass 1 `cursor.pos` is the start plus the
  widths of the fields read, within `ctx.end`.
- `Outcome.pre`, `Outcome.le`, `Outcome.weak`: a run before a label outcome.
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

/-- In write mode every stored byte of `st` lies in the value region. -/
def SIn (C : Call) (st : DState) : Prop :=
  writes C.m C.a = true → ∀ p x, lastStore st.writes p = some x → VR C (ofN p)

/-- The cursor and stores of `st`, the stores in the value region. -/
def CurF (C : Call) (st : DState) (mem : Memory) : Prop := Cur C st mem ∧ SIn C st

/-- The frame words `sp + j` named in `l`. -/
def LocW (C : Call) (l : List (Nat × Addr)) (mem : Memory) : Prop :=
  ∀ jv ∈ l, mem.read64 (sp1 C + ofN jv.1) = jv.2

/-- The callee-saved registers a loop may keep across a call (s2, s4 to s10). -/
def SavedOk (L : List (Nat × Addr)) : Prop :=
  ∀ p ∈ L, p.1 = 18 ∨ p.1 = 20 ∨ p.1 = 21 ∨ p.1 = 22 ∨ p.1 = 23 ∨ p.1 = 24 ∨ p.1 = 25 ∨ p.1 = 26

/-- The frame words a loop may keep across a call (sp + 64 to sp + 95). -/
def LocOk (l : List (Nat × Addr)) : Prop := ∀ jv ∈ l, 64 ≤ jv.1 ∧ jv.1 + 8 ≤ 96

/-- The child calls of the call: the walk's `DecCall` relation at the call's entry. -/
def KidF (C : Call) (j : Nat) (t : SlotRef) (sc : Nat) (st : DState) : Prop :=
  DecCall (D C.m C.a) C.m (endAddr C.m C.a) (childFuel (D C.m C.a)) (nodeIndex C.m C.a) (sl C)
    (scope C.m C.a) (st0 C) j t sc st

/-- The budget of one self call block: 13 instructions and the callee. -/
def callBud (C : Call) : Nat := 14 + stepsFor (rank C.m C.a - 1)

/-- **Hypothesis**: one `DE_CHILD` (form `PLACE`) from its first store at `N` (`sd t1, 0(sp)`,
`sd s4, 8(sp)`, `li a7, 0`, `sd a7, 16(sp)`, `sd s9, 24(sp)`, `mv a1, s6`, `mv a0, s1`,
`mv a2, sp`, `mv a3, s3`, `jal`, `bnez a0`) to `N + 0x1a`, or to label 280 with the child's
status. -/
def FCall (N : Nat) : Prop := ∀ C, Good C → ∀ (j : Nat) (t : SlotRef) (sc : Nat) (st : DState),
  KidF C j t sc st → t.form = formPlace →
  ∀ (L : List (Nat × Addr)), SavedOk L → ∀ (Lw : List (Nat × Addr)), LocOk Lw →
  ∀ (R : Regs), (∀ x v, MerkleRec.regsOf (keep C ++ L) x = some v → R x = some v) →
    R 6 = some (ofN t.p) → R 20 = some (ofN t.b) → R 22 = some (ofN ((D C.m C.a).nodeAddr j)) →
    R 25 = some (ofN sc) →
  (∀ st', childOf C j t sc st = .ok st' →
    RunC C N R (fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C Lw mem) (N + 0x1a)
      (MerkleRec.regsOf (keep C ++ L)) (fun mem => Frm C mem ∧ CurF C st' mem ∧ LocW C Lw mem) (callBud C)) ∧
  (∀ x, childOf C j t sc st = .error x → x < 2 ^ 64 ∧
    RunC C N R (fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C Lw mem) 0xc6e (viewErr C x) (Frm C) (callBud C))

/-- **Hypothesis** (reference): after `k` fields of pass 1 `cursor.pos` is the start plus the
widths of the fields read, within `ctx.end`. -/
def PassPos : Prop := ∀ C, Good C → Is40 C → ∀ k, k ≤ (fRecs C).length → ∀ st,
  decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) ((fRecs C).take k) (stA C) = .ok st →
  st.pos = (stA C).pos + (((fRecs C).take k).map (fw (D C.m C.a))).sum ∧ st.pos ≤ endAddr C.m C.a

/-! ## Label outcomes after a run -/

section
variable {C : Call}

theorem Outcome.pre {N N1 : Nat} {R R1 : Regs} {M M1 : Memory → Prop} {v : Except Nat DState} {k1 k2 : Nat}
    (h1 : RunC C N R M N1 R1 M1 k1) (h2 : Outcome C N1 R1 M1 v k2) : Outcome C N R M v (k1 + k2) :=
  ⟨fun st hv => h1.trans (h2.1 st hv), fun c hv => ⟨(h2.2 c hv).1, h1.trans (h2.2 c hv).2⟩⟩

theorem Outcome.le {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {k k' : Nat}
    (h : Outcome C N R M v k) (hk : k ≤ k') : Outcome C N R M v k' :=
  ⟨fun st hv => (h.1 st hv).le hk, fun c hv => ⟨(h.2 c hv).1, (h.2 c hv).2.le hk⟩⟩

theorem Outcome.weak {N : Nat} {R R1 : Regs} {M M1 : Memory → Prop} {v : Except Nat DState} {k : Nat}
    (h : Outcome C N R1 M1 v k) (hR : ∀ x w, R1 x = some w → R x = some w) (hM : ∀ mem, M mem → M1 mem) :
    Outcome C N R M v k :=
  ⟨fun st hv => (h.1 st hv).mono hR hM (fun _ _ h => h) (fun _ h => h),
    fun c hv => ⟨(h.2 c hv).1, (h.2 c hv).2.mono hR hM (fun _ _ h => h) (fun _ h => h)⟩⟩

/-- A refusal run gives the outcome of a verdict that is that refusal. -/
theorem Outcome.ofErr {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {c k : Nat}
    (hv : v = .error c) (hc : c < 2 ^ 64) (h : RunC C N R M 0xc6e (viewErr C c) (Frm C) k) :
    Outcome C N R M v k := by
  subst hv
  refine ⟨fun st hst => by cases hst, fun c' hc' => ?_⟩
  cases hc'; exact ⟨hc, h⟩

/-- An accepting run gives the outcome of a verdict that is that acceptance. -/
theorem Outcome.ofOk {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {st : DState} {k : Nat}
    (hv : v = .ok st) (h : RunC C N R M 0xc12 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) k) :
    Outcome C N R M v k := by
  subst hv
  refine ⟨fun st' hst => ?_, fun c' hc' => by cases hc'⟩
  cases hst; exact h

end

/-! ## Views as lists -/

theorem regsOf_app_left {l1 l2 : List (Nat × Addr)} {x : Reg} {v : Addr}
    (h : MerkleRec.regsOf l1 x = some v) : MerkleRec.regsOf (l1 ++ l2) x = some v := by
  unfold MerkleRec.regsOf at h ⊢
  induction l1 with
  | nil => simp at h
  | cons p l ih =>
    simp only [List.cons_append, List.lookup_cons] at h ⊢
    split
    · split at h
      · exact h
      · contradiction
    · split at h
      · contradiction
      · exact ih h

theorem regsOf_app_cases {l1 l2 : List (Nat × Addr)} {x : Reg} {v : Addr}
    (h : MerkleRec.regsOf (l1 ++ l2) x = some v) :
    MerkleRec.regsOf l1 x = some v ∨ MerkleRec.regsOf l2 x = some v := by
  unfold MerkleRec.regsOf at h ⊢
  induction l1 with
  | nil => exact Or.inr h
  | cons p l ih =>
    simp only [List.cons_append, List.lookup_cons] at h ⊢
    split
    · split at h
      · exact Or.inl h
      · contradiction
    · split at h
      · contradiction
      · exact ih h

end Ssz.RISCV64.ssz_decode_value
