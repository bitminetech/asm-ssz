import SszProofs.RISCV64.ssz_decode_value.PubGF2

/-! Group F for two calls, part 3: the outcome tools, and pass 1 of the two calls is the same walk
(`passSame`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall FieldsAt fields_err)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.Frame

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C₁ C₂ : Call}

/-! ## Outcome tools (the verdict is that of `C₁` for both calls) -/

theorem OutcomePair.preF {N N1 : Nat} {R₁ R₂ R₁1 R₂1 : Regs} {M₁ M₂ M₁1 M₂1 : Memory → Prop}
    {v₁ v₂ : Except Nat DState}
    (h1 : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ N1 R₁1 R₂1 M₁1 M₂1) (h2 : OutcomePair C₁ C₂ N1 R₁1 R₂1 M₁1 M₂1 v₁ v₂) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨h2.1, fun st e => h1.trans (h2.2.1 st e), fun c e => h1.trans (h2.2.2 c e)⟩

theorem OutcomePair.weakF {N : Nat} {R₁ R₂ R₁1 R₂1 : Regs} {M₁ M₂ M₁1 M₂1 : Memory → Prop}
    {v₁ v₂ : Except Nat DState} (h : OutcomePair C₁ C₂ N R₁1 R₂1 M₁1 M₂1 v₁ v₂)
    (hR₁ : ∀ x w, R₁1 x = some w → R₁ x = some w) (hR₂ : ∀ x w, R₂1 x = some w → R₂ x = some w)
    (hM₁ : ∀ mem, M₁ mem → M₁1 mem) (hM₂ : ∀ mem, M₂ mem → M₂1 mem) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨h.1, fun st e => (h.2.1 st e).mono hR₁ hR₂ hM₁ hM₂ (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h),
    fun c e => (h.2.2 c e).mono hR₁ hR₂ hM₁ hM₂ (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)⟩

theorem OutcomePair.errF {N : Nat} {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} {v₁ v₂ : Except Nat DState} {c : Nat}
    (hv : v₁ = v₂) (h₁ : v₁ = .error c)
    (h : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x1cbe (viewErr C₁ c) (viewErr C₂ c) (Frm C₁) (Frm C₂)) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨hv, fun st e => (by rw [h₁] at e; cases e), fun c' e => (by rw [h₁] at e; cases e; exact h)⟩

theorem OutcomePair.okF {N : Nat} {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} {v₁ v₂ : Except Nat DState} {st : DState}
    (hv : v₁ = v₂) (h₁ : v₁ = .ok st)
    (h : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x1c62 (viewOk C₁) (viewOk C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ st mem) (fun mem => Frm C₂ mem ∧ Cur C₂ st mem)) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨hv, fun st' e => (by rw [h₁] at e; cases e; exact h), fun c e => (by rw [h₁] at e; cases e)⟩

/-! ## Pass 1 of the two calls is the same walk -/

theorem nodeRecSame (g : Good C₁) (h : Agree2 C₁ C₂) {j : Nat} (hj : j < (D C₁.m C₁.a).nodesCount) :
    nodeRec (D C₂.m C₂.a) j = nodeRec (D C₁.m C₁.a) j := by
  have e : D C₂.m C₂.a = D C₂.m C₁.a := by rw [h.a]; rfl
  rw [e]; exact nodeRec_same (Agree2.nums g h).1 hj

/-- The child call of a fixed field of pass 1 is the same for both calls. -/
theorem childSameF (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat} (hk₁ : k < (fRecs C₁).length)
    (hk₂ : k < (fRecs C₂).length) {st : DState}
    (hcall : TopCall C₁.m C₁.a (fR C₁ k hk₁).node ⟨(sl C₁).p + (fR C₁ k hk₁).memOffset, (sl C₁).p, formPlace⟩
      (nodeRec (D C₁.m C₁.a) (fR C₁ k hk₁).node).sszSize st) :
    childOf C₂ (fR C₂ k hk₂).node ⟨(sl C₂).p + (fR C₂ k hk₂).memOffset, (sl C₂).p, formPlace⟩
      (nodeRec (D C₂.m C₂.a) (fR C₂ k hk₂).node).sszSize st =
    childOf C₁ (fR C₁ k hk₁).node ⟨(sl C₁).p + (fR C₁ k hk₁).memOffset, (sl C₁).p, formPlace⟩
      (nodeRec (D C₁.m C₁.a) (fR C₁ k hk₁).node).sszSize st := by
  obtain ⟨hjn, -, -⟩ := fFacts g.ent h40.kind hk₁
  rw [fR_same g h h40 hk₂ hk₁, nodeRecSame g h hjn, Agree2.sl g h]
  exact childOfAgree g h hcall

/-- Pass 1 of both calls reaches the same state after `k` fields. -/
theorem passSame (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) :
    ∀ k, k ≤ (fRecs C₁).length →
      decFixedPass (D C₂.m C₂.a) (childOf C₂) (sl C₂).p (endAddr C₂.m C₂.a) ((fRecs C₂).take k) (stA C₂) =
      decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) ((fRecs C₁).take k) (stA C₁) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Agree2.stA g h]
    unfold decFixedPass
    simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have hk₁ : k < (fRecs C₁).length := by omega
    have hk₂ : k < (fRecs C₂).length := by rw [fRecs_same g h h40]; exact hk₁
    rcases hp : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) ((fRecs C₁).take k)
        (stA C₁) with x | st
    · have e1 := fPass_err (fs := (fRecs C₁).take (k + 1)) (k := k)
        (by rw [List.take_take, Nat.min_eq_left (by omega)]; exact hp)
      have e2 := fPass_err (fs := (fRecs C₂).take (k + 1)) (k := k)
        (by rw [List.take_take, Nat.min_eq_left (by omega)]; rw [ih]; exact hp)
      rw [e1, e2]
    · have hp₂ := ih.trans hp
      have s1 := fPass_succ (c := childOf C₁) (v := (sl C₁).p) (e := endAddr C₁.m C₁.a) hk₁ hp
      have s2 := fPass_succ (c := childOf C₂) (v := (sl C₂).p) (e := endAddr C₂.m C₂.a) hk₂ hp₂
      rw [s1, s2]
      have hc2 : fieldVariable (fR C₂ k hk₂) = fieldVariable (fR C₁ k hk₁) := by rw [fR_same g h h40 hk₂ hk₁]
      cases hvb : fieldVariable (fR C₁ k hk₁)
      · have hc : KidF C₁ (fR C₁ k hk₁).node ⟨(sl C₁).p + (fR C₁ k hk₁).memOffset, (sl C₁).p, formPlace⟩
            (nodeRec (D C₁.m C₁.a) (fR C₁ k hk₁).node).sszSize st :=
          DecCall.fixedField (sl C₁).p (stA C₁) (fieldsAt40 h40) k hk₁ hvb st hp
        simp only [hc2, hvb, Bool.false_eq_true, if_false]
        exact childSameF g h h40 hk₁ hk₂ hc
      · simp only [hc2, hvb, if_true]
        rw [Agree2.endAddr g h]

end

end Ssz.RISCV64.ssz_decode_value.Pub
