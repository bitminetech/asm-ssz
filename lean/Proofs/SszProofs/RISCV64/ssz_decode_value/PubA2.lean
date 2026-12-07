import SszProofs.RISCV64.ssz_decode_value.PubA
import SszProofs.Reference.DecodeWalkAgree

/-! The verdicts of two agreeing calls (P0).

`inner_agree` (the body's verdict `inner` is equal for two calls whose memories agree on `pubRead`)
is the reference statement `DecodeAgree.stepInner_agree_of_valid` (RT1). The label verdicts (`vec20`,
`verd30`, `verdF`) follow: at each label the body's verdict `inner` is that label's verdict
(`inner_is20`, `inner_is30`, `inner_is40`). No hypothesis is taken. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)

/-- The verdict at label 30. -/
def verd30 (C : Call) : Except Nat DState :=
  decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C) (scope C.m C.a)
    (endAddr C.m C.a) (stA C)

section
variable {C : Call}

theorem inner_is20 (h : Is20 C) : inner C = vec20 C := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : (slotRef C.m C.a).form = formPlace := h1
  have h2' : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize ≠ 0 := h2
  have h3' : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind ≠ kindContainer := h3
  have h4' : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindVector := h4
  have hv : kindVector ≠ kindContainer := by rw [← h4']; exact h3'
  rw [inner_eq]
  simp only [stepInner, vec20, nd, sl, childOf, h1', h2', hv, h4', ne_eq, not_true_eq_false, if_false, if_true] <;> rfl

theorem inner_is30 (h : Is30 C) : inner C = verd30 C := by
  rw [inner_eq]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (slotRef C.m C.a).form = formPlace := h1
    have h2' : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize = 0 := h2
    simp only [stepInner, verd30, nd, sl, stA, rA, bA, childOf, h1', h2', ne_eq, not_true_eq_false, if_false,
      if_true]
  · have h1' : (slotRef C.m C.a).form ≠ formPlace := h1
    have h2' : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind ≠ kindContainer := h2
    simp only [stepInner, verd30, nd, sl, stA, rA, bA, childOf, h1', h2', ne_eq, not_false_eq_true, if_true,
      if_false]

theorem inner_is40 (h : Is40 C) : inner C = verdF C := by
  rw [inner_eq]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have h1' : (slotRef C.m C.a).form = formPlace := h1
    have h2' : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize ≠ 0 := h2
    have h3' : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer := h3
    simp only [stepInner, verdF, nd, sl, stA, childOf, h1', h2', h3', ne_eq, not_true_eq_false, if_false, if_true,
      not_false_eq_true]
  · have h1' : (slotRef C.m C.a).form ≠ formPlace := h1
    have h2' : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer := h2
    simp only [stepInner, verdF, nd, sl, stA, childOf, h1', h2', ne_eq, not_false_eq_true, if_true, if_false]

end

section
variable {C₁ C₂ : Call}

set_option maxHeartbeats 2000000 in
/-- The body's verdict of two agreeing calls (reference request RT1). -/
theorem Agree2.inner (g : Good C₁) (h : Agree2 C₁ C₂) : inner C₁ = inner C₂ := by
  obtain ⟨hco, -, -⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C₁.m C₁.a g.ent []
  have hco' : Ssz.Proofs.Reference.DecodeEntry2.CallOk (D C₁.m C₁.a) (Ssz.Contract.DecodeValue.endAddr C₁.m C₁.a) (Ssz.Contract.DecodeValue.pos C₁.m C₁.a)
      (childFuel (D C₁.m C₁.a) + 1) (Ssz.Contract.DecodeValue.nodeIndex C₁.m C₁.a) (Ssz.Contract.DecodeValue.slotRef C₁.m C₁.a) (Ssz.Contract.DecodeValue.scope C₁.m C₁.a) (Ssz.RISCV64.ssz_decode_value.st0 C₁) := hco
  have key := Ssz.Proofs.Reference.DecodeAgree.stepInner_agree_of_valid (m := C₁.m) (m' := C₂.m) (d := C₁.a.desc)
    (e := Ssz.Contract.DecodeValue.endAddr C₁.m C₁.a) (pos0 := Ssz.Contract.DecodeValue.pos C₁.m C₁.a) (F := childFuel (D C₁.m C₁.a))
    (hdv := g.ent.1.1) (fun p hp => h.mem p (Or.inl hp)) (fun p hp => h.mem p (Or.inr (Or.inr (Or.inr (Or.inr hp)))))
    hco'
  obtain ⟨hS, hi, hr, hsc, hp, hn, he, hw⟩ := Agree2.nums g h
  have hf : childFuel (D C₂.m C₁.a) = childFuel (D C₁.m C₁.a) := by
    unfold childFuel; rw [hS.nodesCount]
  rw [inner_eq, inner_eq]
  by_cases hpl : (Ssz.RISCV64.ssz_decode_value.sl C₁).form = formPlace
  · rw [Agree2.st0 g h hpl, h.a, D_room, nodeIndex_room, slotRef_room, scope_room, endAddr_room, hi, hr, hsc, he, hf]
    exact key.symm
  · rw [h.a, D_room, nodeIndex_room, slotRef_room, scope_room, endAddr_room, hi, hr, hsc, he, hf]
    refine key.symm.trans ?_
    change (slotRef C₁.m C₁.a).form ≠ formPlace at hpl
    simp only [Ssz.Proofs.Reference.DecodeAgree.stepInner, Ssz.RISCV64.ssz_decode_value.stepInner, if_pos hpl]
    have hh : ∀ n, ({Ssz.RISCV64.ssz_decode_value.st0 C₁ with next := n} : DState) = {Ssz.RISCV64.ssz_decode_value.st0 C₂ with next := n} := by
      intro n
      unfold Ssz.RISCV64.ssz_decode_value.st0
      rw [Agree2.pos g h]
    rw [hh]
    rfl

theorem Agree2.vec20 (g : Good C₁) (h : Agree2 C₁ C₂) (h20 : Is20 C₁) :
    vec20 C₁ = vec20 C₂ := by
  rw [← inner_is20 h20, ← inner_is20 ((Agree2.is20 g h).mpr h20)]
  exact Agree2.inner g h

theorem Agree2.decPart (g : Good C₁) (h : Agree2 C₁ C₂) (h30 : Is30 C₁) :
    verd30 C₁ = verd30 C₂ := by
  rw [← inner_is30 h30, ← inner_is30 ((Agree2.is30 g h).mpr h30)]
  exact Agree2.inner g h

theorem Agree2.verdF (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) :
    verdF C₁ = verdF C₂ := by
  rw [← inner_is40 h40, ← inner_is40 ((Agree2.is40 g h).mpr h40)]
  exact Agree2.inner g h

end

end Ssz.RISCV64.ssz_decode_value.Pub
