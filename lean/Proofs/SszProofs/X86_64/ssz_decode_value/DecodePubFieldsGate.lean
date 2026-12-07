import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsFirstOffset
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableTable

/-! The same first variable record determines the offset check and starts span validation. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_decode_value.PF

def ContainerSpansAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v i : Nat} {V₁ V₂ : Nat → Val}
    {p₁ p₂ s₁ s₂ : DState} {f : TypeField} {rest₁ rest₂ : List TypeField},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → p₂.pos = p₁.pos → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    P47 e₁ m₁ a u₁ V₁ v p₁ s₁ f rest₁ i i 0 → P47 e₂ m₂ a u₂ V₂ v p₂ s₂ f rest₂ i i 0 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 3500000 in
private theorem first_field_index_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {v i₁ i₂ : Nat} {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ : DState}
    (h : entry m₁ a) (A : InputsAgree m₁ m₂ a)
    (P₁ : P46 e₁ m₁ a u₁ V₁ v p₁ s₁ i₁) (P₂ : P46 e₂ m₂ a u₂ V₂ v p₂ s₂ i₂) : i₂ = i₁ := by
  have fields := A.fieldList h P₁.hF.1
  by_cases lt : i₂ < i₁
  · have l₁ : i₂ < (fsl m₁ a).length := by have := P₁.hi; omega
    have eq := @InputsAgree.fieldRecord m₁ m₂ a A h P₁.hF.1 i₂ l₁ P₂.hi
    simp only [List.get_eq_getElem] at eq
    have inactive := P₁.hb i₂ l₁ lt
    have : true = false := P₂.hv.symm.trans ((congrArg fieldVariable eq).trans inactive)
    exact Bool.noConfusion this
  · by_cases gt : i₁ < i₂
    · have l₂ : i₁ < (fsl m₂ a).length := by have := P₂.hi; omega
      have eq := @InputsAgree.fieldRecord m₁ m₂ a A h P₁.hF.1 i₁ P₁.hi l₂
      simp only [List.get_eq_getElem] at eq
      have inactive := P₂.hb i₁ l₂ gt
      have : true = false := P₁.hv.symm.trans ((congrArg fieldVariable eq).symm.trans inactive)
      exact Bool.noConfusion this
    · omega

private theorem first_offset_plain (m : Bytes) (p s : DState) (f : TypeField) :
    ∀ i ∈ fields_first_gate_code m p s f, isCall i = false := by
  intro i hi
  have plain : (fields_first_gate_code m p s f).all (fun i => !isCall i) = true := by
    unfold fields_first_gate_code
    by_cases first : u32At m (p.pos + f.sszOffset) = s.pos - p.pos <;>
      simp only [first, if_true, if_false] <;> decide
  have found := List.all_eq_true.mp plain i hi
  rwa [Bool.not_eq_true'] at found

set_option maxHeartbeats 5500000 in
theorem container_of_span_validator {m₁ : Bytes} {a : Args}
    (tail : ContainerSpansAt m₁ a) : ContainerVariableAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ v i₁ i₂ V₁ V₂ p₁ p₂ s₁ s₂ h₁ h₂ E A w₁ w₂ initialPos posEq next P₁ P₂
  have same := @first_field_index_same e₁ e₂ m₁ m₂ a u₁ u₂ v i₁ i₂ V₁ V₂ p₁ p₂ s₁ s₂ h₁.entry A P₁ P₂
  subst i₂
  have kind₁ := P₁.hF.1
  have kind₂ := P₂.hF.1
  let f := (fsl m₁ a).get ⟨i₁, P₁.hi⟩
  have recEq := @InputsAgree.fieldRecord m₁ m₂ a A h₁.entry kind₁ i₁ P₁.hi P₂.hi
  have hf₁ := (@List.get_eq_getElem TypeField (fsl m₁ a) ⟨i₁, P₁.hi⟩).symm
  have hf₂ := (@List.get_eq_getElem TypeField (fsl m₂ a) ⟨i₁, P₂.hi⟩).symm.trans recEq
  have hof := PF.offFit h₁.entry kind₁ P₁.hF P₁.pos P₁.pe i₁ P₁.hi P₁.hv
  have readEq : u32At m₂ (p₂.pos + f.sszOffset) = u32At m₁ (p₁.pos + f.sszOffset) := by
    rw [initialPos]
    apply A.offset32
    exact hof
  obtain ⟨t₁, v₁, n₁, Q₁, C₁, I₁, O₁⟩ := @fields_first_gate_run e₁ m₁ a u₁ V₁ v p₁ s₁ i₁ f h₁ kind₁ P₁ hf₁
  obtain ⟨t₂, v₂, n₂, Q₂, C₂, I₂, O₂⟩ := @fields_first_gate_run e₂ m₂ a u₂ V₂ v p₂ s₂ i₁ f h₂ kind₂ P₂ hf₂
  have code : fields_first_gate_code m₂ p₂ s₂ f = fields_first_gate_code m₁ p₁ s₁ f := by
    unfold fields_first_gate_code
    rw [readEq, posEq, initialPos]
  rw [code] at I₂
  have len : n₂ = n₁ := by
    rw [← Q₂.len, ← Q₁.len, ← List.length_map (f := Prod.snd) (as := t₁),
      ← List.length_map (f := Prod.snd) (as := t₂), I₁, I₂]
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ (first_offset_plain m₁ p₁ s₁ f)
    rw [I₁] at O₁
    rw [I₂] at O₂
    rw [O₁, O₂]
    have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
    unfold fields_first_gate_access
    rw [readEq, posEq, initialPos, A.fieldAddr h₁.entry, sp]
  apply paired_prefix Q₁ (len ▸ Q₂) O
  have sameSpan : u32At m₂ (p₂.pos + f.sszOffset) = s₂.pos - p₂.pos ↔
      u32At m₁ (p₁.pos + f.sszOffset) = s₁.pos - p₁.pos := by rw [readEq, posEq, initialPos]
  cases C₁ with
  | bad b₁ F₁ ip₁ bad =>
    cases C₂ with
    | bad _ F₂ ip₂ _ =>
      exact paired_refusal_stub h₁ h₂ E A F₁.core F₂.core F₁.cur F₂.cur w₁ w₂ ip₁ ip₂ bad
        (by decide) i2098_l i2103_l (by decide) (by rw [offset_eq]; rfl)
    | good accept _ => exact (b₁ (sameSpan.mp accept)).elim
  | good ok₁ F₁ =>
    cases C₂ with
    | bad bad₂ _ _ _ => exact (bad₂ (sameSpan.mpr ok₁)).elim
    | good _ F₂ => exact tail h₁ h₂ E A w₁ w₂ initialPos posEq next F₁ F₂

end Ssz.X86_64.ssz_decode_value.DecodePub
