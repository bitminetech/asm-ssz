import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsSpanStep

/-! The measured field-span loop validates the common spans before invoking any variable child. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_decode_value.PF

def ContainerBodiesAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v i : Nat} {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ : DState}
    {f : TypeField} {rest : List TypeField},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → p₂.pos = p₁.pos → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    P49 e₁ m₁ a u₁ V₁ v p₁ s₁ f rest i → P49 e₂ m₂ a u₂ V₂ v p₂ s₂ f rest i →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 4000000 in
private theorem field_spans_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {base i0 : Nat}
    {p₁ p₂ s₁ s₂ : DState} {f0 : TypeField} {rest : List TypeField}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (w₁ : ctxWrite m₁ a.ctx = 0) (w₂ : ctxWrite m₂ a.ctx = 0) (posEq : p₂.pos = p₁.pos)
    (posDone : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64) (tail : ContainerBodiesAt m₁ a) (d : Nat) :
    ∀ {u₁ u₂ : Cpu} {V₁ V₂ : Nat → Val} {i q : Nat}, q + d = (f0 :: rest).length →
      P47 e₁ m₁ a u₁ V₁ base p₁ s₁ f0 rest i0 i q → P47 e₂ m₂ a u₂ V₂ base p₂ s₂ f0 rest i0 i q →
      PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  induction d with
  | zero =>
    intro u₁ u₂ V₁ V₂ i q H L₁ L₂
    have qLt := posF_lt L₁.hP
    omega
  | succ d ih =>
    intro u₁ u₂ V₁ V₂ i q bound L₁ L₂
    obtain ⟨n, t₁, v₁, t₂, v₂, P₁, P₂, END, O⟩ :=
      @field_span_same e₁ e₂ m₁ m₂ a u₁ u₂ V₁ V₂ p₁ p₂ s₁ s₂ f0 rest base i0 i q h₁ h₂ E A w₁ w₂ posEq L₁ L₂
    cases END with
    | refusal H => exact ⟨_, _, _, _, _, P₁, P₂, H, O⟩
    | done F₁ F₂ => exact paired_prefix P₁ P₂ O (tail h₁ h₂ E A w₁ w₂ posEq posDone next F₁ F₂)
    | next N₁ N₂ => exact paired_prefix P₁ P₂ O (ih (by omega) N₁ N₂)

set_option maxHeartbeats 4000000 in
theorem container_of_variable_bodies {m₁ : Bytes} {a : Args}
    (tail : ContainerBodiesAt m₁ a) : ContainerSpansAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ v i V₁ V₂ p₁ p₂ s₁ s₂ f rest₁ rest₂ h₁ h₂ E A w₁ w₂ posEq pos next L₁ L₂
  have fields := A.fieldList h₁.entry L₁.hF.1
  have restEq : rest₂ = rest₁ := by
    have all := L₂.hfl.symm.trans ((congrArg (List.filter fieldVariable) fields).trans L₁.hfl)
    exact List.cons.inj all |>.2
  subst rest₂
  exact field_spans_loop h₁ h₂ E A w₁ w₂ posEq pos next tail (f :: rest₁).length (by simp) L₁ L₂

end Ssz.X86_64.ssz_decode_value.DecodePub
