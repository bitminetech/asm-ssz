import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsBodyStep
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsSpanLoop


/-! Every variable field's checked body contributes to the complete measured container trace. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_decode_value.PF

set_option maxHeartbeats 4500000 in
private theorem field_body_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {base : Nat}
    {p₁ p₂ s₁ s₂ : DState} {f0 : TypeField} {rest : List TypeField}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (pPos : p₂.pos = p₁.pos) (d : Nat) :
    ∀ {u₁ u₂ : Cpu} {V₁ V₂ : Nat → Val} {i q : Nat} {cur₁ cur₂ : DState}, q + d = (f0 :: rest).length →
      cur₂.pos = cur₁.pos → cur₂.next % 2 ^ 64 = cur₁.next % 2 ^ 64 →
      P491 e₁ m₁ a u₁ V₁ base p₁ s₁ f0 rest i q cur₁ → P491 e₂ m₂ a u₂ V₂ base p₂ s₂ f0 rest i q cur₂ →
      PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  induction d with
  | zero =>
    intro u₁ u₂ V₁ V₂ i q cur₁ cur₂ size pos next L₁ L₂
    have lt := posF_lt L₁.hP
    omega
  | succ d ih =>
    intro u₁ u₂ V₁ V₂ i q cur₁ cur₂ size pos next L₁ L₂
    obtain ⟨n, t₁, v₁, t₂, v₂, P₁, P₂, out, O⟩ :=
      @field_body_iter_same e₁ e₂ m₁ m₂ a u₁ u₂ V₁ V₂ p₁ p₂ s₁ s₂ cur₁ cur₂ f0 rest base i q
        h₁ h₂ E A ih₁ ih₂ traceIH mode₁ mode₂ pPos pos next L₁ L₂
    cases out with
    | done C => exact ⟨_, _, _, _, _, P₁, P₂, C, O⟩
    | next N₁ N₂ p n => exact paired_prefix P₁ P₂ O (ih (by omega) p n N₁ N₂)

set_option maxHeartbeats 3000000 in
theorem container_bodies (functional : specW.Equal .x86_64 stepBound machineW)
    {m₁ : Bytes} {a : Args} (traceIH : TraceIH m₁ a) : ContainerBodiesAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ v i V₁ V₂ p₁ p₂ s₁ s₂ f rest h₁ h₂ E A w₁ w₂ posEq pos next L₁ L₂
  obtain ⟨t₁, v₁, W₁, t₂, v₂, W₂, P₁, P₂, C₁, C₂, O⟩ := fields_body_init_same h₁ h₂ E L₁ L₂
  have ih (m : Bytes) : IH stepBound m a := fun mc ac _ ec e ha => functional e mc ac ec ha
  exact paired_prefix P₁ P₂ O (field_body_loop h₁ h₂ E A (ih m₁) (ih m₂) traceIH w₁ w₂ posEq
    (f :: rest).length (by simp) pos next C₁ C₂)

theorem container_variable (functional : specW.Equal .x86_64 stepBound machineW)
    {m₁ : Bytes} {a : Args} (traceIH : TraceIH m₁ a) : ContainerVariableAt m₁ a :=
  container_of_span_validator (container_of_variable_bodies (container_bodies functional traceIH))

end Ssz.X86_64.ssz_decode_value.DecodePub
