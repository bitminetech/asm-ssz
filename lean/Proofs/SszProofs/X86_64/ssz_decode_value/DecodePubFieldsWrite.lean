import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsWriteFirst
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsWriteChecks
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsWriteBody

/-! Both container passes and all recursive writer calls produce the same public observations. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_decode_value.PF (fsl posF_lt)

set_option maxHeartbeats 3500000 in
private theorem fields_write_first_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    {base : Nat} {p₁ p₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (pair : SelfCallPairAt m₁ a)
    (w₁ : writes m₁ a = true) (w₂ : writes m₂ a = true)
    (length : (nd m₂ a).length = (nd m₁ a).length) (d : Nat)
    (done : ∀ {u₁ u₂ V₁ V₂ s₁ s₂}, s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
      P41 e₁ m₁ a u₁ V₁ base p₁ (nd m₁ a).length s₁ → P41 e₂ m₂ a u₂ V₂ base p₂ (nd m₂ a).length s₂ →
      PairedRest e₁ e₂ m₁ m₂ a u₁ u₂) :
    ∀ {u₁ u₂ V₁ V₂ k s₁ s₂}, k + d = (nd m₁ a).length →
    P41 e₁ m₁ a u₁ V₁ base p₁ k s₁ → P41 e₂ m₂ a u₂ V₂ base p₂ k s₂ →
    s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  induction d with
  | zero =>
    intro u₁ u₂ V₁ V₂ k s₁ s₂ eq L₁ L₂ pos next
    have e₁ : k = (nd m₁ a).length := by omega
    have e₂ : k = (nd m₂ a).length := e₁.trans length.symm
    exact done pos next (e₁ ▸ L₁) (e₂ ▸ L₂)
  | succ d ih =>
    intro u₁ u₂ V₁ V₂ k s₁ s₂ eq L₁ L₂ pos next
    have lt : k < (fsl m₁ a).length := by rw [PF.fsl_len]; omega
    have step : ∃ t₁ v₁ t₂ v₂ n, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
        FirstPassEnd e₁ e₂ m₁ m₂ a v₁ v₂ base k p₁ p₂ ∧
        SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
      by_cases variableField : fieldVariable (fsl m₁ a)[k] = true
      · exact variable_field_write_same h₁ h₂ E A w₁ w₂ L₁ L₂ lt variableField pos next
      · exact fixed_field_write_same h₁ h₂ E A ih₁ ih₂ pair w₁ w₂ L₁ L₂ lt
          (Bool.eq_false_iff.mpr variableField) pos next
    obtain ⟨t₁, v₁, t₂, v₂, n, P₁, P₂, C, O⟩ := step
    cases C with
    | refusal H => exact ⟨_, _, _, _, _, P₁, P₂, H, O⟩
    | next N₁ N₂ eqPos eqNext => exact paired_prefix P₁ P₂ O (ih (by omega) N₁ N₂ eqPos eqNext)

def ContainerBodiesWriteAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v i : Nat} {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ : DState}
    {f : TypeField} {rest : List TypeField},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → p₂.pos = p₁.pos → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    P49 e₁ m₁ a u₁ V₁ v p₁ s₁ f rest i → P49 e₂ m₂ a u₂ V₂ v p₂ s₂ f rest i →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 4000000 in
private theorem field_write_spans_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {base i0 : Nat}
    {p₁ p₂ s₁ s₂ : DState} {f0 : TypeField} {rest : List TypeField}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (w₁ : writes m₁ a = true) (w₂ : writes m₂ a = true) (posEq : p₂.pos = p₁.pos)
    (posDone : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64) (tail : ContainerBodiesWriteAt m₁ a) (d : Nat) :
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
      @field_span_write_same e₁ e₂ m₁ m₂ a u₁ u₂ V₁ V₂ p₁ p₂ s₁ s₂ f0 rest base i0 i q h₁ h₂ E A w₁ w₂ posEq L₁ L₂
    cases END with
    | refusal H => exact ⟨_, _, _, _, _, P₁, P₂, H, O⟩
    | done F₁ F₂ => exact paired_prefix P₁ P₂ O (tail h₁ h₂ E A w₁ w₂ posEq posDone next F₁ F₂)
    | next N₁ N₂ => exact paired_prefix P₁ P₂ O (ih (by omega) N₁ N₂)

set_option maxHeartbeats 4000000 in
theorem container_write_of_variable_bodies {m₁ : Bytes} {a : Args}
    (tail : ContainerBodiesWriteAt m₁ a) : ContainerSpansWriteAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ v i V₁ V₂ p₁ p₂ s₁ s₂ f rest₁ rest₂ h₁ h₂ E A w₁ w₂ posEq pos next L₁ L₂
  have fields := A.fieldList h₁.entry L₁.hF.1
  have restEq : rest₂ = rest₁ := by
    have all := L₂.hfl.symm.trans ((congrArg (List.filter fieldVariable) fields).trans L₁.hfl)
    exact List.cons.inj all |>.2
  subst rest₂
  exact field_write_spans_loop h₁ h₂ E A w₁ w₂ posEq pos next tail (f :: rest₁).length (by simp) L₁ L₂

set_option maxHeartbeats 4500000 in
private theorem field_write_body_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {base : Nat}
    {p₁ p₂ s₁ s₂ : DState} {f0 : TypeField} {rest : List TypeField}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (pair : SelfCallPairAt m₁ a)
    (mode₁ : writes m₁ a = true) (mode₂ : writes m₂ a = true)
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
      @field_body_iter_write_same e₁ e₂ m₁ m₂ a u₁ u₂ V₁ V₂ p₁ p₂ s₁ s₂ cur₁ cur₂ f0 rest base i q
        h₁ h₂ E A ih₁ ih₂ pair mode₁ mode₂ pPos pos next L₁ L₂
    cases out with
    | done C => exact ⟨_, _, _, _, _, P₁, P₂, C, O⟩
    | next N₁ N₂ p n => exact paired_prefix P₁ P₂ O (ih (by omega) p n N₁ N₂)

set_option maxHeartbeats 3000000 in
theorem container_write_bodies (functional : specW.Equal .x86_64 stepBound machineW)
    {m₁ : Bytes} {a : Args} (pair : SelfCallPairAt m₁ a) : ContainerBodiesWriteAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ v i V₁ V₂ p₁ p₂ s₁ s₂ f rest h₁ h₂ E A w₁ w₂ posEq pos next L₁ L₂
  obtain ⟨t₁, v₁, W₁, t₂, v₂, W₂, P₁, P₂, C₁, C₂, O⟩ := fields_body_init_same h₁ h₂ E L₁ L₂
  have ih (m : Bytes) : IH stepBound m a := fun mc ac _ ec e ha => functional e mc ac ec ha
  exact paired_prefix P₁ P₂ O (field_write_body_loop h₁ h₂ E A (ih m₁) (ih m₂) pair w₁ w₂ posEq
    (f :: rest).length (by simp) pos next C₁ C₂)

set_option maxHeartbeats 4000000 in
theorem fields_write_same {m₁ : Bytes} {a : Args} (functional : specW.Equal .x86_64 stepBound machineW)
    (pair : SelfCallPairAt m₁ a) {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true)
    (pos : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (L₁ : FieldsState e₁ m₁ a u₁ v s₁) (L₂ : FieldsState e₂ m₂ a u₂ v s₂) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, V₁, t₂, v₂, V₂, P₁, P₂, C₁, C₂, O⟩ := fields_head_same h₁ h₂ E L₁ L₂
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have lengths := congrArg TypeNode.length node
  have ih (m : Bytes) : IH stepBound m a := fun mc ac _ ec e ha => functional e mc ac ec ha
  have tail : ContainerAfterFirstWriteAt m₁ a := container_write_of_variable_fields
    (container_write_of_span_validator (container_write_of_variable_bodies (container_write_bodies functional pair)))
  exact paired_prefix P₁ P₂ O (fields_write_first_loop h₁ h₂ E A (ih m₁) (ih m₂) pair wr₁ wr₂ lengths
    (nd m₁ a).length (fun pos' next' F₁ F₂ => tail h₁ h₂ E A wr₁ wr₂ pos pos' next' F₁ F₂) (by simp) C₁ C₂ pos next)

end Ssz.X86_64.ssz_decode_value.DecodePub
