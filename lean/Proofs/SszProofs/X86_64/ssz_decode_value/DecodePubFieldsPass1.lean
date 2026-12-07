import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsChild
import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceBodies


/-! Both runs iterate the same field records during the first container pass. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_decode_value.PF (fsl)

set_option maxHeartbeats 3500000 in
private theorem fields_first_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    {base : Nat} {p₁ p₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (w₁ : ctxWrite m₁ a.ctx = 0) (w₂ : ctxWrite m₂ a.ctx = 0)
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
      · exact variable_field_same h₁ h₂ E A w₁ w₂ L₁ L₂ lt variableField pos next
      · exact fixed_field_same h₁ h₂ E A ih₁ ih₂ traceIH w₁ w₂ L₁ L₂ lt
          (Bool.eq_false_iff.mpr variableField) pos next
    obtain ⟨t₁, v₁, t₂, v₂, n, P₁, P₂, C, O⟩ := step
    cases C with
    | refusal H => exact ⟨_, _, _, _, _, P₁, P₂, H, O⟩
    | next N₁ N₂ eqPos eqNext => exact paired_prefix P₁ P₂ O (ih (by omega) N₁ N₂ eqPos eqNext)

def ContainerAfterFirstPassAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v : Nat} {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → p₂.pos = p₁.pos → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    P41 e₁ m₁ a u₁ V₁ v p₁ (nd m₁ a).length s₁ → P41 e₂ m₂ a u₂ V₂ v p₂ (nd m₂ a).length s₂ →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 3000000 in
theorem container_of_rest_after_first (functional : specW.Equal .x86_64 stepBound machineW)
    {m₁ : Bytes} {a : Args} (traceIH : TraceIH m₁ a)
    (tail : ContainerAfterFirstPassAt m₁ a) : ContainerPassesAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ v V₁ V₂ s₁ s₂ h₁ h₂ E A w₁ w₂ pos next L₁ L₂
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have lengths := congrArg TypeNode.length node
  have ih (m : Bytes) : IH stepBound m a := fun mc ac _ ec e ha => functional e mc ac ec ha
  exact fields_first_loop h₁ h₂ E A (ih m₁) (ih m₂) traceIH w₁ w₂ lengths (nd m₁ a).length
    (fun eqPos eqNext F₁ F₂ => tail h₁ h₂ E A w₁ w₂ pos eqPos eqNext F₁ F₂) (by simp) L₁ L₂ pos next

end Ssz.X86_64.ssz_decode_value.DecodePub
