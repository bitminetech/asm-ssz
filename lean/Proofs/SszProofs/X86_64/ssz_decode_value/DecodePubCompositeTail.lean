import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceLoop
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableHead

/-! Reduction to the two variable table paths and the container passes. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (DecodeMeasureTrace)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

def VariableVectorAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → (el m₁ a).sszSize = 0 → (nd m₁ a).kind = kindVector →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ →
    VariableSeqState e₁ m₁ a u₁ r b s₁ 1630 → VariableSeqState e₂ m₂ a u₂ r b s₂ 1630 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 2500000 in
theorem measure_trace_of_variable_tables_and_container (functional : specW.Equal .x86_64 stepBound machineW)
    (vectors : ∀ m a, TraceIH m a → VariableVectorAt m a)
    (lists : ∀ m a, TraceIH m a → VariableListTableAt m a)
    (fields : ∀ m a, TraceIH m a → ContainerPassesAt m a) : DecodeMeasureTrace := by
  apply measure_trace_of_sequence_and_container_passes functional (fixed_sequence_loop functional) _ fields
  intro m₁ a IH e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A w₁ w₂ pos next size K at₁ at₂ walk₁ walk₂ L₁ L₂
  obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, O⟩ := variable_kind_same h₁ h₂ E A L₁ L₂
  apply paired_prefix P₁ P₂ O
  by_cases vec : (nd m₁ a).kind = kindVector
  · exact vectors m₁ a IH h₁ h₂ E A w₁ w₂ pos next size vec at₁ at₂ walk₁ walk₂
      (by simpa [vec] using C₁) (by simpa [vec] using C₂)
  · exact variable_list_of_table h₁ h₂ E A w₁ w₂ pos next size (K.resolve_left vec) at₁ at₂ walk₁ walk₂
      (by simpa [vec] using C₁) (by simpa [vec] using C₂) (lists m₁ a IH)

end Ssz.X86_64.ssz_decode_value.DecodePub
