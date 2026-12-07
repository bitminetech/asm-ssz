import SszProofs.X86_64.ssz_decode_value.DecodePubVariableList
import SszProofs.X86_64.ssz_decode_value.DecodePubCompositeTail
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsDecision

/-! The remaining measured branches are the two accepted composite child phases. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (DecodeMeasureTrace)

set_option maxHeartbeats 3000000 in
theorem variable_vector_table (m₁ : Bytes) (a : Args) (tail : ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) → VariableChildrenAt m₁ a) : VariableVectorAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A w₁ w₂ posEq next size vec at₁ at₂ walk₁ walk₂ L₁ L₂
  apply variable_vector_of_bounded_table h₁ h₂ E A w₁ w₂ vec size walk₁ L₁ L₂
  intro v₁ v₂ bound C₁ C₂
  have valid : s₁.pos ≤ endAddr m₁ a := by rw [pe_pos at₁]; exact (enc_fit h₁.entry).1
  apply variable_vector_of_first_offset h₁ h₂ E A w₁ w₂ vec size bound posEq valid walk₁ C₁ C₂
  intro y₁ y₂ bytes D₁ D₂
  apply variable_vector_of_offsets h₁ h₂ E A w₁ w₂ vec size bound bytes (pe_pos at₁) posEq walk₁ D₁ D₂
  intro z₁ z₂ table W₁ W₂
  have fit : (nd m₁ a).length < 2 ^ 62 := by have := sc_lt m₁ a; omega
  exact variable_table_via_children h₁ h₂ E A w₁ w₂ posEq next at₁ at₂ walk₁ walk₂ size
    (fun x => x.1 vec) fit table W₁ W₂ (tail (Or.inl vec))

theorem measure_trace_of_variable_children_and_container (functional : specW.Equal .x86_64 stepBound machineW)
    (seq : ∀ m a, TraceIH m a → ((nd m a).kind = kindVector ∨ (nd m a).kind = kindList) → VariableChildrenAt m a)
    (fields : ∀ m a, TraceIH m a → ContainerVariableAt m a) : DecodeMeasureTrace :=
  measure_trace_of_variable_tables_and_container functional
    (fun m a ih => variable_vector_table m a (seq m a ih))
    (fun m a ih => variable_list_table m a (seq m a ih))
    (fun m a ih => container_of_rest_after_first functional ih (container_of_variable_fields (fields m a ih)))

end Ssz.X86_64.ssz_decode_value.DecodePub
