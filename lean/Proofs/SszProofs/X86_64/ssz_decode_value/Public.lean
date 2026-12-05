import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsWrite
import SszProofs.X86_64.ssz_decode_value.DecodePubFixedSequenceWrite
import SszProofs.X86_64.ssz_decode_value.DecodePubMeasure
import SszProofs.X86_64.ssz_decode_value.DecodePubNative
import SszProofs.X86_64.ssz_decode_value.DecodePubPartContainerWrite
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableWriter
import SszProofs.X86_64.ssz_decode_value.DecodePubVectorWrite
import SszProofs.X86_64.ssz_decode_value.DecodePubWriteComposite
import SszProofs.X86_64.ssz_decode_value.DecodePubWriteSequence

/-! Public observations of the native decoder in both entry modes. -/
namespace Ssz.X86_64.ssz_decode_value

open Ssz.Contract.DecodeValue DecodePub

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4500000 in
/-- Write-mode calls have identical public observations at their recursive stack bounds. -/
theorem write_trace : ∀ m a, WriteTraceAt m a := by
  apply write_trace_of_inductive_cases
  intro m a ih
  have functional : specW.Equal .x86_64 stepBound machineW := equalW_of_body (body_of_paths paths)
  have pair (wr : writes m a = true) : SelfCallPairAt m a := self_call_pair_write functional ih wr
  apply write_cases_of_composites
  refine {
    partContainer := ?_
    sequence := sequence_write_of_branches ?_ ?_
    fields := ?_
    vector := ?_
  }
  · intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A wr₁ wr₂ _ _ L₁ L₂ kind
    exact part_container_write_same h₁ h₂ E A functional (pair wr₁) wr₁ wr₂ L₁ L₂ kind
  · intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A wr₁ wr₂ pos next size at₁ at₂ walk₁ walk₂ L₁ L₂
    exact fixed_sequence_of_write_loop h₁ h₂ E A wr₁ wr₂ pos next size at₁ at₂ walk₁ walk₂ L₁ L₂
      (fixedSequenceWriteLoop functional m a (pair wr₁))
  · intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A wr₁ _ pos next size kind at₁ at₂ walk₁ walk₂ L₁ L₂
    exact variable_sequence_write functional ih h₁ h₂ E A wr₁ pos next size kind at₁ at₂ walk₁ walk₂ L₁ L₂
  · intro e₁ e₂ m₂ u₁ u₂ dest s₁ s₂ h₁ h₂ E A wr₁ wr₂ pos next L₁ L₂
    exact fields_write_same functional (pair wr₁) h₁ h₂ E A wr₁ wr₂ pos next L₁ L₂
  · intro e₁ e₂ m₂ u₁ u₂ h₁ h₂ E A wr₁ wr₂ L₁ L₂ place size kind
    have run (input : Ssz.X86_64.Machine.Bytes) : IH stepBound input a :=
      fun mc ca _ entry e adm => functional e mc ca entry adm
    exact fixedVectorWriteCase h₁ h₂ E A (run m) (run m₂) (pair wr₁) L₁ L₂ place size kind wr₁ wr₂

theorem publicTrace : spec.PublicTrace machine :=
  public_trace_of_modes measure_trace write_trace

end Ssz.X86_64.ssz_decode_value
