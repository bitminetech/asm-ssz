import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceFixed
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsHead

/-! Reduction of the decoder trace to sequence iteration and the container passes. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (DecodeMeasureTrace)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

def VariableSequenceAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → (el m₁ a).sszSize = 0 →
    ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ →
    SequenceHead e₁ m₁ a u₁ r b s₁ 1619 → SequenceHead e₂ m₂ a u₂ r b s₂ 1619 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

def ContainerPassesAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v : Nat} {V₁ V₂ : Nat → Val} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    P41 e₁ m₁ a u₁ V₁ v s₁ 0 s₁ → P41 e₂ m₂ a u₂ V₂ v s₂ 0 s₂ →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 2500000 in
theorem measure_trace_of_sequence_and_container_passes (functional : specW.Equal .x86_64 stepBound machineW)
    (fixed : ∀ m a, TraceIH m a → FixedSequenceLoopAt m a)
    (varParts : ∀ m a, TraceIH m a → VariableSequenceAt m a)
    (fields : ∀ m a, TraceIH m a → ContainerPassesAt m a) : DecodeMeasureTrace := by
  apply measure_trace_of_sequence_fields functional
  · intro m₁ a H e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A w₁ w₂ pos next other byte bit at₁ at₂ L₁ L₂
    have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
    have other₂ : (nd m₂ a).kind ≠ kindContainer := by rwa [node]
    have byte₂ : (nd m₂ a).kind ≠ kindByteList := by rwa [node]
    have bit₂ : (nd m₂ a).kind ≠ kindBitList := by rwa [node]
    have walk₁ := pe_walk at₁ other byte bit
    have walk₂ := pe_walk at₂ other₂ byte₂ bit₂
    obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, O⟩ := sequence_head_same h₁ h₂ E A other byte bit at₁ L₁ L₂
    apply paired_prefix P₁ P₂ O
    by_cases zero : (el m₁ a).sszSize = 0
    · exact varParts m₁ a H h₁ h₂ E A w₁ w₂ pos next zero (pe_seq h₁.entry at₁ other byte bit) at₁ at₂ walk₁ walk₂
        (by simpa [zero] using C₁) (by simpa [zero] using C₂)
    · exact fixed_sequence_of_loop h₁ h₂ E A w₁ w₂ pos next zero at₁ at₂ walk₁ walk₂
        (by simpa [zero] using C₁) (by simpa [zero] using C₂) (fixed m₁ a H)
  · intro m₁ a H e₁ e₂ m₂ u₁ u₂ v s₁ s₂ h₁ h₂ E A w₁ w₂ pos next L₁ L₂
    obtain ⟨t₁, v₁, V₁, t₂, v₂, V₂, P₁, P₂, C₁, C₂, O⟩ := fields_head_same h₁ h₂ E L₁ L₂
    exact paired_prefix P₁ P₂ O (fields m₁ a H h₁ h₂ E A w₁ w₂ pos next C₁ C₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
