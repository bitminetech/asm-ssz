import SszProofs.X86_64.ssz_decode_value.DecodePubComposite
import SszProofs.X86_64.ssz_decode_value.DecodePubPart
import SszProofs.X86_64.ssz_decode_value.DecodePubByteList
import SszProofs.X86_64.ssz_decode_value.DecodePubBitList

/-! The four composite measurement bodies that follow the checked decoder dispatch. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (DecodeMeasureTrace)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

def FieldsTraceAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → FieldsState e₁ m₁ a u₁ v s₁ → FieldsState e₂ m₂ a u₂ v s₂ →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem measure_trace_of_other_parts_and_fields (functional : specW.Equal .x86_64 stepBound machineW)
    (parts : ∀ m a, TraceIH m a → OtherPartsAt m a)
    (fields : ∀ m a, TraceIH m a → FieldsTraceAt m a) : DecodeMeasureTrace := by
  have runs (m : Bytes) (a : Args) : IH stepBound m a := by
    intro mc ca less entry e adm
    exact functional e mc ca entry adm
  apply measure_trace_of_composites functional
  intro m₁ a H
  constructor
  · intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A w₁ w₂ p n L₁ L₂
    exact part_same_of_other h₁ h₂ E A (runs m₁ a) (runs m₂ a) H (parts m₁ a H) w₁ w₂ p n L₁ L₂
  · exact fields m₁ a H

/-- The bit-list and sequence-part bodies that follow the two public kind checks. -/
def BitListAndSeqAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 →
    s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    (nd m₁ a).kind ≠ kindContainer → (nd m₁ a).kind ≠ kindByteList →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    PartLabel e₁ m₁ a u₁ r b s₁ (otherPartTarget m₁ a) →
    PartLabel e₂ m₂ a u₂ r b s₂ (otherPartTarget m₁ a) →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem measure_trace_of_bitlist_sequence_fields (functional : specW.Equal .x86_64 stepBound machineW)
    (parts : ∀ m a, TraceIH m a → BitListAndSeqAt m a)
    (fields : ∀ m a, TraceIH m a → FieldsTraceAt m a) : DecodeMeasureTrace := by
  apply measure_trace_of_other_parts_and_fields functional _ fields
  intro m₁ a H e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A w₁ w₂ pos next other at₁ at₂ L₁ L₂
  by_cases byte : (nd m₁ a).kind = kindByteList
  · have B₁ : PartLabel e₁ m₁ a u₁ r b s₁ 498 := by simpa [otherPartTarget, byte] using L₁
    have B₂ : PartLabel e₂ m₂ a u₂ r b s₂ 498 := by simpa [otherPartTarget, byte] using L₂
    exact byte_list_same h₁ h₂ E A w₁ w₂ pos next byte at₁ at₂ B₁ B₂
  · exact parts m₁ a H h₁ h₂ E A w₁ w₂ pos next other byte at₁ at₂ L₁ L₂

/-- A vector or list part after the checks for byte-list and bit-list kinds. -/
def SequencePartsAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 →
    s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    (nd m₁ a).kind ≠ kindContainer → (nd m₁ a).kind ≠ kindByteList → (nd m₁ a).kind ≠ kindBitList →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    PartLabel e₁ m₁ a u₁ r b s₁ 1360 → PartLabel e₂ m₂ a u₂ r b s₂ 1360 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem measure_trace_of_sequence_fields (functional : specW.Equal .x86_64 stepBound machineW)
    (parts : ∀ m a, TraceIH m a → SequencePartsAt m a)
    (fields : ∀ m a, TraceIH m a → FieldsTraceAt m a) : DecodeMeasureTrace := by
  apply measure_trace_of_bitlist_sequence_fields functional _ fields
  intro m₁ a H e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A w₁ w₂ pos next other byte at₁ at₂ L₁ L₂
  by_cases bit : (nd m₁ a).kind = kindBitList
  · have B₁ : PartLabel e₁ m₁ a u₁ r b s₁ 609 := by simpa only [otherPartTarget, if_neg byte, if_pos bit] using L₁
    have B₂ : PartLabel e₂ m₂ a u₂ r b s₂ 609 := by simpa only [otherPartTarget, if_neg byte, if_pos bit] using L₂
    exact bit_list_same h₁ h₂ E A w₁ w₂ pos bit at₁ at₂ B₁ B₂
  · have B₁ : PartLabel e₁ m₁ a u₁ r b s₁ 1360 := by simpa only [otherPartTarget, if_neg byte, if_neg bit] using L₁
    have B₂ : PartLabel e₂ m₂ a u₂ r b s₂ 1360 := by simpa only [otherPartTarget, if_neg byte, if_neg bit] using L₂
    exact parts m₁ a H h₁ h₂ E A w₁ w₂ pos next other byte bit at₁ at₂ B₁ B₂

end Ssz.X86_64.ssz_decode_value.DecodePub
