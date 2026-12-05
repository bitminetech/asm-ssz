import SszProofs.X86_64.ssz_decode_value.DecodePubVariableList
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableChildWriter
import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceEmptyWrite

/-! Variable vector and list validation before the writer's child loop. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4500000

def VariableVectorCoreAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → (el m₁ a).sszSize = 0 → (nd m₁ a).kind = kindVector →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ →
    VariableSeqState e₁ m₁ a u₁ r b s₁ 1630 → VariableSeqState e₂ m₂ a u₂ r b s₂ 1630 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem variable_vector_table_general (m₁ : Bytes) (a : Args) (tail : ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) → VariableChildrenCoreAt m₁ a) : VariableVectorCoreAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A posEq next size vec at₁ at₂ walk₁ walk₂ L₁ L₂
  apply variable_vector_of_bounded_table_general h₁ h₂ E A vec size walk₁ L₁ L₂
  intro v₁ v₂ bound C₁ C₂
  have valid : s₁.pos ≤ endAddr m₁ a := by rw [pe_pos at₁]; exact (enc_fit h₁.entry).1
  apply variable_vector_of_first_offset_general h₁ h₂ E A vec size bound posEq valid walk₁ C₁ C₂
  intro y₁ y₂ bytes D₁ D₂
  apply variable_vector_of_offsets_general h₁ h₂ E A vec size bound bytes (pe_pos at₁) posEq walk₁ D₁ D₂
  intro z₁ z₂ table W₁ W₂
  have fit : (nd m₁ a).length < 2 ^ 62 := by have := sc_lt m₁ a; omega
  exact variable_table_via_children_general h₁ h₂ E A posEq next at₁ at₂ walk₁ walk₂ size
    (fun x => x.1 vec) fit table W₁ W₂ (tail (Or.inl vec))

private theorem empty_list_elems {m : Bytes} {a : Args} {r b : Nat} {s : DState}
    (vec : (nd m a).kind ≠ kindVector) (zero : scope m a = 0) :
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) s =
      .ok (s.store (partRefWrite r s.next b 0)) := by
  unfold decElems
  dsimp only
  split
  · rfl
  · rw [if_pos (show (nd m a).kind ≠ kindVector ∧ scope m a = 0 from ⟨vec, zero⟩)]

private theorem variable_empty_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    {v₁ v₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (wr : writes m₁ a = true) (vec : (nd m₁ a).kind ≠ kindVector) (zero : scope m₁ a = 0)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (walk₁ : peWalk m₁ a r b s₁) (walk₂ : peWalk m₂ a r b s₂)
    (D₁ : VariableSeqState e₁ m₁ a v₁ r b s₁ 1587) (D₂ : VariableSeqState e₂ m₂ a v₂ r b s₂ 1587) :
    PairedRest e₁ e₂ m₁ m₂ a v₁ v₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have wr₂ : writes m₂ a = true := (writes_iff _ _).mpr (A.write.trans ((writes_iff _ _).mp wr))
  have vec₂ : (nd m₂ a).kind ≠ kindVector := fun equal => vec ((congrArg TypeNode.kind node).symm.trans equal)
  exact sequenceEmptyWriteSame h₁ h₂ E D₁.core D₂.core D₁.cursor D₂.cursor D₁.pc D₂.pc wr wr₂
    D₁.dest D₂.dest D₁.base D₂.base at₁ at₂ walk₁ walk₂
    (empty_list_elems vec zero) (empty_list_elems vec₂ (A.scope.trans zero))

/-- Variable sequence observations including the actual empty-list writer. -/
theorem variable_sequence_write {m₁ : Bytes} {a : Args} (functional : specW.Equal .x86_64 stepBound machineW)
    (traceIH : WriteTraceIH m₁ a) {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (wr : writes m₁ a = true) (pos : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (size : (el m₁ a).sszSize = 0) (K : (nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (walk₁ : peWalk m₁ a r b s₁) (walk₂ : peWalk m₂ a r b s₂)
    (L₁ : SequenceHead e₁ m₁ a u₁ r b s₁ 1619) (L₂ : SequenceHead e₂ m₂ a u₂ r b s₂ 1619) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, O⟩ := variable_kind_same h₁ h₂ E A L₁ L₂
  apply paired_prefix P₁ P₂ O
  have children := variable_children_write functional m₁ a traceIH wr
  by_cases vec : (nd m₁ a).kind = kindVector
  · exact variable_vector_table_general m₁ a children h₁ h₂ E A pos next size vec at₁ at₂ walk₁ walk₂
      (by simpa only [if_pos vec] using C₁) (by simpa only [if_pos vec] using C₂)
  · exact variable_list_of_table_general h₁ h₂ E A pos next size (K.resolve_left vec) at₁ at₂ walk₁ walk₂
      (by simpa only [if_neg vec] using C₁) (by simpa only [if_neg vec] using C₂)
      (fun zero D₁ D₂ => variable_empty_write_same h₁ h₂ E A wr vec zero at₁ at₂ walk₁ walk₂ D₁ D₂)
      (variable_list_table_general m₁ a children)

end Ssz.X86_64.ssz_decode_value.DecodePub
