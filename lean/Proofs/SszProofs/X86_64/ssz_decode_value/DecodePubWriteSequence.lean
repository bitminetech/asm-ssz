import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceHead

/-! Joint dispatch into the fixed and variable sequence writer bodies. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def WriteSequencePartsAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true →
    s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    (nd m₁ a).kind ≠ kindContainer → (nd m₁ a).kind ≠ kindByteList → (nd m₁ a).kind ≠ kindBitList →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    PartLabel e₁ m₁ a u₁ r b s₁ 1360 → PartLabel e₂ m₂ a u₂ r b s₂ 1360 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

def WriteVariableSequenceAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → (el m₁ a).sszSize = 0 →
    ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ →
    SequenceHead e₁ m₁ a u₁ r b s₁ 1619 → SequenceHead e₂ m₂ a u₂ r b s₂ 1619 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

def WriteFixedSequenceAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    (el m₁ a).sszSize ≠ 0 → PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ →
    SequenceHead e₁ m₁ a u₁ r b s₁ 1390 → SequenceHead e₂ m₂ a u₂ r b s₂ 1390 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem sequence_write_of_branches {m₁ : Bytes} {a : Args} (fixed : WriteFixedSequenceAt m₁ a)
    (nested : WriteVariableSequenceAt m₁ a) : WriteSequencePartsAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A w₁ w₂ pos next other byte bit at₁ at₂ L₁ L₂
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have other₂ : (nd m₂ a).kind ≠ kindContainer := by rwa [node]
  have byte₂ : (nd m₂ a).kind ≠ kindByteList := by rwa [node]
  have bit₂ : (nd m₂ a).kind ≠ kindBitList := by rwa [node]
  have walk₁ := pe_walk at₁ other byte bit
  have walk₂ := pe_walk at₂ other₂ byte₂ bit₂
  obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, O⟩ := sequence_head_same h₁ h₂ E A other byte bit at₁ L₁ L₂
  apply paired_prefix P₁ P₂ O
  by_cases zero : (el m₁ a).sszSize = 0
  · exact nested h₁ h₂ E A w₁ w₂ pos next zero (pe_seq h₁.entry at₁ other byte bit) at₁ at₂ walk₁ walk₂
      (by simpa [zero] using C₁) (by simpa [zero] using C₂)
  · exact fixed h₁ h₂ E A w₁ w₂ pos next zero at₁ at₂ walk₁ walk₂
      (by simpa [zero] using C₁) (by simpa [zero] using C₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
