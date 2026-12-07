import SszProofs.X86_64.ssz_decode_value.DecodePubVariableScanLoop
import SszProofs.Reference.DecodeWalkAgree

/-! The specification accepts the same table and checked offsets in both runs. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable PartAt)

theorem InputsAgree.varTable_same {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a)
    (h : entry m₁ a) {t₁ t₂ : Nat} (equal : t₂ = t₁) (low : pos m₁ a ≤ t₁) :
    varTable m₂ (nd m₂ a) (Ssz.Contract.DecodeValue.scope m₂ a) (Ssz.Contract.DecodeValue.endAddr m₂ a) t₂ =
    varTable m₁ (nd m₁ a) (Ssz.Contract.DecodeValue.scope m₁ a) (Ssz.Contract.DecodeValue.endAddr m₁ a) t₁ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h
  rw [node, A.scope, A.endAddr, equal]
  exact Ssz.Proofs.Reference.DecodeAgree.varTable_mem A.payload _ _ _ low (fun vec =>
    (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m₁ a h []).2.2 _
      (Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m₁ a h) _
      (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m₁ a h)) vec)

theorem InputsAgree.checkOffsets_same {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a)
    {t₁ t₂ count : Nat} (equal : t₂ = t₁) (low : pos m₁ a ≤ t₁)
    (fit : t₁ + 4 * count ≤ Ssz.Contract.DecodeValue.endAddr m₁ a) :
    checkOffsets m₂ t₂ (Ssz.Contract.DecodeValue.scope m₂ a) count =
    checkOffsets m₁ t₁ (Ssz.Contract.DecodeValue.scope m₁ a) count := by
  rw [equal, A.scope]
  exact Ssz.Proofs.Reference.DecodeAgree.checkOffsets_mem A.payload _ _ _ low fit


/-- Accepted variable sequence table and both machine states at the nested-child entry. -/
def VariableChildrenCoreAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b count k : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → (el m₁ a).sszSize = 0 →
    ¬((nd m₁ a).kind ≠ kindVector ∧ scope m₁ a = 0) →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ → count < 2 ^ 62 →
    varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok count →
    varTable m₂ (nd m₂ a) (scope m₂ a) (endAddr m₂ a) s₂.pos = .ok count →
    checkOffsets m₁ s₁.pos (scope m₁ a) count = .ok () →
    checkOffsets m₂ s₂.pos (scope m₂ a) count = .ok () →
    VariableScanAt e₁ m₁ a u₁ r b s₁ count k 1842 → VariableScanAt e₂ m₂ a u₂ r b s₂ count k 1842 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

def VariableChildrenAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b count k : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → (el m₁ a).sszSize = 0 →
    ¬((nd m₁ a).kind ≠ kindVector ∧ scope m₁ a = 0) →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ → count < 2 ^ 62 →
    varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok count →
    varTable m₂ (nd m₂ a) (scope m₂ a) (endAddr m₂ a) s₂.pos = .ok count →
    checkOffsets m₁ s₁.pos (scope m₁ a) count = .ok () →
    checkOffsets m₂ s₂.pos (scope m₂ a) count = .ok () →
    VariableScanAt e₁ m₁ a u₁ r b s₁ count k 1842 → VariableScanAt e₂ m₂ a u₂ r b s₂ count k 1842 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 3000000 in
theorem variable_table_via_children_general {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {r b count : Nat}
    {s₁ s₂ : DState} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (posEq : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (walk₁ : peWalk m₁ a r b s₁) (walk₂ : peWalk m₂ a r b s₂) (size : (el m₁ a).sszSize = 0)
    (nonempty : ¬((nd m₁ a).kind ≠ kindVector ∧ scope m₁ a = 0))
    (fit : count < 2 ^ 62) (table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok count)
    (L₁ : VariableTableReady e₁ m₁ a u₁ r b s₁ count 1791) (L₂ : VariableTableReady e₂ m₂ a u₂ r b s₂ count 1791)
    (tail : VariableChildrenCoreAt m₁ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have lo : pos m₁ a ≤ s₁.pos := (pe_pos at₁).ge
  exact variable_scan_of_children_general h₁ h₂ E A posEq lo fit walk₁ size nonempty table L₁ L₂
    (fun checked F₁ F₂ => tail h₁ h₂ E A posEq next size nonempty at₁ at₂ walk₁ walk₂ fit table
      ((A.varTable_same h₁.entry posEq lo).trans table) checked
      ((A.checkOffsets_same posEq lo (ev_tab_fit table)).trans checked) F₁ F₂)

theorem variable_table_via_children {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {r b count : Nat}
    {s₁ s₂ : DState} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (w₁ : ctxWrite m₁ a.ctx = 0) (w₂ : ctxWrite m₂ a.ctx = 0)
    (posEq : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (walk₁ : peWalk m₁ a r b s₁) (walk₂ : peWalk m₂ a r b s₂) (size : (el m₁ a).sszSize = 0)
    (nonempty : ¬((nd m₁ a).kind ≠ kindVector ∧ scope m₁ a = 0))
    (fit : count < 2 ^ 62) (table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok count)
    (L₁ : VariableTableReady e₁ m₁ a u₁ r b s₁ count 1791) (L₂ : VariableTableReady e₂ m₂ a u₂ r b s₂ count 1791)
    (tail : VariableChildrenAt m₁ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  apply variable_table_via_children_general h₁ h₂ E A posEq next at₁ at₂ walk₁ walk₂ size nonempty fit table L₁ L₂
  intro x₁ x₂ m' v₁ v₂ r' b' n k q₁ q₂ H₁ H₂ E' A' p nx hs hn t₁ t₂ wk₁ wk₂ f tb₁ tb₂ chk₁ chk₂ B₁ B₂
  have W₁ : ctxWrite m₁ a.ctx = 0 := w₁
  have W₂ : ctxWrite m' a.ctx = 0 := A'.write.trans w₁
  exact tail H₁ H₂ E' A' W₁ W₂ p nx hs hn t₁ t₂ wk₁ wk₂ f tb₁ tb₂ chk₁ chk₂ B₁ B₂

end Ssz.X86_64.ssz_decode_value.DecodePub
