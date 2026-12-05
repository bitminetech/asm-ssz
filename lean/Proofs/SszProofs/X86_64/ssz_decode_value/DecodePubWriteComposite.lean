import SszProofs.X86_64.ssz_decode_value.DecodePubWriteClose
import SszProofs.X86_64.ssz_decode_value.DecodePubComposite
import SszProofs.X86_64.ssz_decode_value.DecodePubRemaining
import SszProofs.X86_64.ssz_decode_value.DecodePubLeafWrite
import SszProofs.X86_64.ssz_decode_value.DecodePubByteListWrite
import SszProofs.X86_64.ssz_decode_value.DecodePubBitListWrite

/-! The writer dispatch shares the measured front end and uses its actual write continuations. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt FieldsAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4500000

structure WriteCompositesAt (m₁ : Bytes) (a : Args) : Prop where
  partContainer : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    PartHead e₁ m₁ a u₁ r b s₁ → PartHead e₂ m₂ a u₂ r b s₂ →
    (nd m₁ a).kind = kindContainer → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂
  sequence : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    (nd m₁ a).kind ≠ kindContainer → (nd m₁ a).kind ≠ kindByteList → (nd m₁ a).kind ≠ kindBitList →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    PartLabel e₁ m₁ a u₁ r b s₁ 1360 → PartLabel e₂ m₂ a u₂ r b s₂ 1360 → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂
  fields : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    FieldsState e₁ m₁ a u₁ v s₁ → FieldsState e₂ m₂ a u₂ v s₂ → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂
  vector : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → PlacedState e₁ m₁ a u₁ → PlacedState e₂ m₂ a u₂ →
    (slotRef m₁ a).form = formPlace → (nd m₁ a).sszSize ≠ 0 → (nd m₁ a).kind = kindVector →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

private theorem writer_part {m₁ : Bytes} {a : Args} (W : WriteCompositesAt m₁ a)
    {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (w₁ : writes m₁ a = true) (w₂ : writes m₂ a = true) (pos : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (L₁ : PartState e₁ m₁ a u₁ r b s₁) (L₂ : PartState e₂ m₂ a u₂ r b s₂) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, S⟩ := part_head_same h₁ h₂ E L₁ L₂
  apply paired_prefix P₁ P₂ S
  by_cases cont : (nd m₁ a).kind = kindContainer
  · exact W.partContainer h₁ h₂ E A w₁ w₂ pos next C₁ C₂ cont
  · obtain ⟨n, x₁, w₁', x₂, w₂', Q₁, Q₂, D₁, D₂, T⟩ := other_part_head_same h₁ h₂ E A C₁ C₂ cont
    apply paired_prefix Q₁ Q₂ T
    by_cases byte : (nd m₁ a).kind = kindByteList
    · exact byte_list_write_same h₁ h₂ E A w₁ pos next byte L₁.atPart L₂.atPart
        (by simpa only [otherPartTarget, if_pos byte] using D₁) (by simpa only [otherPartTarget, if_pos byte] using D₂)
    · by_cases bit : (nd m₁ a).kind = kindBitList
      · exact bit_list_write_same h₁ h₂ E A w₁ pos next bit L₁.atPart L₂.atPart
          (by simpa only [otherPartTarget, if_neg byte, if_pos bit] using D₁)
          (by simpa only [otherPartTarget, if_neg byte, if_pos bit] using D₂)
      · exact W.sequence h₁ h₂ E A w₁ w₂ pos next cont byte bit L₁.atPart L₂.atPart
          (by simpa only [otherPartTarget, if_neg byte, if_neg bit] using D₁)
          (by simpa only [otherPartTarget, if_neg byte, if_neg bit] using D₂)

theorem write_cases_of_composites {m₁ : Bytes} {a : Args} (W : WriteCompositesAt m₁ a) : WriteCasesAt m₁ a := by
  constructor
  · intro e₁ e₂ m₂ u₁ u₂ h₁ h₂ E A w₁ w₂ place B₁ B₂
    have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
    have place₂ : (slotRef m₂ a).form = formPlace := by rwa [A.slot]
    have posEq : (st0 m₂ a).pos = (st0 m₁ a).pos := A.cursorPos
    have nextEq : (st0 m₂ a).next % 2 ^ 64 = (st0 m₁ a).next % 2 ^ 64 := by
      change next m₂ a % 2 ^ 64 = next m₁ a % 2 ^ 64
      rw [A.cursorNext place]
    by_cases z : (nd m₁ a).sszSize = 0
    · have z₂ : (nd m₂ a).sszSize = 0 := by rwa [node]
      exact writer_part W h₁ h₂ E A w₁ w₂ posEq nextEq
        ⟨B₁.core, by simpa [placedTarget, z] using B₁.pc, Or.inr ⟨place, z, rfl, rfl, rfl⟩,
          B₁.dst, B₁.base, B₁.scope, B₁.cursor⟩
        ⟨B₂.core, by simpa [placedTarget, z₂] using B₂.pc,
          Or.inr ⟨place₂, z₂, by rw [A.slot], by rw [A.slot], rfl⟩,
          by rw [B₂.dst, A.slot], by rw [B₂.base, A.slot], B₂.scope, B₂.cursor⟩
    · by_cases c : (nd m₁ a).kind = kindContainer
      · have z₂ : (nd m₂ a).sszSize ≠ 0 := by rwa [node]
        have c₂ : (nd m₂ a).kind = kindContainer := by rwa [node]
        exact W.fields h₁ h₂ E A w₁ w₂ posEq nextEq
          ⟨B₁.core, by simpa [placedTarget, z, c] using B₁.pc, ⟨c, rfl, Or.inr ⟨place, z, rfl⟩⟩,
            B₁.dst, B₁.scope, B₁.cursor⟩
          ⟨B₂.core, by simpa [placedTarget, z₂, c₂] using B₂.pc, ⟨c₂, by rw [A.slot], Or.inr ⟨place₂, z₂, rfl⟩⟩,
            by rw [B₂.dst, A.slot], B₂.scope, B₂.cursor⟩
      · by_cases vec : (nd m₁ a).kind = kindVector
        · exact W.vector h₁ h₂ E A w₁ w₂ B₁ B₂ place z vec
        · exact fixed_leaf_write_same h₁ h₂ E A B₁ B₂ place z c vec w₁
  · intro e₁ e₂ m₂ b₁ b₂ u₁ u₂ h₁ h₂ E A w₁ w₂ np B₁ B₂
    have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
    have np₂ : (slotRef m₂ a).form ≠ formPlace := by rwa [A.slot]
    let s₁ := { st0 m₁ a with next := (slotRef m₁ a).p + (nd m₁ a).valueFixed }
    let s₂ := { st0 m₂ a with next := (slotRef m₂ a).p + (nd m₂ a).valueFixed }
    have c₁ : CurAt e₁ m₁ a u₁ s₁ := h₁.pa_cur_next B₁.before.cursor B₁.cursorWrite
    have c₂ : CurAt e₂ m₂ a u₂ s₂ := h₂.pa_cur_next B₂.before.cursor B₂.cursorWrite
    have posEq : s₂.pos = s₁.pos := A.cursorPos
    have nextEq : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 := by
      change ((slotRef m₂ a).p + (nd m₂ a).valueFixed) % 2 ^ 64 = _
      rw [A.slot, node]
    by_cases container : (nd m₁ a).kind = kindContainer
    · have container₂ : (nd m₂ a).kind = kindContainer := by rwa [node]
      exact W.fields h₁ h₂ E A w₁ w₂ posEq nextEq
        ⟨B₁.core, by simpa [nonplaceTarget, container] using B₁.pc, ⟨container, rfl, Or.inl ⟨np, rfl⟩⟩,
          by simpa [nonplaceDst, container] using B₁.dst, B₁.scope, c₁⟩
        ⟨B₂.core, by simpa [nonplaceTarget, container₂] using B₂.pc,
          ⟨container₂, by rw [A.slot], Or.inl ⟨np₂, rfl⟩⟩,
          by simpa [nonplaceDst, container₂, A.slot] using B₂.dst, B₂.scope, c₂⟩
    · have container₂ : (nd m₂ a).kind ≠ kindContainer := by rwa [node]
      exact writer_part W h₁ h₂ E A w₁ w₂ posEq nextEq
        ⟨B₁.core, by simpa [nonplaceTarget, container] using B₁.pc, Or.inl ⟨np, container, rfl, rfl, rfl⟩,
          by simpa [nonplaceDst, container] using B₁.dst, by simpa [nonplaceBase, container] using B₁.base, B₁.scope, c₁⟩
        ⟨B₂.core, by simpa [nonplaceTarget, container₂] using B₂.pc,
          Or.inl ⟨np₂, container₂, by rw [A.slot], by rw [A.slot], rfl⟩,
          by simpa [nonplaceDst, container₂, A.slot] using B₂.dst, by simpa [nonplaceBase, container₂, A.slot] using B₂.base,
          B₂.scope, c₂⟩


end Ssz.X86_64.ssz_decode_value.DecodePub
