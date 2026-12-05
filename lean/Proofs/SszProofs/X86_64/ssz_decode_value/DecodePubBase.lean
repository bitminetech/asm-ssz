import SszProofs.X86_64.ssz_deserialize_size.PubCall
import SszProofs.X86_64.ssz_decode_value.Entry

/-! Public input agreement for the bounded measurement run of the x86-64 decoder. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue MerkleRec
open Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.DecodeEntry (wentry_of_entry)
open Ssz.Proofs.Reference.CallSite.DecodeBounds (decRank)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.X86_64.DeSer (decodePublicBytes)

structure InputsAgree (m₁ m₂ : Bytes) (a : Args) : Prop where
  descriptor : AgreeOn (descriptorBytes m₁ a.desc) m₁ m₂
  context : SameBytes m₁ m₂ a.ctx 32
  slotBytes : SameBytes m₁ m₂ a.slot 32
  cursorPos : pos m₂ a = pos m₁ a
  cursorNext : (slotRef m₁ a).form = formPlace → next m₂ a = next m₁ a
  payload : SameBytes m₁ m₂ (pos m₁ a) (endAddr m₁ a - pos m₁ a)

theorem inputs_agree {m₁ m₂ : Bytes} {a : Args}
    (h : entry m₁ a) (ag : ∀ p, decodePublicBytes m₁ a p → m₁ p = m₂ p) :
    InputsAgree m₁ m₂ a := by
  have cf : a.ctx + 64 ≤ 2 ^ 64 := h.1.2.2.1
  have sf : a.slot + 32 ≤ 2 ^ 64 := h.2.2.2.1
  have pf : a.cursor + 16 ≤ 2 ^ 64 := h.2.2.2.2.2.1
  have bytes : pos m₁ a + (endAddr m₁ a - pos m₁ a) ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.1
  refine ⟨fun p hp => (ag p (Or.inl hp)).symm, ?_, ?_, ?_, ?_, ?_⟩
  · exact sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega)
  · exact sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inl hp)))).symm) sf
  · exact u64At_same (sameBytes_of_agree
      (fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inl hp))))).symm) (by omega))
  · intro form
    exact u64At_same (sameBytes_of_agree
      (fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨form, hp⟩)))))).symm) (by omega))
  · exact sameBytes_of_agree
      (fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))).symm) bytes

variable {m₁ m₂ : Bytes} {a : Args}

theorem InputsAgree.endAddr (A : InputsAgree m₁ m₂ a) : endAddr m₂ a = endAddr m₁ a :=
  u64_in A.context 24 (by decide)

theorem InputsAgree.write (A : InputsAgree m₁ m₂ a) : ctxWrite m₂ a.ctx = ctxWrite m₁ a.ctx :=
  u64_in A.context 16 (by decide)

theorem InputsAgree.scope (A : InputsAgree m₁ m₂ a) : scope m₂ a = scope m₁ a :=
  u64_in A.slotBytes 24 (by decide)

theorem InputsAgree.slot (A : InputsAgree m₁ m₂ a) : slotRef m₂ a = slotRef m₁ a := by
  have p := u64_in A.slotBytes 0 (by decide)
  have b := u64_in A.slotBytes 8 (by decide)
  have form := u64_in A.slotBytes 16 (by decide)
  unfold slotRef slotAt slotP slotB slotForm
  simp only [Nat.add_zero] at p
  rw [p, b, form]

theorem InputsAgree.nodeIndex (A : InputsAgree m₁ m₂ a) (h : entry m₁ a) :
    nodeIndex m₂ a = nodeIndex m₁ a :=
  nodeIndex_same (descSame_of_agree h.1.1 A.descriptor) a.node

theorem InputsAgree.nodeOf (A : InputsAgree m₁ m₂ a) (h : entry m₁ a) :
    nodeOf m₂ a = nodeOf m₁ a := by
  unfold Ssz.Contract.DecodeValue.nodeOf
  rw [A.nodeIndex h]
  exact congrArg (fun n : Option TypeNode => n.getD default)
    ((descSame_of_agree h.1.1 A.descriptor).node (Ssz.Contract.DecodeValue.nodeIndex m₁ a))

theorem InputsAgree.nodeRecord (A : InputsAgree m₁ m₂ a) (h : entry m₁ a) :
    nodeRec (D m₂ a) (Ssz.Contract.DecodeValue.nodeIndex m₂ a) =
      nodeRec (D m₁ a) (Ssz.Contract.DecodeValue.nodeIndex m₁ a) := by
  rw [A.nodeIndex h]
  exact nodeRec_same (descSame_of_agree h.1.1 A.descriptor) (wentry_of_entry m₁ a h []).1

theorem InputsAgree.rank (A : InputsAgree m₁ m₂ a) (h : entry m₁ a) :
    rank m₂ a = rank m₁ a := by
  have Dm := descSame_of_agree h.1.1 A.descriptor
  have ix := (wentry_of_entry m₁ a h []).1
  unfold ssz_decode_value.rank decRank levelsOf extra D
  rw [A.nodeIndex h, A.slot, fuel_same Dm, info_same Dm, nodeRec_same Dm ix]

private theorem walk_nonplace (D : Descriptor) (m : Bytes) (e fuel i : Nat) (s : SlotRef)
    (hf : s.form ≠ formPlace) (sc p x y : Nat) :
    decWalk D m e fuel i s sc ⟨p, x, []⟩ = decWalk D m e fuel i s sc ⟨p, y, []⟩ := by
  cases fuel
  · rfl
  · simp only [decWalk, decStep, if_pos hf]

/-- A non-placed call starts its allocation from the slot, independently of the incoming cursor's
second word. A placed call gets that word from the public bytes. -/
theorem walk_same (A : InputsAgree m₁ m₂ a) (h : entry m₁ a) :
    SameRun (decWalk (D m₁ a) m₁ (endAddr m₁ a) (valueFuel (D m₁ a)) (nodeIndex m₁ a)
      (slotRef m₁ a) (scope m₁ a) ⟨pos m₁ a, next m₁ a, []⟩)
      (decWalk (D m₂ a) m₂ (endAddr m₂ a) (valueFuel (D m₂ a)) (nodeIndex m₂ a)
        (slotRef m₂ a) (scope m₂ a) ⟨pos m₂ a, next m₂ a, []⟩) := by
  obtain ⟨ix, form, wf, pe, part⟩ := wentry_of_entry m₁ a h []
  rw [A.endAddr, A.nodeIndex h, A.slot, A.scope, A.cursorPos]
  have sameNext :
      decWalk (D m₂ a) m₂ (endAddr m₁ a) (valueFuel (D m₂ a)) (nodeIndex m₁ a)
        (slotRef m₁ a) (scope m₁ a) ⟨pos m₁ a, next m₂ a, []⟩ =
      decWalk (D m₂ a) m₂ (endAddr m₁ a) (valueFuel (D m₂ a)) (nodeIndex m₁ a)
        (slotRef m₁ a) (scope m₁ a) ⟨pos m₁ a, next m₁ a, []⟩ := by
    by_cases hf : (slotRef m₁ a).form = formPlace
    · rw [A.cursorNext hf]
    · exact walk_nonplace _ _ _ _ _ _ hf _ _ _ _
  rw [sameNext]
  exact decWalk_frame h.1.1 A.descriptor A.payload ix pe form wf part

end Ssz.X86_64.ssz_decode_value.DecodePub
