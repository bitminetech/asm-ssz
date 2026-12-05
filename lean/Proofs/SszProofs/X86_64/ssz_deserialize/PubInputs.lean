import SszProofs.X86_64.ssz_deserialize.Top
import SszProofs.Reference.FrameCodecWalk
import SszProofs.X86_64.ssz_deserialize.WriteReference

/-! The readable bytes determine the descriptor, scratch capacity, serialized bounds, and
reference size calculation. -/
namespace Ssz.X86_64.ssz_deserialize
open X86 Ssz.X86_64 Machine MerkleRec Ssz.Layout Ssz.Contract.Deserialize
open Ssz.Reference Ssz.Proofs.Reference.Frame

variable {m₁ m₂ : Bytes} {a : Args}

/-- Agreement on the fields used to pick the decode path and size reference. -/
structure InputsAgree (m₁ m₂ : Bytes) (a : Args) : Prop where
  descriptor : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂
  scratch : scratchSize m₂ a.scratch = scratchSize m₁ a.scratch
  listSize : byteListSize m₂ a.serialized = byteListSize m₁ a.serialized
  start : startOf m₂ a = startOf m₁ a
  count : countOf m₂ a = countOf m₁ a
  serialized : SameBytes m₁ m₂ (startOf m₁ a) (countOf m₁ a)
  capacity : (root m₁ a).sszSize = 0 → u64At m₂ a.value = u64At m₁ a.value

/-- The input relations come from the contract's public bytes. -/
theorem inputs_agree (ent : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    InputsAgree m₁ m₂ a := by
  obtain ⟨_, off, _, withinList, listFits⟩ := ent.2.1
  have scratchFits := ent.2.2.1.2.2
  have scratchMin := ent.2.2.1.2.1
  unfold Fits at listFits scratchFits
  have hdr : SameBytes m₁ m₂ a.serialized 24 :=
    sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega)
  have scr : SameBytes m₁ m₂ a.scratch 8 :=
    sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inl hp))))).symm) (by omega)
  refine ⟨fun p hp => (ag p (Or.inl hp)).symm, u64At_same scr, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [byteListSize, Nat.add_zero] using u64_in hdr 0 (by decide)
  · unfold startOf byteListOffset
    rw [u64_in hdr 8 (by decide)]
  · exact u64_in hdr 16 (by decide)
  · exact sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inl hp)))).symm)
      (by unfold startOf countOf; omega)

  · intro hz
    have room := ent.2.2.2.2.1 hz
    have fit := ent.2.2.2.2.2.1
    unfold valueExtent at fit
    rw [if_pos hz] at fit
    exact u64At_same (sameBytes_of_agree (fun p hp =>
      (ag p (Or.inr (Or.inr (Or.inr (Or.inr hp))))).symm) (by omega))

theorem InputsAgree.rootAddr (h : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) :
    ssz_deserialize.rootAddr m₂ a = ssz_deserialize.rootAddr m₁ a := by
  have d := descSame_of_agree hv h.descriptor
  unfold ssz_deserialize.rootAddr
  rw [nodeAddr_same d, d.root]

theorem InputsAgree.rootNode (h : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) :
    Ssz.Layout.rootNode m₂ a.type = Ssz.Layout.rootNode m₁ a.type :=
  rootNode_frame hv h.descriptor

theorem InputsAgree.big (h : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) :
    Big m₂ a ↔ Big m₁ a := by
  unfold Big
  rw [h.scratch, h.rootNode hv]

theorem InputsAgree.extent (h : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) :
    valueExtent m₂ a = valueExtent m₁ a := by
  unfold valueExtent root
  rw [h.rootNode hv]
  split
  · exact h.capacity (by assumption)
  · rfl

theorem InputsAgree.outcome (h : InputsAgree m₁ m₂ a) (ent : entry m₁ a) :
    (∀ c, measureWalk m₂ a = .error c ↔ measureWalk m₁ a = .error c) ∧
    ∀ st size, measureWalk m₁ a = .ok (st, size) → ∃ st', measureWalk m₂ a = .ok (st', size) := by
  have hend := ent.2.2.2.2.2.2.2.2.2.2.2.1
  have fits : Fits (startOf m₁ a) (countOf m₁ a) := by
    unfold Fits startOf countOf
    omega
  unfold measureWalk
  rw [h.start, h.count]
  exact deTopWalk_frame ent.1 h.descriptor fits h.serialized

end Ssz.X86_64.ssz_deserialize
