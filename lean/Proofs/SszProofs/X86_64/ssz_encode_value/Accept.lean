import SszProofs.X86_64.ssz_encode_value.Leaf
import SszProofs.Reference.EncodeComposes
import SszProofs.Reference.CallSiteEncodeChildReads2

/-! The reference accepts the call on the paths that make no offset check: a fixed-size leaf, a
`ByteList` or `BitList` part, and the elements of a fixed size. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody PartAt partBody elemSlot)

/-- The reference walk with its refusals accepts the call. -/
def Accepts (m : Bytes) (a : Args) : Prop :=
  ∃ b, encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) = .ok b

theorem doneC_of_accepts {e : Env} {m : Bytes} {a : Args} {t : Cpu} (d : Done e m a t (W0 m a)) (hacc : Accepts m a) :
    DoneC e m a t (encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a)) := by
  obtain ⟨b, hb⟩ := hacc
  rw [hb, DoneC_ok]; exact d

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem walkC_unfold : encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) =
    encStepC (D m a) m (cwC m a) (nodeIndex m a) (slotRef m a) ByteArray.empty := by
  unfold encodeWalkC
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.valueFuel_eq]; rfl

theorem accepts_leaf (hf : (sl m a).form = 0) (hs : (nd m a).sszSize ≠ 0) (hk : (nd m a).kind ≠ kindContainer)
    (hv : (nd m a).kind ≠ kindVector) : Accepts m a := by
  have hfp : (slotRef m a).form = formPlace := hf
  refine ⟨ByteArray.empty ++ bytesAt m (slotRef m a).p (nd m a).sszSize, ?_⟩
  rw [h.walkC_unfold]
  simp [encStepC, hfp, hs, hk, hv]

theorem walkC_part {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) :
    encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) = encPartC (D m a) m (cwC m a) (nd m a) r b ByteArray.empty := by
  rw [h.walkC_unfold]
  rcases hrb with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
  · show encStepC _ _ _ _ _ _ = _; unfold encStepC; rw [if_pos hf, if_neg hk]
  · have hf' : ¬(slotRef m a).form ≠ formPlace := fun c => c hf
    show encStepC _ _ _ _ _ _ = _; unfold encStepC; rw [if_neg hf', if_pos hs]

theorem accepts_byteList {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (k : (nd m a).kind = kindByteList) :
    Accepts m a := by
  unfold Accepts
  rw [h.walkC_part hrb, Ssz.Proofs.Reference.EncodeComposes.partC_unfold]
  simp only [k, show kindByteList ≠ kindContainer by decide, if_false, if_true]
  exact ⟨_, rfl⟩

theorem accepts_bitList {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (k : (nd m a).kind = kindBitList) :
    Accepts m a := by
  unfold Accepts
  rw [h.walkC_part hrb, Ssz.Proofs.Reference.EncodeComposes.partC_unfold]
  simp only [k, show kindBitList ≠ kindContainer by decide, show kindBitList ≠ kindByteList by decide, if_false, if_true]
  exact ⟨_, rfl⟩

theorem accepts_elems_fixed {ee c A : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) : Accepts m a := by
  unfold Accepts
  rw [h.walkC_unfold, Ssz.Proofs.Reference.CallSite.EncodeChild.stepC_elems hbd]
  by_cases hk : (nodeRec (D m a) ee).kind ≤ kindBoolean
  · rw [Ssz.Proofs.Reference.EncodeComposes.elemsC_basic _ _ _ _ _ _ _ hes hk]
    exact ⟨_, rfl⟩
  · have hc : ∀ k, k < c → ∀ o, cwC m a ee ⟨A + k * (nodeRec (D m a) ee).memSize, A + k * (nodeRec (D m a) ee).memSize, formPlace⟩ o =
        .ok (cw m a ee ⟨A + k * (nodeRec (D m a) ee).memSize, A + k * (nodeRec (D m a) ee).memSize, formPlace⟩ o) := by
      intro k hkc o
      have pc0 : PCall m a ee (elemSlot (D m a) ee A k) (Ssz.Proofs.Reference.CallSite.EncodeChild.elemPre (D m a) (cw m a) ee A k .empty) :=
        .elemFixed hbd hes hk hkc
      obtain ⟨cb, ok, hcb, _, _, _, hfx, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
      have hok : ok = true := hfx hes
      subst hok
      have e1 : encWalkC (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)) ee
          ⟨A + k * (nodeRec (D m a) ee).memSize, A + k * (nodeRec (D m a) ee).memSize, formPlace⟩ o =
          Ssz.Proofs.Reference.EncodeComposes.verdict true (o ++ cb) := hcb.2.2.1 o
      have e2 : encWalk (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)) ee
          ⟨A + k * (nodeRec (D m a) ee).memSize, A + k * (nodeRec (D m a) ee).memSize, formPlace⟩ o = o ++ cb := hcb.2.1 o
      show encWalkC (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)) _ _ o = .ok (encWalk (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)) _ _ o)
      rw [e1, e2]; rfl
    rw [Ssz.Proofs.Reference.EncodeComposes.elemsC_composite (D m a) m (cw m a) (cwC m a) ee c A _ hes hk hc]
    exact ⟨_, rfl⟩

end Setup

end Ssz.X86_64.ssz_encode_value
