import SszProofs.ARM64.ssz_deserialize_size.PubLocal
import SszProofs.ARM64.ssz_deserialize_size.Res
import SszProofs.Reference.FrameCodecWalk

/-! Public-data agreement for the measure walk of ARM64 `ssz_deserialize_size`. -/

namespace Ssz.ARM64.ssz_deserialize_size

open Ssz.ARM64.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 600000

variable {m₁ m₂ : Bytes} {a : Args}

/-- Agreement on the encoded bytes and descriptor gives the same measure-walk verdict. -/
theorem measureWalk_same (h : entry m₁ a) (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (slot : SlotRef) (next : Nat)
    (form : slot.form = formPlace ∨
      ((rootNode m₁ a.type).sszSize = 0 ∧ (slot.form = formNested ∨ slot.form = formTop)))
    (part : slot.form = formPlace → (rootNode m₁ a.type).sszSize = 0 → slot.p + 16 ≤ next) :
    SameRun (WF m₁ a slot ⟨startN m₁ a, next, []⟩) (WF m₂ a slot ⟨startN m₂ a, next, []⟩) := by
  obtain ⟨_, _, hoffset, hcount⟩ := publicWords_same h agree
  have hd : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := agree.mono (fun _ hp => Or.inl hp)
  have hfit : startN m₁ a + byteListCount m₁ a.serialized ≤ 2 ^ 64 := by
    have := (bl_facts h).2
    unfold startN
    omega
  have hb : SameBytes m₁ m₂ (startN m₁ a) (byteListCount m₁ a.serialized) :=
    sameBytes_of_agree (agree.mono (fun _ hp => Or.inr (Or.inr (Or.inl hp)))) hfit
  have hbytes : SameBytes m₁ m₂ (startN m₁ a)
      ((startN m₁ a + byteListCount m₁ a.serialized) - startN m₁ a) := by
    rw [Nat.add_sub_cancel_left]; exact hb
  have hwf : ∃ desc, (DD m₁ a).rootDesc = some desc ∧ desc.wellFormed = .ok () :=
    h.1.2.2.2.2.2.2.2.2.2.2.1
  have hi : (DD m₁ a).root < (DD m₁ a).nodesCount := (dfacts h).2.2.1
  have hs : startN m₂ a = startN m₁ a := congrArg (a.serialized + ·) hoffset
  have frame := @decWalk_frame m₁ m₂ a.type (DD m₁ a).root slot (byteListCount m₁ a.serialized)
    (startN m₁ a) next (startN m₁ a + byteListCount m₁ a.serialized)
    h.1 hd hbytes hi (Nat.le_add_right _ _)
    (by rw [rootNode_rec h]; exact form) hwf (by rw [rootNode_rec h]; exact part)
  have sameDescriptor := descSame_of_agree h.1 hd
  simpa only [WF, hs, hcount, sameDescriptor.root] using frame

end Ssz.ARM64.ssz_deserialize_size
