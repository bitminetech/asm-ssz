import SszProofs.Reference.FrameValue
import SszReference.Reference.DecodeValue
import SszReference.Reference.Encode

/-!
Frame lemmas, part 4: the codec references `encodeValue` and `decodeValue`.

- `encodeValue` reads the value (through `slotValue`) and the descriptor:
  `encodeValue_frame` under the slot frame.
- `decodeValue` reads the encoded bytes `[pos, endAddr)` and the descriptor; the images
  it builds (`fixedImage`, `partImage`, `varImage`, `topImage`) read only the descriptor:
  `images_same`, `decodeValue_frame`.
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0

section Swap

variable {D D' : Descriptor} (hD : DescSame D D')
include hD

/-- The images read only the descriptor view. -/
theorem images_same : ∀ fuel, (∀ i v, fixedImage D' fuel i v = fixedImage D fuel i v) ∧
    (∀ i v, partImage D' fuel i v = partImage D fuel i v) ∧ (∀ i v, varImage D' fuel i v = varImage D fuel i v)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | fuel + 1 => by
    obtain ⟨h1, h2, h3⟩ := images_same fuel
    refine ⟨fun i v => ?_, fun i v => ?_, fun i v => ?_⟩
    · simp only [fixedImage, hD.node, fieldsOf_same hD, h1]
    · simp only [partImage, hD.node, h1, h3]
    · simp only [varImage, hD.node, fieldsOf_same hD, h1, h2]

theorem fixedImage_same (fuel i : Nat) (v : Value) : fixedImage D' fuel i v = fixedImage D fuel i v :=
  (images_same hD fuel).1 i v

theorem partImage_same (fuel i : Nat) (v : Value) : partImage D' fuel i v = partImage D fuel i v :=
  (images_same hD fuel).2.1 i v

theorem varImage_same (fuel i : Nat) (v : Value) : varImage D' fuel i v = varImage D fuel i v :=
  (images_same hD fuel).2.2 i v

theorem topImage_same (i : Nat) (v : Value) : topImage D' i v = topImage D i v := by
  simp only [topImage, hD.node, valueFuel_same hD, fixedImage_same hD, varImage_same hD]

/-- `ssz_decode_value`'s reference reads the encoded bytes `[pos, endAddr)` and the descriptor. -/
theorem decodeValue_frame {m m' : Memory} (i : Nat) (s : SlotRef) (scope pos next endAddr : Nat)
    (hb : SameBytes m m' pos (endAddr - pos)) :
    decodeValue D' m' i s scope pos next endAddr = decodeValue D m i s scope pos next endAddr := by
  simp only [decodeValue, descOf_same hD, hD.node, bytesAt_same hb, valueFuel_same hD, fixedImage_same hD,
    varImage_same hD, partImage_same hD]

/-- `ssz_encode_value`'s reference reads the descriptor and the value. -/
theorem encodeValue_frame {m m' : Memory} (i : Nat) (s : SlotRef)
    (hv : slotValue D' m' i s = slotValue D m i s) : encodeValue D' m' i s = encodeValue D m i s := by
  simp only [encodeValue, descOf_same hD, hv]

end Swap

/-- `encodeValue` of a valid slot under agreement on the descriptor and the value's bytes. -/
theorem encodeValue_frame_at {m m' : Memory} {d i : Nat} {s : SlotRef} (hdv : DescriptorValid m d)
    (hda : AgreeOn (descriptorBytes m d) m m') (hv : SlotValid (descriptorAt m d) m i s)
    (ha : AgreeOn (slotSpan (descriptorAt m d) m i s) m m') :
    encodeValue (descriptorAt m' d) m' i s = encodeValue (descriptorAt m d) m i s :=
  encodeValue_frame (descSame_of_agree hdv hda) i s (slot_frame_at hdv hda hv ha).value

end Ssz.Proofs.Reference.Frame
