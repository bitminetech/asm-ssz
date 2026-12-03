import SszProofs.Reference.DecodeEntry2Measure

/-!
The new decode entry conditions at contract level.

- `mb_of`: the two implications of the measure-mode entry conjunct give `MB`.
- `measure_top_deserialize`, `measure_top_deserializeSize`: the measure `DE_TOP` calls meet
  `MOk` under the L2 entries.
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2

theorem mb_of (D : Descriptor) (e i : Nat) (s : SlotRef) (st : DState)
    (h1 : (nodeRec D i).sszSize ≠ 0 → s.p + (nodeRec D i).memSize < 2 ^ 63)
    (h2 : (nodeRec D i).sszSize = 0 → (if s.form = formPlace then st.next else s.p) + 24 + 32 * (e - st.pos) < 2 ^ 62) :
    MB D e i s st := by
  rcases Nat.eq_zero_or_pos (nodeRec D i).sszSize with hs | hs
  · have hn : ¬((nodeRec D i).sszSize ≠ 0) := fun h => h hs
    unfold MB
    rw [if_neg hn]
    exact h2 hs
  · have hn : (nodeRec D i).sszSize ≠ 0 := by omega
    unfold MB
    rw [if_pos hn]
    exact h1 hn

theorem measure_top_deserialize (m : Memory) (a : Contract.Deserialize.Args) (he : Contract.Deserialize.entry m a) :
    MOk (descriptorAt m a.type) (a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized)
      (a.serialized + byteListOffset m a.serialized) (valueFuel (descriptorAt m a.type)) (descriptorAt m a.type).root
      (if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then ⟨0, 0, formPlace⟩
        else ⟨0, 0, formTop⟩) (byteListCount m a.serialized)
      ⟨a.serialized + byteListOffset m a.serialized,
        if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then
          0 + (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize else 0, []⟩ := by
  obtain ⟨hdv, _, _, _, _, _, _, _, _, _, _, _, hc, hend, _, _, hvf, _⟩ := he
  exact measure_top m a.type _ _ hdv hc hend hvf

theorem measure_top_deserializeSize (m : Memory) (a : Contract.DeserializeSize.Args)
    (he : Contract.DeserializeSize.entry m a) :
    MOk (descriptorAt m a.type) (a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized)
      (a.serialized + byteListOffset m a.serialized) (valueFuel (descriptorAt m a.type)) (descriptorAt m a.type).root
      (if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then ⟨0, 0, formPlace⟩
        else ⟨0, 0, formTop⟩) (byteListCount m a.serialized)
      ⟨a.serialized + byteListOffset m a.serialized,
        if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then
          0 + (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize else 0, []⟩ := by
  obtain ⟨hdv, _, _, _, _, _, _, _, _, _, _, hc, hend, _, _, hvf, _⟩ := he
  exact measure_top m a.type _ _ hdv hc hend hvf

end Ssz.Proofs.Reference.DecodeEntry2
