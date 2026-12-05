import SszProofs.Reference.DecodeEntry2Measure

/-!
The new decode entry conditions at contract level.

- `mb_of`: the measure-mode entry conjunct gives `MB`.
- `measure_top_deserialize`, `measure_top_deserializeSize`: the measure `DE_TOP` calls meet
  `MOk` under the L2 entries.
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2

theorem measure_top_deserialize (m : Memory) (a : Contract.Deserialize.Args) (he : Contract.Deserialize.entry m a) :
    MOk (descriptorAt m a.type) (a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized)
      (a.serialized + byteListOffset m a.serialized) (valueFuel (descriptorAt m a.type)) (descriptorAt m a.type).root
      (if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then ⟨0, 0, formPlace⟩
        else ⟨0, 0, formTop⟩) (byteListCount m a.serialized)
      ⟨a.serialized + byteListOffset m a.serialized,
        if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then
          0 + (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize else 0, []⟩ := by
  obtain ⟨hdv, _, _, _, _, _, _, _, _, _, _, hend, _⟩ := he
  exact measure_top m a.type _ _ hdv (MerkleWalkBounds.u64At_lt _ _) hend

theorem measure_top_deserializeSize (m : Memory) (a : Contract.DeserializeSize.Args)
    (he : Contract.DeserializeSize.entry m a) :
    MOk (descriptorAt m a.type) (a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized)
      (a.serialized + byteListOffset m a.serialized) (valueFuel (descriptorAt m a.type)) (descriptorAt m a.type).root
      (if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then ⟨0, 0, formPlace⟩
        else ⟨0, 0, formTop⟩) (byteListCount m a.serialized)
      ⟨a.serialized + byteListOffset m a.serialized,
        if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then
          0 + (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize else 0, []⟩ := by
  obtain ⟨hdv, _, _, _, _, _, _, _, _, _, hend, _⟩ := he
  exact measure_top m a.type _ _ hdv (MerkleWalkBounds.u64At_lt _ _) hend

end Ssz.Proofs.Reference.DecodeEntry2
