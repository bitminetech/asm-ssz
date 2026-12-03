import SszReference.Contract.ssz_serialize
import SszReference.Contract.ssz_serialize_size
import SszReference.Contract.ssz_deserialize
import SszReference.Contract.ssz_deserialize_size
import SszReference.Contract.ssz_hash_tree_root
import SszReference.Contract.ssz_build_proof

/-!
The descriptor end of the six L2 entries that fill a `Ctx`.

Each of these entries asks `type + size < 2^64` (its last conjunct). With the layout
rules of `DescriptorValid` (`nodes_offset ≤ fields_offset ≤ size`), the two words that
SETUP_CTX stores, `type + nodes_offset` and `type + fields_offset`, do not wrap in
64 bits, so they equal the natural sums that `CtxFor` asks.

- `offsets_nowrap`: from `DescriptorValid m d` and `d + size < 2^64`;
- `<Contract>.nodes_nowrap`, `<Contract>.fields_nowrap`: from the entry of each of the
  six contracts.
-/
namespace Ssz.Proofs.Reference.DescriptorEnd

open Crypto.Baseline Ssz.Layout

/-- A valid descriptor that ends below 2^64 has its nodes and fields offsets below 2^64
when added to its address. -/
theorem offsets_nowrap {m : Memory} {d : Nat} (hv : DescriptorValid m d)
    (hend : d + (descriptorAt m d).size < 2 ^ 64) :
    d + (descriptorAt m d).nodesOffset < 2 ^ 64 ∧ d + (descriptorAt m d).fieldsOffset < 2 ^ 64 := by
  obtain ⟨_, _, _, _, hnf, _, hfs, _⟩ := hv
  have h1 := Nat.le_trans (Nat.le_add_right _ _) hnf
  have h2 := Nat.le_trans (Nat.le_add_right _ _) hfs
  constructor <;> omega

namespace Serialize
variable {m : Memory} {a : Ssz.Contract.Serialize.Args}

theorem nodes_nowrap (he : Ssz.Contract.Serialize.entry m a) :
    a.type + (descriptorAt m a.type).nodesOffset < 2 ^ 64 :=
  (offsets_nowrap he.1.1 he.2.2.2.2.2.2.2.2.2).1

theorem fields_nowrap (he : Ssz.Contract.Serialize.entry m a) :
    a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64 :=
  (offsets_nowrap he.1.1 he.2.2.2.2.2.2.2.2.2).2

end Serialize

namespace SerializeSize
variable {m : Memory} {a : Ssz.Contract.SerializeSize.Args}

theorem nodes_nowrap (he : Ssz.Contract.SerializeSize.entry m a) :
    a.type + (descriptorAt m a.type).nodesOffset < 2 ^ 64 :=
  (offsets_nowrap he.1.1 he.2.2.2.2.2.2.2.2).1

theorem fields_nowrap (he : Ssz.Contract.SerializeSize.entry m a) :
    a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64 :=
  (offsets_nowrap he.1.1 he.2.2.2.2.2.2.2.2).2

end SerializeSize

namespace Deserialize
variable {m : Memory} {a : Ssz.Contract.Deserialize.Args}

theorem nodes_nowrap (he : Ssz.Contract.Deserialize.entry m a) :
    a.type + (descriptorAt m a.type).nodesOffset < 2 ^ 64 :=
  (offsets_nowrap he.1 he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1

theorem fields_nowrap (he : Ssz.Contract.Deserialize.entry m a) :
    a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64 :=
  (offsets_nowrap he.1 he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2

end Deserialize

namespace DeserializeSize
variable {m : Memory} {a : Ssz.Contract.DeserializeSize.Args}

theorem nodes_nowrap (he : Ssz.Contract.DeserializeSize.entry m a) :
    a.type + (descriptorAt m a.type).nodesOffset < 2 ^ 64 :=
  (offsets_nowrap he.1 he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1

theorem fields_nowrap (he : Ssz.Contract.DeserializeSize.entry m a) :
    a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64 :=
  (offsets_nowrap he.1 he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2

end DeserializeSize

namespace HashTreeRoot
variable {m : Memory} {a : Ssz.Contract.HashTreeRoot.Args}

theorem nodes_nowrap (he : Ssz.Contract.HashTreeRoot.entry m a) :
    a.type + (descriptorAt m a.type).nodesOffset < 2 ^ 64 :=
  (offsets_nowrap he.1.1 he.2.2.2.2.2.2.2).1

theorem fields_nowrap (he : Ssz.Contract.HashTreeRoot.entry m a) :
    a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64 :=
  (offsets_nowrap he.1.1 he.2.2.2.2.2.2.2).2

end HashTreeRoot

namespace BuildProof
variable {m : Memory} {a : Ssz.Contract.BuildProof.Args}

theorem nodes_nowrap (he : Ssz.Contract.BuildProof.entry m a) :
    a.type + (descriptorAt m a.type).nodesOffset < 2 ^ 64 :=
  (offsets_nowrap he.1.1 he.2.2.2.2.2.2.2.2.2.2).1

theorem fields_nowrap (he : Ssz.Contract.BuildProof.entry m a) :
    a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64 :=
  (offsets_nowrap he.1.1 he.2.2.2.2.2.2.2.2.2.2).2

end BuildProof

end Ssz.Proofs.Reference.DescriptorEnd
