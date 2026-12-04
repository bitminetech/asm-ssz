import SszReference.Reference.Merkle
import SszReference.Reference.Encode

/-!
The L0 references compose to the L2 references along the allowed calls of
include/ssz.inc.

Proved here:
- `ssz_hash_pair` is EthLib's node hash `combine`.
- `ssz_subtree_root` over leaves that are EthLib's chunks is EthLib's
  `subtreeAt`, the bounded-tree root that `hashTreeRoot` and `nodeRoot` use.
- `ssz_level_root` is that subtree root with the length mixed in by EthLib's
  `mixIn` and `lengthWord`.
- `ssz_encode_value` at the root type and the caller's value is the
  `ssz_serialize` reference.
- The unfolding lemmas of `Reference.Merkle` show each L0 reference calls
  only its allowed callees.

`MerkleComposes`, that `ssz_level_root` on the level `ssz_value_level` writes
for a valid value equals EthLib's `hashTreeRoot`, is stated here and proved in
`MerkleComposes.merkleComposes`.
-/
namespace Ssz.Proofs.Reference

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem hashPair_combine (l r : ByteArray) : hashPair l r = combine l r := rfl

/-- The SSZ zero roots of the SHA-256 hasher are EthLib's `zeroSubtree`. -/
theorem sha256Hasher_zero (d : Nat) : sha256Hasher.zeroSubtree d = zeroSubtree d := rfl

/-- `ssz_subtree_root` over EthLib's chunks is EthLib's `subtreeAt`. -/
theorem subtreeWith_eq_subtreeAt (chunks : Array ByteArray) (leaf : Nat → ByteArray)
    (hleaf : ∀ k, k < chunks.size → leaf k = padded zeroChunk chunks k) :
    ∀ d lo, subtreeWith leaf chunks.size lo d = subtreeAt chunks d lo := by
  intro d
  induction d with
  | zero =>
    intro lo
    unfold subtreeWith subtreeAt subtreeAtM
    by_cases h : chunks.size ≤ lo
    · simp only [h, if_true]
      rfl
    · simp only [h, if_false]
      exact hleaf lo (by omega)
  | succ d ih =>
    intro lo
    unfold subtreeWith
    rw [subtreeAt, subtreeAtM]
    by_cases h : chunks.size ≤ lo
    · simp only [h, if_true]
      rfl
    · simp only [h, if_false]
      rw [ih lo, ih (lo + 2 ^ d)]
      rfl

/-- `ssz_level_root` mixes in the length as EthLib's `mixIn` of its `lengthWord`. -/
theorem levelRoot_mixin (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (h : L.mixin = 1)
    (hd : L.depth ≠ depthSpine) :
    levelRoot D m (fuel + 1) L = mixIn (Ssz.Reference.subtreeRoot D m fuel L 0 L.depth) (lengthWord L.length) := by
  rw [levelRoot_succ_of_ne_spine D m fuel L hd (by omega), if_pos h]
  rfl

theorem levelRoot_plain (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (h : L.mixin ≠ 1)
    (h2 : L.mixin ≠ 2) (hd : L.depth ≠ depthSpine) :
    levelRoot D m (fuel + 1) L = Ssz.Reference.subtreeRoot D m fuel L 0 L.depth := by
  rw [levelRoot_succ_of_ne_spine D m fuel L hd h2, if_neg h]

/-- `ssz_subtree_root` with the leaves of a level whose leaves are EthLib's chunks is
EthLib's `subtreeAt`. -/
theorem subtreeRoot_eq_subtreeAt (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level)
    (chunks : Array ByteArray) (hcount : L.count = chunks.size)
    (hleaf : ∀ k, k < chunks.size → leafRoot D m fuel L k = padded zeroChunk chunks k) (d lo : Nat) :
    Ssz.Reference.subtreeRoot D m fuel L lo d = subtreeAt chunks d lo := by
  unfold Ssz.Reference.subtreeRoot
  rw [hcount]
  exact subtreeWith_eq_subtreeAt chunks _ hleaf d lo

/-- `ssz_encode_value` composes to `ssz_serialize` at the root type. -/
theorem encode_composes (D : Descriptor) (m : Memory) (s : SlotRef) (d : Desc) (v : Value)
    (hd : D.rootDesc = some d) (hv : Contract.L0.slotValue D m D.root s = some v) :
    encodeValue D m D.root s = Ssz.Reference.serialize d v :=
  encodeValue_root D m s d v hd hv

/-- The L0 merkleization references compose to EthLib's `hashTreeRoot` for every
valid descriptor and value. Proved in `MerkleComposes.merkleComposes`. -/
def MerkleComposes : Prop :=
  ∀ (m : Memory) (d v : Nat) (desc : Desc) (value : Value),
    DescriptorValid m d → ValueValid m d v value → (descriptorAt m d).rootDesc = some desc →
      let D := descriptorAt m d
      let n := (D.node? D.root).getD default
      let slot : SlotRef := ⟨v, v, if n.sszSize ≠ 0 then formPlace else formTop⟩
      EthLib.Serialization.Ssz.hashTreeRoot desc value = Except.ok (levelRoot D m (valueFuel D) (valueLevel D m D.root slot))

end Ssz.Proofs.Reference
