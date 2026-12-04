import SszReference.Reference.HashPair

/-!
`subtreeWith`: the root of a perfect subtree over a leaf function. It sits apart from
`Merkle.lean` so that the progressive spine (`Progressive/Spine.lean`, which builds on it)
can be imported by `Merkle.lean` and `Layout/Descriptor.lean` without an import cycle.
-/
namespace Ssz.Reference

open EthLib.Serialization.Ssz

/-- The root of the subtree of depth `d` whose first leaf is `lo`, over `count`
leaves given by `leaf`; leaves at and after `count` are zero, and a subtree with
no data is the zero root of its depth. -/
def subtreeWith (leaf : Nat → ByteArray) (count : Nat) (lo : Nat) : Nat → ByteArray
  | 0 => if count ≤ lo then zeroSubtree 0 else leaf lo
  | d + 1 =>
    if count ≤ lo then zeroSubtree (d + 1)
    else hashPair (subtreeWith leaf count lo d) (subtreeWith leaf count (lo + 2 ^ d) d)

end Ssz.Reference
