import SszReference.Reference.Merkle
import SszReference.Reference.Codec

/-!
Local reference of `ssz_build_proof` along its allowed calls (include/ssz.inc):
`ssz_value_level` gives the level of the caller's value, `ssz_child_level` the
level of a nested value, and `ssz_subtree_root` each sibling.

The walk reads the generalized index from its leading bit down, as proofs.md
says v0.1.0 `node_root` reads it, one turn per bit:

- a level that mixes in its length: a right turn is the length word, which has
  no tree below it (`SSZ_PATH_INTO_MIXIN` if turns remain); a left turn enters
  the contents, and the sibling is the length word;
- a turn inside the tree of a level: the sibling is the subtree root of the
  other half;
- turns left at a leaf: packed data has no tree below a leaf
  (`SSZ_PATH_INTO_PACKED`), a leaf past the values holds no value
  (`SSZ_PATH_INTO_GAP`), else the walk enters the child level.

The siblings come out from the node up to the root, the order of `branch`.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- Whether turn `t` from the bottom of `index` goes right. -/
def turnRight (index t : Nat) : Bool := index.testBit t

mutual

/-- The siblings of the last `t` turns of `index`, from level `L` down. `fuel` bounds
the nested levels the walk may enter; every sibling is a `ssz_subtree_root` result
with the fuel of the contracts. -/
def walkLevel (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat (List ByteArray)
  | fuel, L, index, t =>
    if t = 0 then .ok []
    else if L.mixin = 1 then
      if turnRight index (t - 1) then
        if t - 1 ≠ 0 then .error Status.PATH_INTO_MIXIN
        else .ok [subtreeRoot D m (valueFuel D) L 0 L.depth]
      else
        (walkTree D m fuel L index (t - 1) 0 L.depth).map (· ++ [lengthWord L.length])
    else walkTree D m fuel L index t 0 L.depth
termination_by fuel => (fuel, 1, 0)

/-- The siblings of the last `t` turns of `index`, inside the tree of `L` from the
subtree of depth `dd` whose first leaf is `lo`. -/
def walkTree (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → Nat → Except Nat (List ByteArray)
  | 0, _, _, t, _, 0 => if t = 0 then .ok [] else .error noCode
  | fuel + 1, L, index, t, lo, 0 =>
    if t = 0 then .ok []
    else if L.mode = modePacked then .error Status.PATH_INTO_PACKED
    else if L.count ≤ lo then .error Status.PATH_INTO_GAP
    else walkLevel D m fuel (childLevel D m L lo).1 index t
  | fuel, L, index, t, lo, dd + 1 =>
    if t = 0 then .ok []
    else if turnRight index (t - 1) then
      (walkTree D m fuel L index (t - 1) (lo + 2 ^ dd) dd).map (· ++ [subtreeRoot D m (valueFuel D) L lo dd])
    else
      (walkTree D m fuel L index (t - 1) lo dd).map (· ++ [subtreeRoot D m (valueFuel D) L (lo + 2 ^ dd) dd])
termination_by fuel _ _ _ _ dd => (fuel, 0, dd)

end

/-- Reference of `ssz_build_proof` through the L0 helpers, on the level `L` that
`ssz_value_level` writes for the caller's value, with the order of checks of
proofs.md: the index for 0 and 1, then `scratch`, then the path, then `branch`. -/
def buildProofL0 (D : Descriptor) (m : Memory) (L : Level) (index : Nat) (scratchOk : Bool)
    (branchSize : Nat) : Except Nat (List ByteArray) :=
  if index = 0 then .error Status.NOT_A_GINDEX
  else if index = 1 then .error Status.ROOT_HAS_NO_BRANCH
  else if !scratchOk then .error Status.BUFFER_TOO_SMALL
  else match walkLevel D m (valueFuel D) L index (Nat.log2 index) with
    | .error c => .error c
    | .ok nodes => if branchSize < 24 + 32 * nodes.length then .error Status.BUFFER_TOO_SMALL else .ok nodes

end Ssz.Reference
