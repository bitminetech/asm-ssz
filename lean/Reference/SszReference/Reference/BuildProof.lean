import SszReference.Reference.Merkle
import SszReference.Reference.Codec

/-!
Local reference of `ssz_build_proof` along its allowed calls (include/ssz.inc):
`ssz_value_level` gives the level of the caller's value, `ssz_child_level` the
level of a nested value, and `ssz_subtree_root` each sibling.

The walk reads the generalized index from its leading bit down, as proofs.md
says v0.1.0 `node_root` reads it, one turn per bit:

- a level that mixes in a word (`mixin` 1 the length, 2 the active fields word of a
  progressive container): a right turn is the word, which has no tree below it
  (`SSZ_PATH_INTO_MIXIN` if turns remain); a left turn enters the contents, and the
  sibling is the word;
- a turn inside the bounded tree of a level: the sibling is the subtree root of the
  other half;
- a level with `depth` 64 holds a progressive spine: level `k` of the spine has its
  subtree of depth `d = 2k` from leaf `lo` on the left and the rest of the spine on the
  right. A turn on it while `lo` is at or past the leaf count is `SSZ_PATH_PAST_SPINE`;
  a right turn has the level's subtree as its sibling and goes on to the next level
  (`lo + 2^d`, `d + 2`); a left turn has the rest of the spine
  (`ssz_progressive_root` from `lo + 2^d`, `d + 2`) as its sibling and enters the bounded
  tree of depth `d` that starts at leaf `lo`;
- turns left at a leaf: packed data has no tree below a leaf
  (`SSZ_PATH_INTO_PACKED`), a leaf past the values holds no value
  (`SSZ_PATH_INTO_GAP`), a leaf that `ssz_child_level` refuses (a layout position of a
  progressive container with no field) gives its status, else the walk enters the
  child level.

The siblings come out from the node up to the root, the order of `branch`.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- Whether turn `t` from the bottom of `index` goes right. -/
def turnRight (index t : Nat) : Bool := index.testBit t

/-- The word a level mixes in: its length (`mixin` 1), or the active fields word of its
container (`mixin` 2), the word `ssz_active_fields_word` writes. -/
def walkMixinWord (D : Descriptor) (L : Level) : ByteArray :=
  if L.mixin = mixinLength then lengthWord L.length
  else activeWordOf (D.positionsOf ((D.node? (D.nodeIndex L.a)).getD default))

/-- The spine of a level from the spine level of depth `d` whose first leaf is `lo`: the
result of `ssz_progressive_root` for the range `(lo, d)`. -/
def proofSpineRoot (D : Descriptor) (m : Memory) (L : Level) (lo d : Nat) : ByteArray :=
  spineWith (leafRoot D m (valueFuel D) L) L.count lo d

mutual

/-- The siblings of the last `t` turns of `index`, from level `L` down. `fuel` bounds
the nested levels the walk may enter; every sibling is a `ssz_subtree_root`,
`ssz_progressive_root` or mixin word result with the fuel of the contracts. -/
def walkLevel (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat (List ByteArray)
  | fuel, L, index, t =>
    if t = 0 then .ok []
    else if L.mixin ≠ mixinNone then
      if turnRight index (t - 1) then
        if t - 1 ≠ 0 then .error Status.PATH_INTO_MIXIN
        else .ok [dataRoot D m (valueFuel D) L]
      else
        (walkData D m fuel L index (t - 1)).map (· ++ [walkMixinWord D L])
    else walkData D m fuel L index t
termination_by fuel => (fuel, 3, 0)

/-- The siblings of the last `t` turns of `index` inside the data tree of `L`: its spine
when its depth is 64, else its bounded tree. -/
def walkData (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat (List ByteArray)
  | fuel, L, index, t =>
    if L.depth = depthSpine then walkSpine D m fuel L index t 0 0
    else walkTree D m fuel L index t 0 L.depth
termination_by fuel => (fuel, 2, 0)

/-- The siblings of the last `t` turns of `index` on the spine of `L`, from the spine
level of depth `d` whose first leaf is `lo`. -/
def walkSpine (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → Nat → Except Nat (List ByteArray)
  | _, _, _, 0, _, _ => .ok []
  | fuel, L, index, t + 1, lo, d =>
    if L.count ≤ lo then .error Status.PATH_PAST_SPINE
    else if turnRight index t then
      (walkSpine D m fuel L index t (lo + 2 ^ d) (d + 2)).map (· ++ [subtreeRoot D m (valueFuel D) L lo d])
    else
      (walkTree D m fuel L index t lo d).map
        (· ++ [proofSpineRoot D m L (lo + 2 ^ d) (d + 2)])
termination_by fuel _ _ t _ _ => (fuel, 1, t)

/-- The siblings of the last `t` turns of `index`, inside the tree of `L` from the
subtree of depth `dd` whose first leaf is `lo`. -/
def walkTree (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → Nat → Except Nat (List ByteArray)
  | 0, _, _, t, _, 0 => if t = 0 then .ok [] else .error noCode
  | fuel + 1, L, index, t, lo, 0 =>
    if t = 0 then .ok []
    else if L.mode = modePacked then .error Status.PATH_INTO_PACKED
    else if L.count ≤ lo then .error Status.PATH_INTO_GAP
    else if childGap D L lo then .error Status.PATH_INTO_GAP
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
