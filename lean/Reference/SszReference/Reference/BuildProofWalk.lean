import SszReference.Reference.BuildProof
import SszReference.Reference.ValueLevelWalk

/-!
Loop-level reference of `ssz_build_proof(type, value, gindex, scratch, branch)`
(asm/core/arm64/ssz.s; the x86-64 and RISC-V files run the same loops).

Order, as the assembly runs it:
1. index 0: `SSZ_NOT_A_GINDEX`; index 1: `SSZ_ROOT_HAS_NO_BRANCH`;
2. `scratch.size < node.scratch`: `SSZ_BUFFER_TOO_SMALL`;
3. `D` := 63 − clz(index), floor(log2 index);
4. pass 0 checks the path with no write to `branch`; a refusal of the path returns its
   status; then `branch.size < 24 + 32 × D`: `SSZ_BUFFER_TOO_SMALL`; else `offset` := 24,
   `count` := `D`, and pass 1 runs the same walk and writes the nodes; status `SSZ_OK`.
One pass (labels 30 to 38): `ssz_value_level` for the caller's value into
`scratch + 160`, the work at `scratch + 256` with size `scratch.size − 256`, then per
level with `t` index bits left (label 31):
- `t` = 0: end of the pass;
- `mixin` ≠ 0: the turn takes bit `t − 1`; right: `SSZ_PATH_INTO_MIXIN` when bits
  remain, else the node is `ssz_subtree_root(level, (0, depth))` and the pass ends;
  left: the node is the length word (u64 `length`, 24 zero bytes), and the tree below
  takes the other `t − 1` bits;
- down the tree (label 36): while `step < t` and `step < depth`: `step` += 1,
  `q` := 2 × `q` + bit `t − step`; the node is `ssz_subtree_root(level, ((q xor 1) <<
  (depth − step), depth − step))`;
- after the tree (label 38): `t ≤ depth` ends the pass; else the path goes into leaf
  `q`: packed level `SSZ_PATH_INTO_PACKED`, `q ≥ count` `SSZ_PATH_INTO_GAP`, else
  `ssz_child_level(level, q)` into `work + 8`, the child work at `work + 104` with size
  `work.size − 104`, and the next level takes the other `t − depth` bits.
Each node is written at `branch + 24 + 32 × (D − used)`, `used` the turns taken so far:
the walk lists the nodes in the order they are written, from the root down, so the
branch from the node up is the reversed list.

`fuel` bounds the levels; it is a Lean device and the assembly has no such check.
At a leaf the walk tests it before the leaf's checks, as `walkTree` does.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- Bit `s` of `index`, as `lsr` and `and 1` give it. -/
def idxBit (index s : Nat) : Nat := (index >>> s) % 2

/-- Label 36: the turns down the tree of a level. `sib lo depth` is the
`ssz_subtree_root` result for the range. Returns `q` and the nodes written so far. -/
def treeLoop (sib : Nat → Nat → ByteArray) (index bitsLeft treeDepth : Nat) (step q : Nat)
    (acc : List ByteArray) : Nat × List ByteArray :=
  if step < bitsLeft ∧ step < treeDepth then
    let q' := 2 * q + idxBit index (bitsLeft - (step + 1))
    treeLoop sib index bitsLeft treeDepth (step + 1) q'
      (acc ++ [sib ((q' ^^^ 1) <<< (treeDepth - (step + 1))) (treeDepth - (step + 1))])
  else (q, acc)
termination_by treeDepth - step

/-- Labels 31 to 38: the nodes of one pass from level `L` with `t` index bits left, in
the order written, or the refusal. -/
def proofLevels (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat (List ByteArray)
  | fuel, L, index, t =>
    let tree := fun (t : Nat) =>
      let r := treeLoop (subtreeRoot D m (valueFuel D) L) index t L.depth 0 0 []
      if t ≤ L.depth then .ok r.2
      else match fuel with
        | 0 => .error noCode
        | f + 1 =>
          if L.mode = modePacked then .error Status.PATH_INTO_PACKED
          else if L.count ≤ r.1 then .error Status.PATH_INTO_GAP
          else (proofLevels D m f (childLevelWalk D m L r.1).1 index (t - L.depth)).map (r.2 ++ ·)
    if t = 0 then .ok []
    else if L.mixin ≠ 0 then
      if idxBit index (t - 1) = 1 then
        if t - 1 ≠ 0 then .error Status.PATH_INTO_MIXIN
        else .ok [subtreeRoot D m (valueFuel D) L 0 L.depth]
      else (tree (t - 1)).map (lengthWord L.length :: ·)
    else tree t

/-- Label 36 in pass 0: the turns down the tree of a level, `q` only. -/
def qLoop (index bitsLeft treeDepth : Nat) (step q : Nat) : Nat :=
  if step < bitsLeft ∧ step < treeDepth then
    qLoop index bitsLeft treeDepth (step + 1) (2 * q + idxBit index (bitsLeft - (step + 1)))
  else q
termination_by treeDepth - step

/-- Pass 0 (labels 31 to 38 with `pass` = 0): the same tests in the same order as
`proofLevels`, with no `ssz_subtree_root` call and no write to `branch`. -/
def checkLevels (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat Unit
  | fuel, L, index, t =>
    let tree := fun (t : Nat) =>
      let q := qLoop index t L.depth 0 0
      if t ≤ L.depth then .ok ()
      else match fuel with
        | 0 => .error noCode
        | f + 1 =>
          if L.mode = modePacked then .error Status.PATH_INTO_PACKED
          else if L.count ≤ q then .error Status.PATH_INTO_GAP
          else checkLevels D m f (childLevelWalk D m L q).1 index (t - L.depth)
    if t = 0 then .ok ()
    else if L.mixin ≠ 0 then
      if idxBit index (t - 1) = 1 then
        if t - 1 ≠ 0 then .error Status.PATH_INTO_MIXIN else .ok ()
      else tree (t - 1)
    else tree t

/-- `ssz_build_proof` with its two passes: the index and scratch checks, pass 0, the
branch size check, then pass 1, which writes `offset`, `count` and the nodes. -/
def buildProofPasses (D : Descriptor) (m : Memory) (L : Level) (index : Nat) (scratchOk : Bool)
    (branchSize : Nat) : Except Nat (List ByteArray) :=
  if index = 0 then .error Status.NOT_A_GINDEX
  else if index = 1 then .error Status.ROOT_HAS_NO_BRANCH
  else if !scratchOk then .error Status.BUFFER_TOO_SMALL
  else match checkLevels D m (valueFuel D) L index (Nat.log2 index) with
    | .error c => .error c
    | .ok () =>
      if branchSize < 24 + 32 * Nat.log2 index then .error Status.BUFFER_TOO_SMALL
      else match proofLevels D m (valueFuel D) L index (Nat.log2 index) with
        | .error c => .error c
        | .ok nodes => .ok nodes.reverse

/-- Loop-level reference of `ssz_build_proof` on the level `ssz_value_level` writes for
the caller's value: the branch from the node up, or the refusal. -/
def buildProofWalk (D : Descriptor) (m : Memory) (L : Level) (index : Nat) (scratchOk : Bool)
    (branchSize : Nat) : Except Nat (List ByteArray) :=
  if index = 0 then .error Status.NOT_A_GINDEX
  else if index = 1 then .error Status.ROOT_HAS_NO_BRANCH
  else if !scratchOk then .error Status.BUFFER_TOO_SMALL
  else match proofLevels D m (valueFuel D) L index (Nat.log2 index) with
    | .error c => .error c
    | .ok nodes =>
      if branchSize < 24 + 32 * Nat.log2 index then .error Status.BUFFER_TOO_SMALL else .ok nodes.reverse

end Ssz.Reference
