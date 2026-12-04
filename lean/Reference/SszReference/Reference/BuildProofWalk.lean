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
One pass (labels 30 to 38 and 59 to 63): `ssz_value_level` for the caller's value into
`scratch + 160`, the work at `scratch + 256` with size `scratch.size − 256`, then per
level with `t` index bits left (label 31):
- `t` = 0: end of the pass;
- `mixin` ≠ 0: the turn takes bit `t − 1`; right: `SSZ_PATH_INTO_MIXIN` when bits
  remain, else the node is the data root (`ssz_progressive_root(level, (0, 0))` when
  `depth` is 64, else `ssz_subtree_root(level, (0, depth))`) and the pass ends;
  left: the node is the length word (u64 `length`, 24 zero bytes; `mixin` 1) or
  `ssz_active_fields_word(level.a)` (`mixin` 2), and the data below takes the other
  `t − 1` bits;
- `depth` is 64 (label 59 on): `lo` := 0, `d` := 0; per turn (label 60): no bits left
  ends the pass; `lo ≥ count` is `SSZ_PATH_PAST_SPINE`; the turn takes the next bit:
  left: the node is `ssz_progressive_root(level, (lo + 2^d, d + 2))` and the tree of
  depth `d` from leaf `lo` follows (label 37); right: the node is
  `ssz_subtree_root(level, (lo, d))`, then `lo` += 2^d, `d` += 2;
- down the tree of depth `T` from leaf `base` (label 36; `base` 0 and `T` the depth for
  a bounded level, `lo` and `d` on a spine): while `step < t` and `step < T`: `step` += 1,
  `q` := 2 × `q` + bit `t − step`; the node is `ssz_subtree_root(level, (base + ((q xor 1)
  << (T − step)), T − step))`;
- after the tree (label 38): `t ≤ T` ends the pass; else the path goes into leaf
  `base + q`: packed level `SSZ_PATH_INTO_PACKED`, `base + q ≥ count`
  `SSZ_PATH_INTO_GAP`, else `ssz_child_level(level, base + q)` into `work + 8`; a status
  other than `SSZ_OK` (a layout position with no field) is returned; the child work
  is at `work + 104` with size `work.size − 104`, and the next level takes the other
  `t − T` bits.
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

/-- Label 36: the turns down the tree of depth `treeDepth` from leaf `base`. `sib lo depth`
is the `ssz_subtree_root` result for the range. Returns `q` and the nodes written so far. -/
def treeLoop (sib : Nat → Nat → ByteArray) (base index bitsLeft treeDepth : Nat) (step q : Nat)
    (acc : List ByteArray) : Nat × List ByteArray :=
  if step < bitsLeft ∧ step < treeDepth then
    let q' := 2 * q + idxBit index (bitsLeft - (step + 1))
    treeLoop sib base index bitsLeft treeDepth (step + 1) q'
      (acc ++ [sib (base + ((q' ^^^ 1) <<< (treeDepth - (step + 1)))) (treeDepth - (step + 1))])
  else (q, acc)
termination_by treeDepth - step

/-- Label 36 in pass 0: the turns down the tree of depth `treeDepth`, `q` only. -/
def qLoop (index bitsLeft treeDepth : Nat) (step q : Nat) : Nat :=
  if step < bitsLeft ∧ step < treeDepth then
    qLoop index bitsLeft treeDepth (step + 1) (2 * q + idxBit index (bitsLeft - (step + 1)))
  else q
termination_by treeDepth - step

mutual

/-- Labels 31 to 38 and 59 to 63: the nodes of one pass from level `L` with `t` index bits
left, in the order written, or the refusal. -/
def proofLevels (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat (List ByteArray)
  | fuel, L, index, t =>
    if t = 0 then .ok []
    else if L.mixin ≠ mixinNone then
      if idxBit index (t - 1) = 1 then
        if t - 1 ≠ 0 then .error Status.PATH_INTO_MIXIN
        else .ok [dataRoot D m (valueFuel D) L]
      else (proofData D m fuel L index (t - 1)).map (walkMixinWord D L :: ·)
    else proofData D m fuel L index t
termination_by fuel => (fuel, 3, 0)

/-- Labels 35 and 59: the data tree of a level, its spine when its depth is 64. -/
def proofData (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat (List ByteArray)
  | fuel, L, index, t =>
    if L.depth = depthSpine then proofSpine D m fuel L index t 0 0
    else proofTree D m fuel L index t 0 L.depth
termination_by fuel => (fuel, 2, 0)

/-- Labels 60 to 63: the turns on the spine of `L`, `lo` and `d` naming the spine level,
with `t` bits left. -/
def proofSpine (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → Nat → Except Nat (List ByteArray)
  | _, _, _, 0, _, _ => .ok []
  | fuel, L, index, t + 1, lo, d =>
    if L.count ≤ lo then .error Status.PATH_PAST_SPINE
    else if idxBit index t = 1 then
      (proofSpine D m fuel L index t (lo + 2 ^ d) (d + 2)).map (subtreeRoot D m (valueFuel D) L lo d :: ·)
    else
      (proofTree D m fuel L index t lo d).map
        (proofSpineRoot D m L (lo + 2 ^ d) (d + 2) :: ·)
termination_by fuel _ _ t _ _ => (fuel, 1, t)

/-- Labels 36 to 38: the turns down the tree of depth `T` from leaf `base`, with `t` bits left. -/
def proofTree (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → Nat → Except Nat (List ByteArray)
  | fuel, L, index, t, base, T =>
    let r := treeLoop (subtreeRoot D m (valueFuel D) L) base index t T 0 0 []
    if t ≤ T then .ok r.2
    else match fuel with
      | 0 => .error noCode
      | f + 1 =>
        if L.mode = modePacked then .error Status.PATH_INTO_PACKED
        else if L.count ≤ base + r.1 then .error Status.PATH_INTO_GAP
        else if childGap D L (base + r.1) then .error Status.PATH_INTO_GAP
        else (proofLevels D m f (childLevelWalk D m L (base + r.1)).1 index (t - T)).map (r.2 ++ ·)
termination_by fuel _ _ _ _ _ => (fuel, 0, 0)

end

mutual

/-- Pass 0 (labels 31 to 38 and 59 to 63 with `pass` = 0): the same tests in the same order
as `proofLevels`, with no `ssz_subtree_root` call and no write to `branch`. -/
def checkLevels (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat Unit
  | fuel, L, index, t =>
    if t = 0 then .ok ()
    else if L.mixin ≠ mixinNone then
      if idxBit index (t - 1) = 1 then
        if t - 1 ≠ 0 then .error Status.PATH_INTO_MIXIN else .ok ()
      else checkData D m fuel L index (t - 1)
    else checkData D m fuel L index t
termination_by fuel => (fuel, 3, 0)

def checkData (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat Unit
  | fuel, L, index, t =>
    if L.depth = depthSpine then checkSpine D m fuel L index t 0 0
    else checkTree D m fuel L index t 0 L.depth
termination_by fuel => (fuel, 2, 0)

def checkSpine (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → Nat → Except Nat Unit
  | _, _, _, 0, _, _ => .ok ()
  | fuel, L, index, t + 1, lo, d =>
    if L.count ≤ lo then .error Status.PATH_PAST_SPINE
    else if idxBit index t = 1 then checkSpine D m fuel L index t (lo + 2 ^ d) (d + 2)
    else checkTree D m fuel L index t lo d
termination_by fuel _ _ t _ _ => (fuel, 1, t)

def checkTree (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → Nat → Except Nat Unit
  | fuel, L, index, t, base, T =>
    let q := qLoop index t T 0 0
    if t ≤ T then .ok ()
    else match fuel with
      | 0 => .error noCode
      | f + 1 =>
        if L.mode = modePacked then .error Status.PATH_INTO_PACKED
        else if L.count ≤ base + q then .error Status.PATH_INTO_GAP
        else if childGap D L (base + q) then .error Status.PATH_INTO_GAP
        else checkLevels D m f (childLevelWalk D m L (base + q)).1 index (t - T)
termination_by fuel _ _ _ _ _ => (fuel, 0, 0)

end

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
