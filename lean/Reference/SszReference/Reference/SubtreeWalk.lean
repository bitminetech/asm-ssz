import SszReference.Reference.Merkle

/-!
Loop-level reference of `ssz_subtree_root(ctx, level, range, work, out)`, the frontier
loop of the assembly (asm/core/arm64/ssz.s; the x86-64 and RISC-V files run the same
loops).

Work area, from `work`: the size (8 bytes), the frontier of `depth + 1` nodes of 32
bytes, the node `h` (32 bytes), then the leaf work. The leaf work's size field is
written only when the level is not packed: `size − (8 + 32 × (depth + 2))`.

Order, as the assembly runs it:
1. `lo ≥ count`: `out` := the zero root of `depth` from the zero table;
2. `m` := `count − lo`, capped at 2^`depth` when `depth < 64`;
3. for leaf `k` from 0 to `m − 1` (label 20): `ssz_level_leaf(level, lo + k)` into `h`;
   then for `j` from 0 while bit `j` of `k` is 1 (label 21):
   `h` := `ssz_hash_pair(frontier[j], h)`; then `frontier[j]` := `h`;
4. closing (label 41), `pending` := 0, for `j` from 0 to `depth − 1`:
   - bit `j` of `m` is 1: `h` := `ssz_hash_pair(frontier[j], zero[j])` when not pending,
     else `ssz_hash_pair(frontier[j], h)`; `pending` := 1;
   - bit `j` of `m` is 0 and pending: `h` := `ssz_hash_pair(h, zero[j])`;
5. `out` := `h` when pending, else `frontier[depth]`.

`ssz_level_leaf` always returns `SSZ_OK` and the assembly does not test its status;
`ssz_subtree_root` returns `SSZ_OK`.

The leaf function and the initial frontier and `h` are parameters: the leaves are
`ssz_level_leaf` results, and the initial work bytes do not change the result
(lean/Proofs/SszProofs/Reference/SubtreeWalk.lean, `subtreeWalk_eq`).
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- The frontier nodes, by slot number. -/
abbrev Frontier := Nat → ByteArray

/-- `frontier[j]` := `x`. -/
def setSlot (F : Frontier) (j : Nat) (x : ByteArray) : Frontier := fun i => if i = j then x else F i

/-- Label 21: while bit `j` of `k` is 1, `h` := `hash_pair(frontier[j], h)` and `j` += 1.
Returns the final `j` and `h`. -/
def mergeRun (F : Frontier) (k : Nat) (j : Nat) (h : ByteArray) : Nat × ByteArray :=
  if hb : k.testBit j then mergeRun F k (j + 1) (hashPair (F j) h) else (j, h)
termination_by k + 1 - 2 ^ j
decreasing_by
  have := Nat.ge_two_pow_of_testBit hb
  rw [Nat.pow_succ]
  have : 0 < 2 ^ j := Nat.two_pow_pos j
  omega

/-- One turn of label 20: leaf `lo + k` into `h`, merge, store `h` at the final `j`. -/
def leafTurn (leaf : Nat → ByteArray) (lo k : Nat) (F : Frontier) : Frontier × ByteArray :=
  let r := mergeRun F k 0 (leaf (lo + k))
  (setSlot F r.1 r.2, r.2)

/-- Label 20: the leaf turns for `k` from `k` to `m − 1`. -/
def leafLoop (leaf : Nat → ByteArray) (lo m : Nat) (k : Nat) (F : Frontier) (h : ByteArray) :
    Frontier × ByteArray :=
  if k < m then
    let r := leafTurn leaf lo k F
    leafLoop leaf lo m (k + 1) r.1 r.2
  else (F, h)
termination_by m - k

/-- Label 41: the closing loop for `j` from `j` to `depth − 1`. Returns `pending` and `h`. -/
def closeRun (F : Frontier) (m depth : Nat) (j : Nat) (pending : Bool) (h : ByteArray) : Bool × ByteArray :=
  if j < depth then
    if m.testBit j then
      if pending then closeRun F m depth (j + 1) true (hashPair (F j) h)
      else closeRun F m depth (j + 1) true (hashPair (F j) (zeroSubtree j))
    else if pending then closeRun F m depth (j + 1) true (hashPair h (zeroSubtree j))
    else closeRun F m depth (j + 1) false h
  else (pending, h)
termination_by depth - j

/-- Step 2: the leaves with data, `count − lo`, capped at 2^`depth` when `depth < 64`. -/
def subtreeLeaves (count lo depth : Nat) : Nat :=
  if depth < 64 then min (count - lo) (2 ^ depth) else count - lo

/-- Loop-level reference of `ssz_subtree_root` over leaves `leaf`, with the frontier
`F0` and node `h0` that the work area holds at entry. -/
def subtreeWalk (leaf : Nat → ByteArray) (count lo depth : Nat) (F0 : Frontier) (h0 : ByteArray) : ByteArray :=
  if count ≤ lo then zeroSubtree depth
  else
    let m := subtreeLeaves count lo depth
    let r := leafLoop leaf lo m 0 F0 h0
    let c := closeRun r.1 m depth 0 false r.2
    if c.1 then c.2 else r.1 depth

/-! ## The work area -/

/-- The bytes `ssz_subtree_root` keeps for itself: size, frontier and `h`. -/
def subtreeOwnBytes (depth : Nat) : Nat := 8 + 32 * (depth + 2)

/-- `frontier[j]`. -/
def subtreeSlotAt (work j : Nat) : Nat := work + 8 + 32 * j

/-- The node `h`. -/
def subtreeNodeAt (work depth : Nat) : Nat := work + 8 + 32 * (depth + 1)

/-- The leaf work: after `h`. -/
def subtreeLeafWorkAt (work depth : Nat) : Nat := subtreeNodeAt work depth + 32

/-- The leaf work's size field, as the assembly writes it: the work size less the
bytes before the leaf work. -/
def subtreeLeafWorkSize (size work depth : Nat) : Nat := size - (subtreeLeafWorkAt work depth - work)

end Ssz.Reference
