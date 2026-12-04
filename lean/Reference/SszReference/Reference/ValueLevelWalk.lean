import SszReference.Reference.Merkle

/-!
Branch-level references of `ssz_value_level` and `ssz_child_level`, one definition
per labelled block of the assembly (asm/core/arm64/ssz.s; the x86-64 and RISC-V
files run the same blocks).

`ssz_value_level(ctx, node, slot, level)`:
1. prologue: `depth` := bit length of `chunks − 1` (0 for 0 or 1 chunks), then
   `mixin`, `length`, `c`, `walk_i`, `walk_v` := 0;
2. `form` not `SSZ_FORM_PLACE`: a container goes to label 40 (fields at `p`), any
   other kind to label 20 with the `PartRef` at `p + 8`, its offset from `p`;
3. `form` = `SSZ_FORM_PLACE`, `ssz_size` = 0: label 20 with the `PartRef` at `p`,
   its offset from `b`;
4. `form` = `SSZ_FORM_PLACE`, `ssz_size` ≠ 0: container to label 40, vector to
   label 30 (its `length` elements from `p`), any other kind to label 50 (`ssz_size`
   packed bytes at `p`);
5. label 20 (a part at `b + offset` with `count` entries): container to label 40;
   `ByteList` writes `length` := count, `mixin` := 1 and goes to label 50 with
   `count` bytes; `BitList` the same with ceil(count / 8) bytes; `List` writes
   `length` and `mixin` and goes to label 30; `Vector` goes to label 30;
6. label 30 (elements of node `e`): `ssz_size` = 0 is `SSZ_MODE_VARIABLE` with
   `walk_v` := start; kind at most `Boolean` is label 50 with count × `ssz_size`
   bytes; else `SSZ_MODE_FIXED` with `c` := `mem_size`;
7. label 40: when `depth` is `SSZ_DEPTH_SPINE` go to label 41 (a progressive container), else
   `SSZ_MODE_FIELDS`, `count` := `length`, `a` := the node;
   label 41: `SSZ_MODE_POSITIONS`, `count` := the position of the last field record + 1,
   `a` := the node, `mixin` := `SSZ_MIXIN_ACTIVE_FIELDS`;
8. label 50: `SSZ_MODE_PACKED`, `a` := the bytes, `b` := their length,
   `count` := ceil(length / 32).

`ssz_child_level(ctx, level, index, child)`:
- `SSZ_MODE_FIXED`: the slot (`b + index × c`, same, `SSZ_FORM_PLACE`) of node `a`;
- `SSZ_MODE_VARIABLE`: the walk restarts from (0, `b`) when `index < walk_i`, steps by
  size headers until it reaches `index` (`walkScan`), stores `walk_i` and `walk_v`,
  and gives the slot (`v`, `v`, `SSZ_FORM_NESTED`) of node `a`;
- `SSZ_MODE_POSITIONS`: the first field record of node `a`, in order, whose `flags >> 8` is
  `index` (`positionField`); no such record: `SSZ_PATH_INTO_GAP`, no child written and no
  `ssz_value_level` call; else the slot of that field as for `SSZ_MODE_FIELDS`;
- `SSZ_MODE_FIELDS`: field record `element + index` of node `a`; the slot
  (`b + mem_offset`, `b`, `SSZ_FORM_PLACE`) of the field's node;
then one call of `ssz_value_level` on the child.

Numbers here are natural numbers; the ISA proofs show that no register sum wraps.
lean/Proofs/SszProofs/Reference/ValueLevelWalk.lean proves `valueLevelWalk` equal to
`valueLevel` and `childLevelWalk` equal to `childLevel` on a valid descriptor.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- `64 − clz(x)` of a u64: the number of bits of `x`, 0 for 0. -/
def bitLength (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1

/-- The depth the prologue computes: `chunks − 1`, 0 when `chunks` is 0, then its bit length. -/
def levelDepth (chunks : Nat) : Nat := bitLength (chunks - 1)

/-- The `Level` after the prologue: `depth` written, `mixin`, `length`, `c`, `walk_i` and
`walk_v` zero. `mode`, `count`, `a` and `b` are written by every branch. -/
def vlPrologue (depth : Nat) : Level := ⟨0, 0, 0, 0, 0, depth, 0, 0, 0, 0⟩

/-- Label 50: `len` packed bytes at `addr`. -/
def vlPacked (L : Level) (addr len : Nat) : Level :=
  { L with mode := modePacked, a := addr, b := len, count := (len + 31) / 32 }

/-- Label 40: the container value at `addr` of the node at `nodeAddr` with `count` fields. -/
def vlFields (L : Level) (nodeAddr count addr : Nat) : Level :=
  { L with mode := modeFields, count := count, a := nodeAddr, b := addr }

/-- Label 41: the progressive container value at `addr` of the node at `nodeAddr`; `last` is the
layout position of its last field record. -/
def vlPositions (L : Level) (nodeAddr last addr : Nat) : Level :=
  { L with mode := modePositions, count := last + 1, a := nodeAddr, b := addr, mixin := mixinActiveFields }

/-- Label 40: the container value at `addr` of node `i`; depth 64 goes to label 41. -/
def vlContainer (D : Descriptor) (L : Level) (i addr : Nat) : Level :=
  let n := (D.node? i).getD default
  if L.depth = depthSpine then vlPositions L (D.nodeAddr i) (D.lastPosition n) addr
  else vlFields L (D.nodeAddr i) n.length addr

/-- Label 30: `count` elements of node `e` from `start`. -/
def vlElements (D : Descriptor) (L : Level) (e start count : Nat) : Level :=
  let en := (D.node? e).getD default
  if en.sszSize = 0 then
    -- label 35
    { L with mode := modeVariable, count := count, a := D.nodeAddr e, b := start, walkV := start }
  else if en.kind ≤ kindBoolean then vlPacked L start (count * en.sszSize)
  else
    -- label 32
    { L with mode := modeFixed, count := count, a := D.nodeAddr e, b := start, c := en.memSize }

/-- Label 20: the entries of variable-size node `i`, a part at `part` with `count` entries. -/
def vlPart (D : Descriptor) (L : Level) (i part count : Nat) : Level :=
  let n := (D.node? i).getD default
  if n.kind = kindContainer then vlContainer D L i part
  else if n.kind = kindByteList then vlPacked { L with length := count, mixin := 1 } part count
  else if n.kind = kindBitList then vlPacked { L with length := count, mixin := 1 } part ((count + 7) / 8)
  else if n.kind = kindList then vlElements D { L with length := count, mixin := 1 } n.element part count
  else vlElements D L n.element part count

/-- Branch-level reference of `ssz_value_level`. -/
def valueLevelWalk (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : Level :=
  let n := (D.node? i).getD default
  let L := vlPrologue (levelDepth n.chunks)
  if s.form ≠ formPlace then
    if n.kind = kindContainer then vlContainer D L i s.p
    else vlPart D L i (s.p + partOffset m (s.p + 8)) (partCount m (s.p + 8))
  else if n.sszSize = 0 then vlPart D L i (s.b + partOffset m s.p) (partCount m s.p)
  else if n.kind = kindContainer then vlContainer D L i s.p
  else if n.kind = kindVector then vlElements D L n.element s.p n.length
  else vlPacked L s.p n.sszSize

/-- The walk loop of `ssz_child_level` (label 3): while `i < target`, step `v` by the
size header at `v`. Returns the final `(i, v)`. -/
def walkScan (m : Memory) (target : Nat) (i v : Nat) : Nat × Nat :=
  if i < target then walkScan m target (i + 1) (v + u64At m v) else (i, v)
termination_by target - i

/-- Branch-level reference of `ssz_child_level`: the child `Level` and the walk fields
of `level` after the call. -/
def childLevelWalk (D : Descriptor) (m : Memory) (L : Level) (index : Nat) : Level × Nat × Nat :=
  if L.mode = modeFixed then
    let p := L.b + index * L.c
    (valueLevelWalk D m (D.nodeIndex L.a) ⟨p, p, formPlace⟩, L.walkI, L.walkV)
  else if L.mode = modeVariable then
    let start := if index < L.walkI then (0, L.b) else (L.walkI, L.walkV)
    let r := walkScan m index start.1 start.2
    (valueLevelWalk D m (D.nodeIndex L.a) ⟨r.2, r.2, formNested⟩, r.1, r.2)
  else if L.mode = modePositions then
    let n := (D.node? (D.nodeIndex L.a)).getD default
    match D.positionField n index with
    | some f => (valueLevelWalk D m f.node ⟨L.b + f.memOffset, L.b, formPlace⟩, L.walkI, L.walkV)
    | none => (emptyLevel, L.walkI, L.walkV)
  else
    let n := (D.node? (D.nodeIndex L.a)).getD default
    let f := (D.field? (n.element + index)).getD default
    (valueLevelWalk D m f.node ⟨L.b + f.memOffset, L.b, formPlace⟩, L.walkI, L.walkV)

end Ssz.Reference
