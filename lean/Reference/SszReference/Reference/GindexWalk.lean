import SszReference.Layout.Descriptor
import SszReference.Layout.Buffers
import SszReference.Layout.Status
import SszReference.Progressive.Gindex
import SszReference.Reference.GetGeneralizedIndex

/-!
Node-walk reference of `ssz_get_generalized_index`, one step per loop turn of the
assembly (asm/core/arm64/ssz.s, `ssz_get_generalized_index`), over the descriptor's
record view. Every number is a u64 register value; shifts and products wrap at
2^64 as the registers do, and the `over` flag records a lost top bit.

`GindexWalk.lean` in lean/Proofs/SszProofs/Reference proves that `gindexWalk` on a
valid descriptor equals `Reference.getGeneralizedIndex` on its EthLib type.

Order of one turn, as the assembly checks it:
1. inside a byte or bit leaf (`packed`), or the type is basic (kind at most
   `Boolean`): `NO_PARTS`;
2. step `SSZ_STEP_LENGTH`: a list kind (`ByteList`, `BitList`, `List`) takes the
   right child (index × 2 + 1) and must be the last step (`NO_PARTS_MIXIN`);
   any other kind refuses with `NO_MIXIN`;
2b. step `SSZ_STEP_ACTIVE_FIELDS` (2^64 − 2): a container with `chunks` =
   `SSZ_CHUNKS_SPINE` takes the right child, as the length does; any other node
   refuses with `NO_MIXIN`;
3. container: position at or past `length` is `NO_SUCH_FIELD`; the leaf is the
   position (a progressive container: `flags >> 8` of the field record) and the
   next type is the field's node;
4. other kinds: position at or past `length` is `NO_SUCH_POSITION`, except on a node
   with `chunks` = `SSZ_CHUNKS_SPINE`, which has no position limit; bytes: leaf
   position / 32, bits: position / 256, both end in a packed leaf; vector or list:
   leaf position × element size / 32, the element size being `ssz_size` for a basic
   element and 32 otherwise; the next type is the element;
5. a node with `chunks` = `SSZ_CHUNKS_SPINE` places the leaf on its spine (label 65):
   when the flag `over` is set nothing changes; when the bit length of the index plus
   the bits the spine adds (`spineAdded`) is above 64 the flag is set and the index
   stays; else the index becomes `spineIndex index leaf` (the mixin bit, `k` one bits,
   a zero bit, the `d` low bits of the remainder);
6. any other node: a list kind first shifts the index left by 1 (data left of the
   length); the tree depth is the bit length of chunks − 1 (0 for 0 or 1 chunks); when
   it is not 0 the index shifts left by the depth and the leaf is or-ed in.
After the last step, a lost top bit gives `GINDEX_TOO_LARGE`, else the index.
-/
namespace Ssz.Reference

open Ssz.Layout

/-- `TypeNode` number `i` as the assembly reads it: at `ctx.nodes + 72 i`. -/
def nodeRec (D : Descriptor) (i : Nat) : TypeNode := nodeAt D.mem (D.nodeAddr i)

/-- `TypeField` number `k` as the assembly reads it. -/
def fieldRec (D : Descriptor) (k : Nat) : TypeField := fieldAt D.mem (D.fieldAddr k)

/-- 64 − clz(chunks − 1), with chunks − 1 taken as 0 when chunks is 0. -/
def treeDepth (chunks : Nat) : Nat :=
  if chunks - 1 = 0 then 0 else Nat.log2 (chunks - 1) + 1

/-- The loop registers: the current node number, the index, the packed flag (x3) and
the overflow flag (x1). -/
structure GState where
  node : Nat
  index : Nat
  packed : Bool
  over : Bool
  deriving DecidableEq, Repr

/-- What one turn does: go on, end the walk (the length step), or refuse. -/
inductive GOut where
  | next (s : GState)
  | stop (s : GState)
  | fail (code : Nat)
  deriving DecidableEq, Repr

def isListKind (k : Nat) : Bool := k == kindByteList || k == kindBitList || k == kindList

/-- The leaf, next node and packed flag of a position step, or the refusal. A progressive
container (`chunks` = `SSZ_CHUNKS_SPINE`) takes the layout position of the field as the
leaf; any other node with that `chunks` has no position limit. -/
def gindexLeaf (D : Descriptor) (st : GState) (n : TypeNode) (step : Nat) : Except Nat (Nat × Nat × Bool) :=
  if n.kind = kindContainer then
    if n.length ≤ step then .error Status.NO_SUCH_FIELD
    else
      let f := fieldRec D (n.element + step)
      .ok (if n.chunks = chunksSpine then f.flags >>> fieldPositionShift else step, f.node, false)
  else if n.chunks ≠ chunksSpine ∧ n.length ≤ step then .error Status.NO_SUCH_POSITION
  else if n.kind = kindByteVector ∨ n.kind = kindByteList then .ok (step / 32, st.node, true)
  else if n.kind = kindBitVector ∨ n.kind = kindBitList then .ok (step / 256, st.node, true)
  else
    let e := nodeRec D n.element
    let size := if e.kind ≤ kindBoolean then e.sszSize else 32
    .ok (step * size / 32 % 2 ^ 64, n.element, false)

/-- Label 65: the turn that puts leaf `leaf` of a progressive node on its spine. -/
def spineTurn (st : GState) (leaf next : Nat) (packed : Bool) : GState :=
  if st.over then ⟨next, st.index, packed, true⟩
  else if Nat.log2 st.index + 1 + spineAdded leaf ≤ 64 then
    ⟨next, spineIndex st.index leaf, packed, false⟩
  else ⟨next, st.index, packed, true⟩

/-- One loop turn. `last` says that this step is the path's last. -/
def gindexStep (D : Descriptor) (st : GState) (step : Nat) (last : Bool) : GOut :=
  if st.packed then .fail Status.NO_PARTS
  else
    let n := nodeRec D st.node
    if n.kind ≤ kindBoolean then .fail Status.NO_PARTS
    else if step = stepLength then
      if isListKind n.kind then
        if !last then .fail Status.NO_PARTS_MIXIN
        else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) }
      else .fail Status.NO_MIXIN
    else if step = stepActiveFields then
      if n.kind = kindContainer ∧ n.chunks = chunksSpine then
        if !last then .fail Status.NO_PARTS_MIXIN
        else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) }
      else .fail Status.NO_MIXIN
    else
      match gindexLeaf D st n step with
      | .error c => .fail c
      | .ok (leaf, next, packed) =>
        if n.chunks = chunksSpine then .next (spineTurn st leaf next packed) else
        let depth := treeDepth n.chunks
        let (i1, o1) :=
          if isListKind n.kind then (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))
          else (st.index, st.over)
        let (i2, o2) :=
          if depth = 0 then (i1, o1)
          else ((i1 <<< depth) % 2 ^ 64 ||| leaf, o1 || decide (i1 >>> (64 - depth) ≠ 0))
        .next ⟨next, i2, packed, o2⟩

/-- The loop over the steps. -/
def gindexRun (D : Descriptor) : GState → List Nat → Except Nat GState
  | st, [] => .ok st
  | st, step :: rest =>
    match gindexStep D st step rest.isEmpty with
    | .fail c => .error c
    | .stop st' => .ok st'
    | .next st' => gindexRun D st' rest

/-- The node walk of `ssz_get_generalized_index`: the index, or the status. -/
def gindexWalk (D : Descriptor) (steps : List Nat) : Except Nat Nat :=
  match gindexRun D ⟨D.root, 1, false, false⟩ steps with
  | .error c => .error c
  | .ok st => if st.over then .error Status.GINDEX_TOO_LARGE else .ok st.index

end Ssz.Reference
