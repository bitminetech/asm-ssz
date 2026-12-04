import SszReference.Reference.DecodeValue
import SszReference.Reference.GindexWalk
import SszReference.Contract.L2

/-!
Contract of `ssz_decode_value(ctx, node, slot, cursor)` (serialization.md).

Role L0. On a refusal the state argument `cursor` is as it was (Spec.state).
The caller gives room for every part the value adds (entry condition), so no
`BUFFER_TOO_SMALL` path exists. Refusal codes are those of the v0.1.0
reference `V010.deser`.
-/
namespace Ssz.Contract.DecodeValue

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

structure Args where
  ctx : Nat
  node : Nat
  slot : Nat
  cursor : Nat
  /-- Ghost: the descriptor the L2 caller filled `ctx` from. -/
  desc : Nat
  /-- Ghost: when `ctx.write` is 1, the bytes the caller gives from `cursor.next` for
  `SSZ_FORM_PLACE`, or from `slot.p` for the other forms. -/
  room : Nat
  deriving Repr

def D (m : Memory) (a : Args) : Descriptor := descriptorAt m a.desc
def nodeIndex (m : Memory) (a : Args) : Nat := (D m a).nodeIndex a.node
def slotRef (m : Memory) (a : Args) : SlotRef := slotAt m a.slot
def scope (m : Memory) (a : Args) : Nat := slotScope m a.slot
def pos (m : Memory) (a : Args) : Nat := cursorPos m a.cursor
def next (m : Memory) (a : Args) : Nat := cursorNext m a.cursor
def endAddr (m : Memory) (a : Args) : Nat := ctxEnd m a.ctx
def writes (m : Memory) (a : Args) : Bool := ctxWrite m a.ctx = 1

/-- The reference at entry. -/
@[irreducible] def reference (m : Memory) (a : Args) : Except Nat Decoded :=
  decodeValue (D m a) m (nodeIndex m a) (slotRef m a) (scope m a) (pos m a) (next m a) (endAddr m a)

/-- In-place storage of a `SSZ_FORM_PLACE` slot. -/
def inPlace (m : Memory) (a : Args) : Nat :=
  let n := ((D m a).node? (nodeIndex m a)).getD default
  if n.sszSize ≠ 0 then n.memSize else 16

/-- The bytes the call may write in the value when `ctx.write` is 1. -/
def valueRegion (m : Memory) (a : Args) (p : Address) : Prop :=
  if (slotRef m a).form = formPlace then
    Within (slotRef m a).p (inPlace m a) p ∨ Within (next m a) a.room p
  else Within (slotRef m a).p a.room p

/-- The node of the call (the default record when `node` is not a node). -/
def nodeOf (m : Memory) (a : Args) : TypeNode := ((D m a).node? (nodeIndex m a)).getD default

/-- Entry part: when `ctx.write` is 1, the value region fits, lies apart from every input and
from `cursor`, and holds every byte the reference writes. Irreducible: it mentions
`reference`; `writeRegion_iff` unfolds it. -/
@[irreducible] def WriteRegion (m : Memory) (a : Args) : Prop :=
  writes m a = true →
    (if (slotRef m a).form = formPlace then Fits (slotRef m a).p (inPlace m a) ∧ Fits (next m a) a.room
      else Fits (slotRef m a).p a.room) ∧
    (∀ p : Address, valueRegion m a p →
      ¬Within a.cursor 16 p ∧ ¬Within a.slot 32 p ∧
      ¬Within (pos m a) (endAddr m a - pos m a) p ∧ ¬sharedReads m a.ctx a.desc p) ∧
    ∀ r, reference m a = .ok r →
      ∀ w ∈ r.writes, ∀ k, k < w.2.size → valueRegion m a (addr (w.1 + k))

/-- Entry part: when `ctx.write` is 1, the reference accepts, and `cursor.next` after the
call is below 2^64 and within the room. Irreducible: it mentions `reference`;
`writeOk_iff` unfolds it. -/
@[irreducible] def WriteOk (m : Memory) (a : Args) : Prop :=
  writes m a = true → ∃ r, reference m a = .ok r ∧ r.next < 2 ^ 64 ∧
    (if (slotRef m a).form = formPlace then r.next ≤ next m a + a.room else r.next ≤ (slotRef m a).p + a.room)

/-- Entry part: when `ctx.write` is 0 and the type is variable size, the value start
(`cursor.next` in place, else `slot.p`) plus `24 + 32 × (ctx.end − cursor.pos)` is below
2^62, so the size of an accepted value is a u64. Irreducible: its numbers come from
memory; `measureOk_iff` unfolds it. -/
@[irreducible] def MeasureOk (m : Memory) (a : Args) : Prop :=
  writes m a = false → (nodeOf m a).sszSize = 0 →
    (if (slotRef m a).form = formPlace then next m a else (slotRef m a).p) + 24 +
      32 * (endAddr m a - pos m a) < 2 ^ 62

/-- Entry part: when `ctx.write` is 1, the addresses where the call or its children store
8-byte words are multiples of 8: `slot.p` for a value not in place (its size header and,
at `slot.p + 8`, its `PartRef`), and for a variable-size value in place its `PartRef` at
`slot.p` and the room at `cursor.next` (where its parts and nested values start).
Irreducible: its numbers come from memory; `writeAligned_iff` unfolds it. -/
@[irreducible] def WriteAligned (m : Memory) (a : Args) : Prop :=
  writes m a = true →
    ((slotRef m a).form ≠ formPlace → (slotRef m a).p % 8 = 0) ∧
    ((slotRef m a).form = formPlace → (nodeOf m a).sszSize = 0 → (slotRef m a).p % 8 = 0 ∧ next m a % 8 = 0)

theorem writeRegion_iff (m : Memory) (a : Args) : WriteRegion m a ↔
    (writes m a = true →
      (if (slotRef m a).form = formPlace then Fits (slotRef m a).p (inPlace m a) ∧ Fits (next m a) a.room
        else Fits (slotRef m a).p a.room) ∧
      (∀ p : Address, valueRegion m a p →
        ¬Within a.cursor 16 p ∧ ¬Within a.slot 32 p ∧
        ¬Within (pos m a) (endAddr m a - pos m a) p ∧ ¬sharedReads m a.ctx a.desc p) ∧
      ∀ r, reference m a = .ok r →
        ∀ w ∈ r.writes, ∀ k, k < w.2.size → valueRegion m a (addr (w.1 + k))) := by
  unfold WriteRegion; exact Iff.rfl

theorem writeOk_iff (m : Memory) (a : Args) : WriteOk m a ↔
    (writes m a = true → ∃ r, reference m a = .ok r ∧ r.next < 2 ^ 64 ∧
      (if (slotRef m a).form = formPlace then r.next ≤ next m a + a.room
        else r.next ≤ (slotRef m a).p + a.room)) := by
  unfold WriteOk; exact Iff.rfl

theorem measureOk_iff (m : Memory) (a : Args) : MeasureOk m a ↔
    (writes m a = false → (nodeOf m a).sszSize = 0 →
      (if (slotRef m a).form = formPlace then next m a else (slotRef m a).p) + 24 +
        32 * (endAddr m a - pos m a) < 2 ^ 62) := by
  unfold MeasureOk; exact Iff.rfl

theorem writeAligned_iff (m : Memory) (a : Args) : WriteAligned m a ↔
    (writes m a = true →
      ((slotRef m a).form ≠ formPlace → (slotRef m a).p % 8 = 0) ∧
      ((slotRef m a).form = formPlace → (nodeOf m a).sszSize = 0 →
        (slotRef m a).p % 8 = 0 ∧ next m a % 8 = 0)) := by
  unfold WriteAligned; exact Iff.rfl

/-- Caller must.
- `ctx` is a `Ctx` filled from the valid descriptor at `desc`, with `ctx.end` the end
  of the whole encoding, and the encoding bytes `[cursor.pos, ctx.end)` within memory.
- `node` is a `TypeNode` of that descriptor.
- `slot` names its value: `SSZ_FORM_PLACE`, or `SSZ_FORM_NESTED` or `SSZ_FORM_TOP`
  for a variable-size type.
- `cursor` is a 16-byte `Cursor` apart from every input; an empty encoding
  (`ctx.end = cursor.pos`) has no byte to be apart from.
- For a value in place of a variable-size type, its `PartRef` lies below the room at
  `cursor.next`: `slot.p + 16 ≤ cursor.next`, as every caller places it (a field's
  `PartRef` is in the fixed part, the parts follow it).
- When `ctx.write` is 1, the value region lies within memory, apart from every input
  and from `cursor`, and holds every part the value adds (`WriteRegion`).
- The node's type holds no `ByteVector` or `BitVector` of length 0: its EthLib type
  is well formed (`DescriptorValid` gives the rest of `wellFormed` for every node).
- When `ctx.write` is 1, the reference accepts, and `cursor.next` after the call is below
  2^64 and within the room (`cursor.next + room` in place, `slot.p + room` otherwise)
  (`WriteOk`). `ssz_deserialize` runs the measure pass first and gives the measured room.
- When `ctx.write` is 0, for a variable-size type its value start (`cursor.next` in place,
  else `slot.p`) plus `24 + 32 × (ctx.end − cursor.pos)` is below 2^62 (`MeasureOk`).
- The type of `node` has at most 12 levels of nested types (the builder's `levels`;
  serialization.md, Type `TypeDescriptor`).
- When `ctx.write` is 1, a variable-size value starts at a multiple of 8: `slot.p` for
  `SSZ_FORM_NESTED` or `SSZ_FORM_TOP`, and in place its `PartRef` at `slot.p` and the room
  at `cursor.next` (`WriteAligned`).
- For a value in place of a variable-size type, the base of its offset lies at or below its
  `PartRef`: `slot.b ≤ slot.p` (serialization.md, Type `Slot`: the `PartRef` is in-place
  storage inside the value at `b`), so `slot.b ≤ cursor.next`.

Environment (docs/models, Assumptions; the OS establishes it, the L2 entries pass it
down): no user address reaches 2^56, so
- the encoding ends at or below address 2^56: `ctx.end ≤ 2^56`;
- the descriptor ends below address 2^64: `desc + size < 2^64`.

The four named parts are irreducible: a term whose type `whnf` reaches one of them stops
there, instead of unfolding `reference` or the descriptor readers. -/
def entry (m : Memory) (a : Args) : Prop :=
  let n := ((D m a).node? (nodeIndex m a)).getD default
  Context m a.ctx a.desc ∧ (D m a).IsNodeAddr a.node ∧
  a.slot % 8 = 0 ∧ Fits a.slot 32 ∧ a.cursor % 8 = 0 ∧ Fits a.cursor 16 ∧
  pos m a ≤ endAddr m a ∧ Fits (pos m a) (endAddr m a - pos m a) ∧
  ((slotRef m a).form = formPlace ∨
    (n.sszSize = 0 ∧ ((slotRef m a).form = formNested ∨ (slotRef m a).form = formTop))) ∧
  ApartFromShared m a.ctx a.desc a.cursor 16 ∧ Apart a.cursor 16 a.slot 32 ∧
  (endAddr m a - pos m a = 0 ∨ Apart a.cursor 16 (pos m a) (endAddr m a - pos m a)) ∧
  ((slotRef m a).form = formPlace → n.sszSize = 0 → (slotRef m a).p + 16 ≤ next m a) ∧
  WriteRegion m a ∧
  (∃ d, (D m a).descOf (nodeIndex m a) = some d ∧ d.wellFormed = .ok ()) ∧
  endAddr m a ≤ 2 ^ 56 ∧
  WriteOk m a ∧ MeasureOk m a ∧
  ((Builder.info (D m a) (D m a).fuel (nodeIndex m a)).map (·.levels)).getD 0 ≤ Builder.maxLevels ∧
  WriteAligned m a ∧
  ((slotRef m a).form = formPlace → (nodeOf m a).sszSize = 0 → (slotRef m a).b ≤ (slotRef m a).p) ∧
  a.desc + (D m a).size < 2 ^ 64

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  sharedReads m a.ctx a.desc p ∨ Within a.slot 32 p ∨ Within a.cursor 16 p ∨
    Within (pos m a) (endAddr m a - pos m a) p

/-- Write footprint: `cursor`, and the value region when `ctx.write` is 1. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.cursor 16 p ∨ (writes m a = true ∧ valueRegion m a p)

def state (_ : Memory) (a : Args) (p : Address) : Prop := Within a.cursor 16 p

/-- Reference result: on acceptance status 0, `cursor.pos` and `cursor.next` as the
reference moves them, and when `ctx.write` is 1 every written byte of each image;
on a refusal its v0.1.0 status, with `cursor` as it was (rollback). -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match reference m a with
  | .ok r =>
    status = Status.OK ∧ HoldsU64 m' a.cursor r.pos ∧ HoldsU64 m' (a.cursor + 8) r.next ∧
      (writes m a = true → ∀ w ∈ r.writes, HoldsWritten m' w.1 w.2)
  | .error c => status = c

/-- The frame of `ssz_decode_value` (x86-64: return address included). -/
def dvFrame : Isa → Nat
  | .x86_64 => 176
  | .arm64 => 192
  | .riscv64 => 192

/-- 1 for a variable-size container in place (label 30 calls the same node again as a
nested value), else 0. -/
def extra (D : Descriptor) (i : Nat) (s : SlotRef) : Nat :=
  if s.form = formPlace ∧ (nodeRec D i).sszSize = 0 ∧ (nodeRec D i).kind = kindContainer then 1 else 0

/-- The frames of a call whose type has `l` levels of nested types: at most two calls for
each level below the first, at least one, plus `e`. -/
def frames (l e : Nat) : Nat := max (2 * l - 2) 1 + e

/-- The levels of nested types of the call's node (the builder's `levels`). -/
def levels (m : Memory) (a : Args) : Nat :=
  ((Builder.info (D m a) (D m a).fuel (nodeIndex m a)).map (·.levels)).getD 0

/-- Stack of `ssz_decode_value`, callees included (serialization.md, `ssz_decode_value`
Limits): its own frame times the frames of the call. -/
def decodeStack (isa : Isa) (m : Memory) (a : Args) : Nat :=
  frames (levels m a) (extra (D m a) (nodeIndex m a) (slotRef m a)) * dvFrame isa

def spec : Spec Args where
  name := "ssz_decode_value"
  entry := entry
  readable := readable
  writable := writable
  state := state
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["ssz_decode_value"]
  stackBound isa m a := decodeStack isa m a

theorem reference_error_ne (m : Memory) (a : Args) (c : Nat) (h : reference m a = .error c) :
    c ≠ Status.BUFFER_TOO_SMALL := by
  unfold reference decodeValue at h
  split at h
  · split at h
    · rename_i f hf
      simp only [Except.error.injEq] at h
      subst h
      exact V010.deser_error_ne _ _ _ _ _ hf
    · split at h
      · split at h
        · split at h <;> simp only [reduceCtorEq, Except.error.injEq] at h
          rw [← h]; decide
        · split at h
          · split at h <;> simp only [reduceCtorEq, Except.error.injEq] at h
            rw [← h]; decide
          · split at h <;> simp only [reduceCtorEq, Except.error.injEq] at h
            rw [← h]; decide
      · split at h <;> simp only [reduceCtorEq, Except.error.injEq] at h
        rw [← h]; decide
  · simp only [Except.error.injEq] at h
    rw [← h]; decide

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  have h' : result m a s m' := h
  unfold result at h'
  cases hr : reference m a with
  | ok r => rw [hr] at h'; rw [h'.1]; decide
  | error c => rw [hr] at h'; rw [h']; exact reference_error_ne m a c hr

end Ssz.Contract.DecodeValue
