import SszReference.Contract.L0
import SszReference.Reference.EncodeWalk

/-!
Contract of `ssz_encode_value(ctx, node, slot, cursor)` (serialization.md).

Role L0. Status `SSZ_OK`, or `SSZ_RANGE` when an offset of the encoding is 2^32 or
more; on a refusal the state argument `cursor` is as it was (`Spec.state`). The
caller must give the room for the encoding when `ctx.write` is 1 (entry condition),
so no `BUFFER_TOO_SMALL` path exists.
-/
namespace Ssz.Contract.EncodeValue

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

structure Args where
  ctx : Nat
  node : Nat
  slot : Nat
  cursor : Nat
  /-- Ghost: the descriptor the L2 caller filled `ctx` from. -/
  desc : Nat
  deriving Repr

def D (m : Memory) (a : Args) : Descriptor := descriptorAt m a.desc
def nodeIndex (m : Memory) (a : Args) : Nat := (D m a).nodeIndex a.node
def slotRef (m : Memory) (a : Args) : SlotRef := slotAt m a.slot
def out (m : Memory) (a : Args) : Nat := cursorOut m a.cursor
def writes (m : Memory) (a : Args) : Bool := ctxWrite m a.ctx = 1

/-- The bytes the call moves `cursor.out` past when it refuses no offset: the length of
the walk's bytes (`encodeWalk`), which is the encoding length when the reference accepts. -/
def encodedLength (m : Memory) (a : Args) : Nat :=
  (encodeWalk (D m a) m (nodeIndex m a) (slotRef m a)).size

/-- Caller must.
- `ctx` is a `Ctx` filled from the valid descriptor at `desc`.
- `node` is a `TypeNode` of that descriptor and `slot` holds a valid `Value` of it.
- `cursor` is a 16-byte `Cursor` apart from every input.
- When `ctx.write` is 1, the reference accepts: no offset of the encoding is 2^32 or
  more. `ssz_serialize` runs the measure pass first and writes only after it accepts.
- `cursor.out` plus the length of the walk's bytes is below 2^64.
- When `ctx.write` is 1, the encoding's bytes from `cursor.out` lie apart from every
  argument, the descriptor and the value.
- The type of `node` has at most 12 levels of nested types (the builder's `levels`;
  serialization.md, Type `TypeDescriptor`). -/
def entry (m : Memory) (a : Args) : Prop :=
  Context m a.ctx a.desc ∧ (D m a).IsNodeAddr a.node ∧
  a.slot % 8 = 0 ∧ Fits a.slot 32 ∧ SlotValid (D m a) m (nodeIndex m a) (slotRef m a) ∧
  a.cursor % 8 = 0 ∧ Fits a.cursor 16 ∧
  ApartFromShared m a.ctx a.desc a.cursor 16 ∧ Apart a.cursor 16 a.slot 32 ∧
  ApartFromValue (D m a) m (nodeIndex m a) (slotRef m a) a.cursor 16 ∧
  (writes m a = true → ∃ bytes, encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes) ∧
  out m a + encodedLength m a < 2 ^ 64 ∧
  (writes m a = true →
    ApartFromShared m a.ctx a.desc (out m a) (encodedLength m a) ∧
    Apart (out m a) (encodedLength m a) a.slot 32 ∧ Apart (out m a) (encodedLength m a) a.cursor 16 ∧
    ApartFromValue (D m a) m (nodeIndex m a) (slotRef m a) (out m a) (encodedLength m a)) ∧
  ((Builder.info (D m a) (D m a).fuel (nodeIndex m a)).map (·.levels)).getD 0 ≤ Builder.maxLevels

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  sharedReads m a.ctx a.desc p ∨ Within a.slot 32 p ∨ Within a.cursor 16 p ∨
    slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p

/-- Write footprint: `cursor.out`, and the encoding when `ctx.write` is 1. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.cursor 8 p ∨ (writes m a = true ∧ Within (out m a) (encodedLength m a) p)

def state (_ : Memory) (a : Args) (p : Address) : Prop := Within a.cursor 16 p

/-- Reference result: on acceptance status 0, `cursor.out` moved past the encoding, and
the encoding written from the old `cursor.out` when `ctx.write` is 1; on a refusal its
status (`RANGE`), with `cursor` as it was (rollback). -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match encodeValue (D m a) m (nodeIndex m a) (slotRef m a) with
  | .ok bytes =>
    status = Status.OK ∧ HoldsU64 m' a.cursor (out m a + bytes.size) ∧
      (writes m a = true → HoldsBytes m' (out m a) bytes)
  | .error c => status = c

/-- serialization.md, Limits: 144 bytes for each frame, one frame for each of at
most 12 levels of nested types. -/
def stack : Isa → Nat
  | _ => Builder.maxLevels * 144

def spec : Spec Args where
  name := "ssz_encode_value"
  entry := entry
  readable := readable
  writable := writable
  state := state
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["ssz_encode_value"]
  stackBound isa _ _ := stack isa

theorem reference_error_ne (m : Memory) (a : Args) (c : Nat)
    (h : encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .error c) : c ≠ Status.BUFFER_TOO_SMALL := by
  unfold encodeValue at h
  split at h
  · exact V010Encode.serialize_error_ne _ _ _ h
  · simp only [Except.error.injEq] at h; rw [← h]; decide

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  have h' : result m a s m' := h
  unfold result at h'
  cases hr : encodeValue (D m a) m (nodeIndex m a) (slotRef m a) with
  | ok bytes => rw [hr] at h'; rw [h'.1]; decide
  | error c => rw [hr] at h'; rw [h']; exact reference_error_ne m a c hr

end Ssz.Contract.EncodeValue
