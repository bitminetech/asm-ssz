import SszReference.Contract.L2
import SszReference.Reference.Codec

/-!
Contract of `ssz_serialize(type, value, scratch, serialized)` (serialization.md).

Role L2. No state argument, so the rollback group holds trivially.
-/
namespace Ssz.Contract.Serialize

open Crypto.Baseline Ssz.Layout Ssz.Contract.L2

structure Args where
  type : Nat
  value : Nat
  scratch : Nat
  serialized : Nat
  deriving Repr

def outSize (m : Memory) (a : Args) : Nat := byteListSize m a.serialized

/-- Caller must.
- `type` is a valid `TypeDescriptor` and `value` a valid `Value` of its type (not checked).
- `serialized` and `scratch` have their `size` fields set to their buffer sizes.
- `serialized` and `scratch` are apart from each other and from the inputs.

Environment (docs/models, Assumptions; the OS establishes it): no user address reaches
2^56, so
- `serialized` ends below 2^64: `ssz_encode_value` asks its cursor end to be a u64;
- `type` ends below address 2^64;
- `value` ends at or below address 2^56, so 24 plus its encoding length is a u64. -/
def entry (m : Memory) (a : Args) : Prop :=
  TypedValue m a.type a.value ∧ ScratchBuffer m a.scratch ∧
  a.serialized % 8 = 0 ∧ 8 ≤ outSize m a ∧ a.serialized + outSize m a < 2 ^ 64 ∧
  Apart a.serialized (outSize m a) a.scratch (scratchSize m a.scratch) ∧
  ApartFromInputs m a.type a.value a.serialized (outSize m a) ∧
  ApartFromInputs m a.type a.value a.scratch (scratchSize m a.scratch) ∧
  a.type + (descriptorAt m a.type).size < 2 ^ 64 ∧
  a.value + valueExtent m a.type a.value ≤ 2 ^ 56

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.type p ∨ valueBytes m a.type a.value p ∨ Within a.scratch 8 p ∨
    Within a.serialized 8 p

/-- Write footprint: `serialized` and `scratch`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.serialized (outSize m a) p ∨ scratchBytes m a.scratch p

/-- The reference on the EthLib type and value at entry. -/
@[irreducible] def reference (m : Memory) (a : Args) : Except Nat ByteArray :=
  match typedValue m a.type a.value with
  | some (desc, v) => Reference.serialize desc v
  | none => .error Reference.noCode

/-- serialization.md, Limits: `serialized` of the size `ssz_serialize_size` gives, and
`scratch` of the `scratch` bytes of the root `TypeNode`. -/
def sufficient (m : Memory) (a : Args) : Prop :=
  scratchNeed m a.type ≤ scratchSize m a.scratch ∧
    ∀ bytes, reference m a = .ok bytes → 24 + bytes.size ≤ outSize m a

/-- Reference result, in the order of serialization.md: `BUFFER_TOO_SMALL` when `scratch`
is too small; the refusal of the encoder (`RANGE`); `BUFFER_TOO_SMALL` when `serialized`
cannot hold the encoding; else status 0, `serialized` keeps its `size`, its `offset` is
24, its `count` the encoding length, and it holds the encoding. -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  if scratchSize m a.scratch < scratchNeed m a.type then status = Status.BUFFER_TOO_SMALL
  else match reference m a with
    | .error c => status = c
    | .ok bytes =>
      if outSize m a < 24 + bytes.size then status = Status.BUFFER_TOO_SMALL
      else status = Status.OK ∧ u64At m' a.serialized = outSize m a ∧
        HoldsU64 m' (a.serialized + 8) 24 ∧ HoldsU64 m' (a.serialized + 16) bytes.size ∧
        HoldsBytes m' (a.serialized + 24) bytes

def spec : Spec Args where
  name := "ssz_serialize"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := sufficient
  secret := fun _ _ _ => False
  callees := ["ssz_encode_value"]
  stackBound isa _ _ := serializeStack isa

theorem reference_error_ne (m : Memory) (a : Args) (c : Nat) (h : reference m a = .error c) :
    c ≠ Status.BUFFER_TOO_SMALL := by
  unfold reference at h
  split at h
  · exact Reference.V010Encode.serialize_error_ne _ _ _ h
  · simp only [Except.error.injEq] at h; rw [← h]; decide

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ hs h
  have h' : result m a s m' := h
  have hs' : sufficient m a := hs
  unfold result at h'
  rw [if_neg (by have := hs'.1; omega)] at h'
  cases hr : reference m a with
  | error c => rw [hr] at h'; rw [h']; exact reference_error_ne m a c hr
  | ok bytes =>
    rw [hr] at h'
    have room := hs'.2 bytes hr
    simp only at h'
    rw [if_neg (by omega)] at h'
    rw [h'.1]; decide

end Ssz.Contract.Serialize
