import SszReference.Contract.L2
import SszReference.Reference.Codec

/-!
Contract of `ssz_serialize_size(type, value, scratch, size)` (serialization.md).

Role L2, a sizing function: it leaves its inputs unchanged and has no state
argument, so the rollback group holds trivially.
-/
namespace Ssz.Contract.SerializeSize

open Crypto.Baseline Ssz.Layout Ssz.Contract.L2

structure Args where
  type : Nat
  value : Nat
  scratch : Nat
  size : Nat
  deriving Repr

/-- Caller must.
- `type` is a valid `TypeDescriptor` and `value` a valid `Value` of its type (not checked).
- `scratch` has its `size` field set to its buffer size.
- `value`'s encoding is shorter than 2^32 bytes (serialization.md).
- `size` (8 bytes) and `scratch` are apart from each other and from the inputs.
- `type` ends below address 2^64. -/
def entry (m : Memory) (a : Args) : Prop :=
  TypedValue m a.type a.value ∧ EncodingFits m a.type a.value ∧ ScratchBuffer m a.scratch ∧
  a.size % 8 = 0 ∧ Fits a.size 8 ∧
  Apart a.size 8 a.scratch (scratchSize m a.scratch) ∧
  ApartFromInputs m a.type a.value a.size 8 ∧
  ApartFromInputs m a.type a.value a.scratch (scratchSize m a.scratch) ∧
  a.type + (descriptorAt m a.type).size < 2 ^ 64

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.type p ∨ valueBytes m a.type a.value p ∨ Within a.scratch 8 p

/-- Write footprint: `size` and `scratch`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.size 8 p ∨ scratchBytes m a.scratch p

def sufficient (m : Memory) (a : Args) : Prop := scratchNeed m a.type ≤ scratchSize m a.scratch

@[irreducible] def reference (m : Memory) (a : Args) : Except Nat Nat :=
  match typedValue m a.type a.value with
  | some (desc, v) => Reference.serializeSize desc v
  | none => .error Reference.noCode

/-- Reference result: `BUFFER_TOO_SMALL` when `scratch` is too small; else status 0
and `size` holds 24 plus the encoding length. -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  if scratchSize m a.scratch < scratchNeed m a.type then status = Status.BUFFER_TOO_SMALL
  else ∃ n, reference m a = .ok n ∧ status = Status.OK ∧ HoldsU64 m' a.size n

def spec : Spec Args where
  name := "ssz_serialize_size"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := sufficient
  secret := fun _ _ _ => False
  callees := ["ssz_encode_value"]
  stackBound isa _ _ := serializeStack isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ hs h
  have h' : result m a s m' := h
  have hs' : sufficient m a := hs
  unfold result at h'
  unfold sufficient at hs'
  rw [if_neg (by omega)] at h'
  obtain ⟨n, _, hst, _⟩ := h'
  rw [hst]; decide

end Ssz.Contract.SerializeSize
