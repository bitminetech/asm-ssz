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
- `size` (8 bytes) and `scratch` are apart from each other and from the inputs.

Environment (docs/models, Assumptions; the OS establishes it): no user address reaches
2^56, so
- `type` ends below address 2^64;
- `value` ends at or below address 2^56, so 24 plus its encoding length is a u64. -/
def entry (m : Memory) (a : Args) : Prop :=
  TypedValue m a.type a.value ∧ ScratchBuffer m a.scratch ∧
  a.size % 8 = 0 ∧ Fits a.size 8 ∧
  Apart a.size 8 a.scratch (scratchSize m a.scratch) ∧
  ApartFromInputs m a.type a.value a.size 8 ∧
  ApartFromInputs m a.type a.value a.scratch (scratchSize m a.scratch) ∧
  a.type + (descriptorAt m a.type).size < 2 ^ 64 ∧
  a.value + valueExtent m a.type a.value ≤ 2 ^ 56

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

/-- Reference result: `BUFFER_TOO_SMALL` when `scratch` is too small; the refusal of the
encoder (`RANGE`); else status 0 and `size` holds 24 plus the encoding length. -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  if scratchSize m a.scratch < scratchNeed m a.type then status = Status.BUFFER_TOO_SMALL
  else match reference m a with
    | .error c => status = c
    | .ok n => status = Status.OK ∧ HoldsU64 m' a.size n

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

theorem reference_error_ne (m : Memory) (a : Args) (c : Nat) (h : reference m a = .error c) :
    c ≠ Status.BUFFER_TOO_SMALL := by
  unfold reference at h
  split at h
  · rename_i desc v _
    unfold Reference.serializeSize Reference.serialize at h
    cases hs : Reference.V010Encode.serialize desc v with
    | ok bytes => rw [hs] at h; cases h
    | error c' =>
      rw [hs] at h
      simp only [Except.map, Except.error.injEq] at h
      subst h
      exact Reference.V010Encode.serialize_error_ne _ _ _ hs
  · simp only [Except.error.injEq] at h; rw [← h]; decide

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ hs h
  have h' : result m a s m' := h
  have hs' : sufficient m a := hs
  unfold result at h'
  unfold sufficient at hs'
  rw [if_neg (by omega)] at h'
  cases hr : reference m a with
  | error c => rw [hr] at h'; rw [h']; exact reference_error_ne m a c hr
  | ok n => rw [hr] at h'; rw [h'.1]; decide

end Ssz.Contract.SerializeSize
