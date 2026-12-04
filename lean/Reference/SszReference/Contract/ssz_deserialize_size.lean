import SszReference.Contract.L2
import SszReference.Reference.Decode

/-!
Contract of `ssz_deserialize_size(type, serialized, scratch, size)` (serialization.md).

Role L2, a sizing function with no state argument, so the rollback group holds
trivially. Verdict and refusal codes are those of v0.1.0 `decode_bytes`.
-/
namespace Ssz.Contract.DeserializeSize

open Crypto.Baseline Ssz.Layout Ssz.Contract.L2

structure Args where
  type : Nat
  serialized : Nat
  scratch : Nat
  size : Nat
  deriving Repr

def D (m : Memory) (a : Args) : Descriptor := descriptorAt m a.type
def encoding (m : Memory) (a : Args) : ByteArray := byteListBytes m a.serialized

/-- Caller must.
- `type` is a valid `TypeDescriptor` (not checked).
- `serialized` holds a valid `ByteList` header; its bytes may be anything.
- `scratch` has its `size` field set.
- `size` (8 bytes) and `scratch` are apart from each other and from the inputs.
- The used bytes of `serialized` end below 2^64: the call stores their end address
  (`Ctx.end`) as a u64.
- The encoding is shorter than 2^32 bytes.
- The encoding lies below address 2^63 (its end address is at most 2^63).
- Every node of the descriptor has `ssz_size` below 2^62.
- Every `Vector` node of the descriptor has `length` below 2^62.
- Every node of the descriptor has `value_fixed` below 2^62.
- `type` ends below address 2^64. -/
def entry (m : Memory) (a : Args) : Prop :=
  DescriptorValid m a.type ∧ ByteListHeader m a.serialized ∧ ScratchBuffer m a.scratch ∧
  a.size % 8 = 0 ∧ Fits a.size 8 ∧
  Apart a.size 8 a.scratch (scratchSize m a.scratch) ∧ Apart a.size 8 a.type (D m a).size ∧
  Apart a.size 8 a.serialized (byteListSize m a.serialized) ∧
  Apart a.scratch (scratchSize m a.scratch) a.type (D m a).size ∧
  Apart a.scratch (scratchSize m a.scratch) a.serialized (byteListSize m a.serialized) ∧
  a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized < 2 ^ 64 ∧
  byteListCount m a.serialized < 2 ^ 32 ∧
  a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized ≤ 2 ^ 63 ∧
  (∀ j k, (D m a).node? j = some k → k.sszSize < 2 ^ 62) ∧
  (∀ j k, (D m a).node? j = some k → k.kind = kindVector → k.length < 2 ^ 62) ∧
  (∀ j k, (D m a).node? j = some k → k.valueFixed < 2 ^ 62) ∧
  a.type + (D m a).size < 2 ^ 64

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.type p ∨ Within a.serialized 24 p ∨
    Within (a.serialized + byteListOffset m a.serialized) (byteListCount m a.serialized) p ∨
    Within a.scratch 8 p

/-- Write footprint: `size` and `scratch`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.size 8 p ∨ scratchBytes m a.scratch p

def sufficient (m : Memory) (a : Args) : Prop := scratchNeed m a.type ≤ scratchSize m a.scratch

@[irreducible] def reference (m : Memory) (a : Args) : Except Nat (EthLib.Serialization.Ssz.Value × Nat) :=
  Reference.decode (D m a) (encoding m a)

/-- Reference result: `BUFFER_TOO_SMALL` when `scratch` is too small; the v0.1.0
refusal of the encoding; else status 0 and `size` holds the exact size of the
value `ssz_deserialize` builds. -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  if scratchSize m a.scratch < scratchNeed m a.type then status = Status.BUFFER_TOO_SMALL
  else match reference m a with
    | .error c => status = c
    | .ok (_, size) => status = Status.OK ∧ HoldsU64 m' a.size size

def spec : Spec Args where
  name := "ssz_deserialize_size"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := sufficient
  secret := fun _ _ _ => False
  callees := ["ssz_decode_value"]
  stackBound isa _ _ := deserializeStack isa

theorem reference_error_ne (m : Memory) (a : Args) (c : Nat) (h : reference m a = .error c) :
    c ≠ Status.BUFFER_TOO_SMALL := by
  unfold reference Reference.decode at h
  split at h
  · simp only [Except.error.injEq] at h; rw [← h]; decide
  · split at h
    · rename_i c' hc
      simp only [Except.error.injEq] at h
      subst h
      exact Reference.V010.decodeBytes_error_ne _ _ _ hc
    · split at h
      · simp at h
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
  | ok r => rw [hr] at h'; rw [h'.1]; decide

end Ssz.Contract.DeserializeSize
