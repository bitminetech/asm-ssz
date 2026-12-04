import SszReference.Contract.L2
import SszReference.Reference.Decode

/-!
Contract of `ssz_deserialize(type, serialized, scratch, value)` (serialization.md).

Role L2. No state argument, so the rollback group holds trivially. The verdict
and refusal codes are those of v0.1.0 `decode_bytes` (`Reference.decode`);
`Proofs/SszProofs/Reference/Decode.lean` relates it to EthLib's `deserialize`.

On success every byte of the value below the size of the decoded value is determined
by the reference: the canonical image with padding bytes 0; for a variable-size type
the size field is the caller's. The room after the image, up to the `size` field,
is outside the write footprint and stays as it was. Old output bytes do not affect
the result.
-/
namespace Ssz.Contract.Deserialize

open Crypto.Baseline Ssz.Layout Ssz.Contract.L2

structure Args where
  type : Nat
  serialized : Nat
  scratch : Nat
  value : Nat
  deriving Repr

def D (m : Memory) (a : Args) : Descriptor := descriptorAt m a.type
def root (m : Memory) (a : Args) : TypeNode := rootNode m a.type
def encoding (m : Memory) (a : Args) : ByteArray := byteListBytes m a.serialized

/-- The bytes the caller gives `value`: its `size` field for a variable-size type,
else the `mem_size` of the root `TypeNode`. -/
def valueExtent (m : Memory) (a : Args) : Nat :=
  if (root m a).sszSize = 0 then u64At m a.value else (root m a).memSize

/-- Caller must.
- `type` is a valid `TypeDescriptor` (not checked).
- `serialized` holds a valid `ByteList` header; its bytes may be anything.
- For a variable-size type `value` has its `size` field set; for a fixed-size type it
  has the `mem_size` bytes of the root `TypeNode`.
- `scratch` has its `size` field set.
- `value` and `scratch` are apart from each other and from the inputs.
- `value` and the used bytes of `serialized` end below 2^64: the call stores their
  end addresses (`Cursor.next`, `Ctx.end`) as u64 values.
- The encoding is shorter than 2^32 bytes.
- The encoding lies below address 2^63 (its end address is at most 2^63).
- Every node of the descriptor has `ssz_size` below 2^62.
- Every `Vector` node of the descriptor has `length` below 2^62.
- Every node of the descriptor has `value_fixed` below 2^62.
- `type` ends below address 2^64. -/
def entry (m : Memory) (a : Args) : Prop :=
  DescriptorValid m a.type ∧ ByteListHeader m a.serialized ∧ ScratchBuffer m a.scratch ∧
  a.value % 8 = 0 ∧ ((root m a).sszSize = 0 → 8 ≤ u64At m a.value) ∧ a.value + valueExtent m a < 2 ^ 64 ∧
  Apart a.value (valueExtent m a) a.scratch (scratchSize m a.scratch) ∧
  Apart a.value (valueExtent m a) a.type (D m a).size ∧
  Apart a.value (valueExtent m a) a.serialized (byteListSize m a.serialized) ∧
  Apart a.scratch (scratchSize m a.scratch) a.type (D m a).size ∧
  Apart a.scratch (scratchSize m a.scratch) a.serialized (byteListSize m a.serialized) ∧
  a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized < 2 ^ 64 ∧
  byteListCount m a.serialized < 2 ^ 32 ∧
  a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized ≤ 2 ^ 63 ∧
  (∀ j k, (D m a).node? j = some k → k.sszSize < 2 ^ 62) ∧
  (∀ j k, (D m a).node? j = some k → k.kind = kindVector → k.length < 2 ^ 62) ∧
  (∀ j k, (D m a).node? j = some k → k.valueFixed < 2 ^ 62) ∧
  a.type + (D m a).size < 2 ^ 64

/-- Reads: the descriptor, the `ByteList` header and its `count` bytes, the `size`
fields of `scratch` and `value`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.type p ∨ Within a.serialized 24 p ∨
    Within (a.serialized + byteListOffset m a.serialized) (byteListCount m a.serialized) p ∨
    Within a.scratch 8 p ∨ Within a.value 8 p

@[irreducible] def reference (m : Memory) (a : Args) : Except Nat (EthLib.Serialization.Ssz.Value × Nat) :=
  Reference.decode (D m a) (encoding m a)

/-- The bytes of `value` the call may write: for a fixed-size type its `mem_size` bytes;
for a variable-size type the bytes below the size of the decoded value, within its
`size` field (none on a refusal). The room after them stays as it was. -/
def writtenExtent (m : Memory) (a : Args) : Nat :=
  if (root m a).sszSize = 0 then
    match reference m a with
    | .ok r => min r.2 (u64At m a.value)
    | .error _ => 0
  else (root m a).memSize

/-- Write footprint: the written bytes of `value`, and `scratch`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.value (writtenExtent m a) p ∨ scratchBytes m a.scratch p

/-- serialization.md, Limits: `value` of the size `ssz_deserialize_size` gives, and
`scratch` of the `scratch` bytes of the root `TypeNode`. -/
def sufficient (m : Memory) (a : Args) : Prop :=
  scratchNeed m a.type ≤ scratchSize m a.scratch ∧
    ((root m a).sszSize = 0 → ∀ r, reference m a = .ok r → r.2 ≤ u64At m a.value)

/-- The value holds the image: for a fixed-size type every byte of the extent; for a
variable-size type the caller's size field, then every byte of the image (padding 0).
The room after the image is not written (`writable`), so it stays as it was. -/
def HoldsValue (m m' : Memory) (a : Args) (img : Image) : Prop :=
  if (root m a).sszSize = 0 then
    u64At m' a.value = u64At m a.value ∧
      ∀ k, 8 ≤ k → k < img.size → byteAt m' (a.value + k) = img.bytes[k]!
  else HoldsImage m' a.value img

/-- Reference result, in the order of serialization.md: `BUFFER_TOO_SMALL` when
`scratch` is too small; the v0.1.0 refusal of the encoding; `BUFFER_TOO_SMALL` when
a variable-size `value` is smaller than the value; else status 0 and `value`
holds the canonical image of the decoded value. -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  if scratchSize m a.scratch < scratchNeed m a.type then status = Status.BUFFER_TOO_SMALL
  else match reference m a with
    | .error c => status = c
    | .ok (v, size) =>
      if (root m a).sszSize = 0 ∧ u64At m a.value < size then status = Status.BUFFER_TOO_SMALL
      else status = Status.OK ∧
        ∃ img, topImage (D m a) (D m a).root v = some img ∧ HoldsValue m m' a img

def spec : Spec Args where
  name := "ssz_deserialize"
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
  rw [if_neg (by have := hs'.1; omega)] at h'
  cases hr : reference m a with
  | error c => rw [hr] at h'; rw [h']; exact reference_error_ne m a c hr
  | ok r =>
    rw [hr] at h'
    obtain ⟨v, size⟩ := r
    simp only at h'
    by_cases hv : (root m a).sszSize = 0
    · have room := hs'.2 hv (v, size) hr
      rw [if_neg (by omega)] at h'
      rw [h'.1]; decide
    · rw [if_neg (fun hc => hv hc.1)] at h'
      rw [h'.1]; decide

end Ssz.Contract.Deserialize
