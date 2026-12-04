import SszReference.Contract.L2
import SszReference.Reference.Codec

/-!
Contract of `ssz_hash_tree_root(type, value, scratch, root)` (merkleization.md).

Role L2. No state argument, so the rollback group holds trivially.
-/
namespace Ssz.Contract.HashTreeRoot

open Crypto.Baseline Ssz.Layout Ssz.Contract.L2

structure Args where
  type : Nat
  value : Nat
  scratch : Nat
  root : Nat
  deriving Repr

/-- Caller must.
- `type` is a valid `TypeDescriptor` and `value` a valid `Value` of its type (not checked).
- `scratch` has its `size` field set to its buffer size.
- `root` and `scratch` are apart from each other and from the inputs.
- `scratch` ends below address 2^64.
- `type` ends below address 2^64. -/
def entry (m : Memory) (a : Args) : Prop :=
  TypedValue m a.type a.value ∧ ScratchBuffer m a.scratch ∧ RootBuffer a.root ∧
  Apart a.root 32 a.scratch (scratchSize m a.scratch) ∧
  ApartFromInputs m a.type a.value a.root 32 ∧
  ApartFromInputs m a.type a.value a.scratch (scratchSize m a.scratch) ∧
  a.scratch + scratchSize m a.scratch < 2 ^ 64 ∧
  a.type + (descriptorAt m a.type).size < 2 ^ 64

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.type p ∨ valueBytes m a.type a.value p ∨ Within a.scratch 8 p

/-- Write footprint: `root` and `scratch`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.root 32 p ∨ scratchBytes m a.scratch p

def sufficient (m : Memory) (a : Args) : Prop := scratchNeed m a.type ≤ scratchSize m a.scratch

/-- The reference on the EthLib type and value at entry. -/
@[irreducible] def reference (m : Memory) (a : Args) : Except Nat ByteArray :=
  match typedValue m a.type a.value with
  | some (desc, v) => Reference.hashTreeRoot desc v
  | none => .error Reference.noCode

/-- Reference result: `BUFFER_TOO_SMALL` exactly when `scratch` is below the
`scratch` bytes of the root `TypeNode`; else status 0 and `root` holds the root. -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  if scratchSize m a.scratch < scratchNeed m a.type then status = Status.BUFFER_TOO_SMALL
  else match reference m a with
    | .ok r => status = Status.OK ∧ rootAt m' a.root = r
    | .error c => status = c

def spec : Spec Args where
  name := "ssz_hash_tree_root"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := sufficient
  secret := fun _ _ _ => False
  callees := ["ssz_value_level", "ssz_level_root", "ssz_subtree_root", "ssz_progressive_root",
    "ssz_active_fields_word", "ssz_hash_pair", "ssz_level_leaf", "ssz_child_level", "crypto_sha256"]
  stackBound isa _ _ := hashTreeRootStack isa

theorem reference_error_ne (m : Memory) (a : Args) (c : Nat) (h : reference m a = .error c) :
    c ≠ Status.BUFFER_TOO_SMALL := by
  unfold reference at h
  split at h
  · exact Reference.withCodes_error_ne_bufferTooSmall _ _ h
  · simp only [Except.error.injEq] at h
    rw [← h]; decide

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ hs h
  have h' : result m a s m' := h
  have hs' : sufficient m a := hs
  unfold result at h'
  unfold sufficient at hs'
  rw [if_neg (by omega)] at h'
  cases hr : reference m a with
  | ok r => rw [hr] at h'; rw [h'.1]; decide
  | error c => rw [hr] at h'; rw [h']; exact reference_error_ne m a c hr

end Ssz.Contract.HashTreeRoot
