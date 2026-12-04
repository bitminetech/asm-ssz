import SszReference.Contract.L2
import SszReference.Reference.Codec

/-!
Contract of `ssz_build_proof(type, value, gindex, scratch, branch)` (proofs.md).

Role L2. No state argument, so the rollback group holds trivially.
-/
namespace Ssz.Contract.BuildProof

open Crypto.Baseline Ssz.Layout Ssz.Contract.L2

structure Args where
  type : Nat
  value : Nat
  gindex : Nat
  scratch : Nat
  branch : Nat
  deriving Repr

def index (m : Memory) (a : Args) : Nat := gindexAt m a.gindex

/-- Caller must.
- `type` is a valid `TypeDescriptor` and `value` a valid `Value` of its type (not checked).
- `gindex` is a `GeneralizedIndex` buffer; its index may be anything.
- `branch` and `scratch` have their `size` fields set to their buffer sizes.
- `branch` and `scratch` are apart from each other and from the inputs.
- `scratch` ends below address 2^64.
- `type` ends below address 2^64. -/
def entry (m : Memory) (a : Args) : Prop :=
  TypedValue m a.type a.value ∧ GindexBuffer a.gindex ∧ ScratchBuffer m a.scratch ∧
  BranchOutput m a.branch ∧
  Apart a.branch (branchSize m a.branch) a.scratch (scratchSize m a.scratch) ∧
  ApartFromInputs m a.type a.value a.branch (branchSize m a.branch) ∧
  ApartFromInputs m a.type a.value a.scratch (scratchSize m a.scratch) ∧
  Apart a.branch (branchSize m a.branch) a.gindex 8 ∧ Apart a.scratch (scratchSize m a.scratch) a.gindex 8 ∧
  a.scratch + scratchSize m a.scratch < 2 ^ 64 ∧
  a.type + (descriptorAt m a.type).size < 2 ^ 64

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.type p ∨ valueBytes m a.type a.value p ∨ Within a.gindex 8 p ∨
    Within a.scratch 8 p ∨ Within a.branch 8 p

/-- Write footprint: `branch` and `scratch`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.branch (branchSize m a.branch) p ∨ scratchBytes m a.scratch p

/-- proofs.md, Limits: `branch` of 24 + 32 × floor(log2(index)) bytes and `scratch` of
the `scratch` bytes of the root `TypeNode`. -/
def sufficient (m : Memory) (a : Args) : Prop :=
  scratchNeed m a.type ≤ scratchSize m a.scratch ∧
    24 + 32 * Nat.log2 (index m a) ≤ branchSize m a.branch

/-- The reference on the EthLib type and value at entry. -/
@[irreducible] def reference (m : Memory) (a : Args) : Except Nat (List ByteArray) :=
  match typedValue m a.type a.value with
  | some (desc, v) =>
    Reference.buildProof desc v (index m a) (decide (scratchNeed m a.type ≤ scratchSize m a.scratch))
      (branchSize m a.branch)
  | none => .error Reference.noCode

/-- Reference result: on success status 0, `branch` keeps its `size`, its `offset` is
24, its `count` the number of nodes, and the nodes are the reference branch from the
node up; on any other status that status, with `branch` invalid. -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match reference m a with
  | .ok nodes =>
    status = Status.OK ∧ u64At m' a.branch = branchSize m a.branch ∧
      HoldsU64 m' (a.branch + 8) 24 ∧ HoldsU64 m' (a.branch + 16) nodes.length ∧
      branchNodes m' a.branch = nodes
  | .error c => status = c

def spec : Spec Args where
  name := "ssz_build_proof"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := sufficient
  secret := fun _ _ _ => False
  callees := ["ssz_value_level", "ssz_child_level", "ssz_subtree_root", "ssz_level_leaf",
    "ssz_level_root", "ssz_hash_pair", "ssz_progressive_root", "ssz_active_fields_word", "crypto_sha256"]
  stackBound isa _ _ := buildProofStack isa

theorem reference_error_ne (m : Memory) (a : Args) (c : Nat) (hs : sufficient m a)
    (h : reference m a = .error c) : c ≠ Status.BUFFER_TOO_SMALL := by
  unfold reference at h
  split at h
  · rename_i desc v _
    have scratchOk : decide (scratchNeed m a.type ≤ scratchSize m a.scratch) = true := by
      simpa using hs.1
    rw [scratchOk] at h
    refine Reference.buildProof_error_ne desc v (index m a) (branchSize m a.branch) c h ?_
    intro nodes hn
    rw [Reference.buildProof_length desc v _ nodes hn]
    exact hs.2
  · simp only [Except.error.injEq] at h
    rw [← h]; decide

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ hs h
  have h' : result m a s m' := h
  have hs' : sufficient m a := hs
  unfold result at h'
  cases hr : reference m a with
  | ok r => rw [hr] at h'; rw [h'.1]; decide
  | error c => rw [hr] at h'; rw [h']; exact reference_error_ne m a c hs' hr

end Ssz.Contract.BuildProof
