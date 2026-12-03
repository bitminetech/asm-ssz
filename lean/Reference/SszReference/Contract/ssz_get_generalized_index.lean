import SszReference.Contract.Common
import SszReference.Layout.Descriptor
import SszReference.Reference.GetGeneralizedIndex

/-!
Contract of `ssz_get_generalized_index(type, path, gindex)` (proofs.md).

Role L2. No state argument, so the rollback group holds trivially. No
capacity argument, so `sufficient` is `True` and `BUFFER_TOO_SMALL` never occurs.
-/
namespace Ssz.Contract.GetGeneralizedIndex

open Crypto.Baseline Ssz.Layout

structure Args where
  type : Nat
  path : Nat
  gindex : Nat
  deriving Repr

/-- Caller must.
- `type` is a valid `TypeDescriptor` (not checked by the function).
- `path` holds a valid `Path` header; the steps may be anything.
- `gindex` is a `GeneralizedIndex` buffer apart from both inputs. -/
def entry (m : Memory) (a : Args) : Prop :=
  DescriptorValid m a.type ∧ PathHeader m a.path ∧ GindexBuffer a.gindex ∧
  Apart a.gindex 8 a.type (descriptorAt m a.type).size ∧ Apart a.gindex 8 a.path (pathSize m a.path)

/-- Reads: the descriptor, the `Path` header and its `count` steps. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.type p ∨ Within a.path 24 p ∨
    Within (a.path + pathOffset m a.path) (8 * pathCount m a.path) p

/-- Write footprint: `gindex`. -/
def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.gindex 8 p

/-- The reference applied to the descriptor's EthLib type and the steps at entry. -/
@[irreducible] def reference (m : Memory) (a : Args) : Except Nat Nat :=
  match (descriptorAt m a.type).rootDesc with
  | some desc => Reference.getGeneralizedIndex desc (pathSteps m a.path)
  | none => .error Reference.noCode

/-- Reference result: on success status 0 and `gindex` holds the index; on a
refusal its status, with `gindex` an output that may hold anything. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match reference m a with
  | .ok index => status = Status.OK ∧ u64At m' a.gindex = index
  | .error c => status = c

def spec : Spec Args where
  name := "ssz_get_generalized_index"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  stackBound
    | .x86_64, _, _ => 96
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 96

theorem reference_error_ne (m : Memory) (a : Args) (c : Nat) (h : reference m a = .error c) :
    c ≠ Status.BUFFER_TOO_SMALL := by
  unfold reference at h
  split at h
  · exact Reference.getGeneralizedIndex_error_ne _ _ _ h
  · simp only [Except.error.injEq] at h
    rw [← h]; decide

theorem result_ne (m : Memory) (a : Args) (s : Nat) (m' : Memory) (h : result m a s m') :
    s ≠ Status.BUFFER_TOO_SMALL := by
  unfold result at h
  cases hr : reference m a with
  | ok v => rw [hr] at h; rw [h.1]; decide
  | error c => rw [hr] at h; rw [h]; exact reference_error_ne m a c hr

theorem spec_result : spec.result = result := rfl

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [spec_result] at h
  exact result_ne m a s m' h

end Ssz.Contract.GetGeneralizedIndex
