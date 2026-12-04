import SszReference.Reference.Adapter
import SszReference.Layout.Buffers
import EthLib.Serialization.Ssz.Type.Paths

/-!
Adapter of the L2 function `ssz_get_generalized_index` onto the unchanged
EthLib `getGeneralizedIndex`.

Two local rules, both from proofs.md:
- A step is a u64. `SSZ_STEP_LENGTH` (2^64 - 1) names the mixed-in length
  (`"__len__"`), `SSZ_STEP_ACTIVE_FIELDS` (2^64 - 2) the mixed-in field layout of a
  progressive container (`"__active_fields__"`); any other value is a position.
- An index of 2^64 or more is `SSZ_GINDEX_TOO_LARGE`. EthLib computes the
  index only when every step is valid, so this status needs every step valid.
-/
namespace Ssz.Reference

open EthLib.Serialization.Ssz

/-- `SSZ_STEP_ACTIVE_FIELDS`: the step that names the active fields word of a progressive
container (`"__active_fields__"`). -/
def stepActiveFields : Nat := 2 ^ 64 - 2

def toStep (step : Nat) : PathStep :=
  if step = Layout.stepLength then .length
  else if step = stepActiveFields then .activeFields else .position step

/-- The reference: the generalized index, or the status of the first fault. -/
def getGeneralizedIndex (desc : Desc) (steps : List Nat) : Except Nat Nat :=
  match withCodes (EthLib.Serialization.Ssz.getGeneralizedIndex desc (steps.map toStep)) with
  | .ok index => if index < 2 ^ 64 then .ok index else .error Status.GINDEX_TOO_LARGE
  | .error c => .error c

theorem getGeneralizedIndex_error_ne (desc : Desc) (steps : List Nat) (c : Nat)
    (h : getGeneralizedIndex desc steps = .error c) : c ≠ Status.BUFFER_TOO_SMALL := by
  unfold getGeneralizedIndex at h
  split at h
  · split at h
    · simp at h
    · simp only [Except.error.injEq] at h
      rw [← h]; decide
  · rename_i c' hc'
    simp only [Except.error.injEq] at h
    subst h
    exact withCodes_error_ne_bufferTooSmall _ _ hc'

end Ssz.Reference
