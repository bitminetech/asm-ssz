import SszReference.Layout.Status

/-!
The shared part of the L2 adapters: an EthLib result with its refusal turned
into an asm-ssz status code.

An EthLib refusal that has no asm-ssz code becomes `noCode`, 2^64. No u64
status equals it, so a contract that reaches such a refusal cannot be met; it
is never silently given another code.
-/
namespace Ssz.Reference

open EthLib.Serialization.Ssz

/-- A status that no u64 holds. -/
def noCode : Nat := 2 ^ 64

/-- The asm-ssz status of an EthLib refusal. -/
def codeOf (e : Err) : Nat := (Status.statusOfErr e).getD noCode

/-- An EthLib result with asm-ssz status codes for its refusals. -/
def withCodes {α : Type} (r : Except Err α) : Except Nat α :=
  match r with
  | .ok v => .ok v
  | .error e => .error (codeOf e)

theorem withCodes_ok {α : Type} (r : Except Err α) (v : α) :
    withCodes r = .ok v ↔ r = .ok v := by
  cases r <;> simp [withCodes]

theorem withCodes_error {α : Type} (r : Except Err α) (c : Nat) :
    withCodes r = .error c ↔ ∃ e, r = .error e ∧ codeOf e = c := by
  cases r <;> simp [withCodes]

/-- No EthLib refusal becomes `BUFFER_TOO_SMALL`. -/
theorem codeOf_ne_bufferTooSmall (e : Err) : codeOf e ≠ Status.BUFFER_TOO_SMALL := by
  cases e <;> simp [codeOf, Status.statusOfErr, noCode, Status.BUFFER_TOO_SMALL, Status.SCOPE,
    Status.SCOPE_TOO_SMALL, Status.SCOPE_UNDIVIDED, Status.TRUNCATED, Status.FIRST_OFFSET,
    Status.OFFSET_UNORDERED, Status.OFFSET_PAST_SCOPE, Status.OFFSET_UNALIGNED,
    Status.OFFSET_BELOW_TABLE, Status.EMPTY_ENCODING, Status.NO_DELIMITER, Status.TRAILING_ZEROS,
    Status.PADDING_BITS, Status.NOT_A_BIT, Status.LIMIT, Status.NO_PARTS, Status.NO_MIXIN,
    Status.NO_PARTS_MIXIN, Status.NO_SUCH_FIELD, Status.NO_SUCH_POSITION, Status.NOT_A_GINDEX,
    Status.PATH_INTO_MIXIN, Status.PATH_INTO_PACKED, Status.PATH_INTO_GAP, Status.COUNT,
    Status.ROOT_HAS_NO_BRANCH, Status.BRANCH_LENGTH]

theorem withCodes_error_ne_bufferTooSmall {α : Type} (r : Except Err α) (c : Nat)
    (h : withCodes r = .error c) : c ≠ Status.BUFFER_TOO_SMALL := by
  obtain ⟨e, _, rfl⟩ := (withCodes_error r c).mp h
  exact codeOf_ne_bufferTooSmall e

/-- A code below 2^64 names the v0.1.0 fault of the EthLib refusal it came from. -/
theorem codeOf_reason (e : Err) (h : codeOf e < 2 ^ 64) :
    Status.reasonOfStatus (codeOf e) = some e.reason := by
  unfold codeOf at *
  cases hs : Status.statusOfErr e with
  | none => simp [hs, noCode] at h
  | some c => simpa [hs] using Status.statusOfErr_reason e c hs

end Ssz.Reference
