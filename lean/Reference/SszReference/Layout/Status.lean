import EthLib.Serialization.Ssz.Error

/-!
Status codes of include/ssz.inc and the abstraction relation from an EthLib
refusal to a status code.

Every refusal code of asm-ssz names one ssz-specs v0.1.0 fault. EthLib's `Err`
carries the same names through `Err.reason`. `statusOfErr` maps each EthLib
refusal that a valid asm-ssz input can reach to its code; a refusal with no
asm-ssz code maps to `none`. `RANGE` is the v0.1.0 fault of an offset that does
not fit 4 bytes (`uint.py` line 94); the local encoder `Reference.V010Encode`
gives it, no EthLib refusal maps to it.
-/
namespace Ssz.Status

open EthLib.Serialization.Ssz

def OK : Nat := 0
def BUFFER_TOO_SMALL : Nat := 1
def SCOPE : Nat := 2
def SCOPE_TOO_SMALL : Nat := 3
def SCOPE_UNDIVIDED : Nat := 4
def TRUNCATED : Nat := 5
def TRAILING_BYTES : Nat := 6
def FIRST_OFFSET : Nat := 7
def OFFSET_UNORDERED : Nat := 8
def OFFSET_PAST_SCOPE : Nat := 9
def OFFSET_UNALIGNED : Nat := 10
def OFFSET_BELOW_TABLE : Nat := 11
def EMPTY_ENCODING : Nat := 12
def NO_DELIMITER : Nat := 13
def TRAILING_ZEROS : Nat := 14
def PADDING_BITS : Nat := 15
def NOT_A_BIT : Nat := 16
def LIMIT : Nat := 17
def NO_PARTS : Nat := 18
def NO_MIXIN : Nat := 19
def NO_PARTS_MIXIN : Nat := 20
def NO_SUCH_FIELD : Nat := 21
def NO_SUCH_POSITION : Nat := 22
def GINDEX_TOO_LARGE : Nat := 23
def NOT_A_GINDEX : Nat := 24
def PATH_INTO_MIXIN : Nat := 25
def PATH_INTO_PACKED : Nat := 26
def PATH_INTO_GAP : Nat := 27
def COUNT : Nat := 28
def ROOT_HAS_NO_BRANCH : Nat := 29
def BRANCH_LENGTH : Nat := 30
def RANGE : Nat := 31
def PATH_PAST_SPINE : Nat := 32

/-- Proofs that `simp` over the status constants (`Adapter`, `Adapters`) need no new list entry. -/
@[simp] theorem PATH_PAST_SPINE_eq : PATH_PAST_SPINE = 32 := rfl

/-- The asm-ssz code of an EthLib refusal, by its v0.1.0 fault name. -/
def statusOfErr : Err → Option Nat
  | .scope .. => some SCOPE
  | .scopeTooSmall .. => some SCOPE_TOO_SMALL
  | .scopeUndivided .. => some SCOPE_UNDIVIDED
  | .truncated .. => some TRUNCATED
  | .firstOffset .. => some FIRST_OFFSET
  | .offsetUnordered .. => some OFFSET_UNORDERED
  | .offsetPastScope .. => some OFFSET_PAST_SCOPE
  | .offsetUnaligned .. => some OFFSET_UNALIGNED
  | .offsetBelowTable .. => some OFFSET_BELOW_TABLE
  | .emptyEncoding => some EMPTY_ENCODING
  | .noDelimiter => some NO_DELIMITER
  | .trailingZeros => some TRAILING_ZEROS
  | .paddingBits .. => some PADDING_BITS
  | .notABit .. => some NOT_A_BIT
  | .overLimit .. => some LIMIT
  | .noParts => some NO_PARTS
  | .noMixin => some NO_MIXIN
  | .noPartsMixin => some NO_PARTS_MIXIN
  | .noSuchField .. => some NO_SUCH_FIELD
  | .noSuchPosition .. => some NO_SUCH_POSITION
  | .notAGindex .. => some NOT_A_GINDEX
  | .pathIntoMixin => some PATH_INTO_MIXIN
  | .pathIntoPacked => some PATH_INTO_PACKED
  | .pathIntoGap => some PATH_INTO_GAP
  | .count .. => some COUNT
  | .pathPastSpine => some PATH_PAST_SPINE
  | .rootHasNoBranch => some ROOT_HAS_NO_BRANCH
  | .branchLength .. => some BRANCH_LENGTH
  | _ => none

/-- The v0.1.0 fault name of each asm-ssz refusal code, as `Err.reason` spells it. -/
def reasonOfStatus : Nat → Option String
  | 2 => some "SCOPE" | 3 => some "SCOPE_TOO_SMALL" | 4 => some "SCOPE_UNDIVIDED"
  | 5 => some "TRUNCATED" | 6 => some "TRAILING_BYTES" | 7 => some "FIRST_OFFSET"
  | 8 => some "OFFSET_UNORDERED" | 9 => some "OFFSET_PAST_SCOPE" | 10 => some "OFFSET_UNALIGNED"
  | 11 => some "OFFSET_BELOW_TABLE" | 12 => some "EMPTY_ENCODING" | 13 => some "NO_DELIMITER"
  | 14 => some "TRAILING_ZEROS" | 15 => some "PADDING_BITS" | 16 => some "NOT_A_BIT"
  | 17 => some "LIMIT" | 18 => some "NO_PARTS" | 19 => some "NO_MIXIN"
  | 20 => some "NO_PARTS_MIXIN" | 21 => some "NO_SUCH_FIELD" | 22 => some "NO_SUCH_POSITION"
  | 24 => some "NOT_A_GINDEX" | 25 => some "PATH_INTO_MIXIN" | 26 => some "PATH_INTO_PACKED"
  | 27 => some "PATH_INTO_GAP" | 28 => some "COUNT" | 29 => some "ROOT_HAS_NO_BRANCH"
  | 30 => some "BRANCH_LENGTH" | 31 => some "RANGE"
  | 32 => some "PATH_PAST_SPINE"
  | _ => none

/-- Status meanings match: a code given to an EthLib refusal names that refusal's fault. -/
theorem statusOfErr_reason (e : Err) (code : Nat) (h : statusOfErr e = some code) :
    reasonOfStatus code = some e.reason := by
  cases e <;> simp_all [statusOfErr, reasonOfStatus, Err.reason, SCOPE, SCOPE_TOO_SMALL,
    SCOPE_UNDIVIDED, TRUNCATED, FIRST_OFFSET, OFFSET_UNORDERED, OFFSET_PAST_SCOPE,
    OFFSET_UNALIGNED, OFFSET_BELOW_TABLE, EMPTY_ENCODING, NO_DELIMITER, TRAILING_ZEROS,
    PADDING_BITS, NOT_A_BIT, LIMIT, NO_PARTS, NO_MIXIN, NO_PARTS_MIXIN, NO_SUCH_FIELD,
    NO_SUCH_POSITION, NOT_A_GINDEX, PATH_INTO_MIXIN, PATH_INTO_PACKED, PATH_INTO_GAP, COUNT,
    ROOT_HAS_NO_BRANCH, BRANCH_LENGTH, PATH_PAST_SPINE] <;> subst h <;> rfl

end Ssz.Status
