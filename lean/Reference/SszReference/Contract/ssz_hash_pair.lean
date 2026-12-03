import SszReference.Contract.Common
import SszReference.Reference.HashPair

/-!
Contract of `ssz_hash_pair(ctx, left, right, out)` (merkleization.md).

Role L0. Status `SSZ_OK` always. No state argument, so the rollback group
holds trivially. No capacity argument, so `sufficient` is `True` and
`BUFFER_TOO_SMALL` never occurs.
-/
namespace Ssz.Contract.HashPair

open Crypto.Baseline Ssz.Layout

/-- The argument values, in ABI order. -/
structure Args where
  ctx : Nat
  left : Nat
  right : Nat
  out : Nat
  deriving Repr

/-- The address of the `sha` ByteList, read from `ctx.sha`. -/
def sha (m : Memory) (a : Args) : Nat := ctxSha m a.ctx

/-- Caller must.
- `ctx` is a `Ctx` buffer whose `sha` field names the 88-byte `sha` ByteList with
  its header set by an L2 entry (size 88, offset 24, count 64). Only this field
  is read; a `Ctx` that an L2 function filled meets this condition.
- `left`, `right` and `out` are `Root` buffers.
- `out` is apart from `ctx` and from the `sha` ByteList (merkleization.md).
- `left` and `right` are apart from the `sha` ByteList (merkleization.md).
- `ctx` is apart from the `sha` ByteList. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.ctx % 8 = 0 ∧ Fits a.ctx 64 ∧
  ShaList m (sha m a) ∧
  RootBuffer a.left ∧ RootBuffer a.right ∧ RootBuffer a.out ∧
  Apart a.out 32 a.ctx 64 ∧ Apart a.out 32 (sha m a) 88 ∧
  Apart a.left 32 (sha m a) 88 ∧ Apart a.right 32 (sha m a) 88 ∧
  Apart a.ctx 64 (sha m a) 88

/-- Reads: `ctx.sha`, the `sha` ByteList, `left` and `right`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.ctx + 32) 8 p ∨ Within (sha m a) 88 p ∨ Within a.left 32 p ∨ Within a.right 32 p

/-- Write footprint: `out` and the 64 input bytes of the `sha` ByteList. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p ∨ Within (sha m a + 24) 64 p

/-- Reference result: status 0 and `out` holds SHA-256(`left` || `right`) of the
bytes at entry (`Reference.hashPair`). -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ rootAt m' a.out = Reference.hashPair (rootAt m a.left) (rootAt m a.right)

def spec : Spec Args where
  name := "ssz_hash_pair"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["crypto_sha256"]
  stackBound
    | .x86_64, _, _ => 576
    | .arm64, _, _ => 512
    | .riscv64, _, _ => 576

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  simp only [spec, result] at h
  rw [h.1]
  decide

end Ssz.Contract.HashPair
