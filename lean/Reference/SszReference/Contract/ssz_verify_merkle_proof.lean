import SszReference.Contract.Common
import SszReference.Reference.VerifyMerkleProof

/-!
Contract of `ssz_verify_merkle_proof(leaf, branch, gindex, root, valid)` (proofs.md).

Role L2. No state argument, so the rollback group holds trivially. No
capacity argument, so `sufficient` is `True` and `BUFFER_TOO_SMALL` never occurs.
-/
namespace Ssz.Contract.VerifyMerkleProof

open Crypto.Baseline Ssz.Layout

structure Args where
  leaf : Nat
  branch : Nat
  gindex : Nat
  root : Nat
  valid : Nat
  deriving Repr

/-- The `Branch` region: its header and its `count` nodes. -/
def branchBytes (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.branch 24 p ∨ Within (a.branch + branchOffset m a.branch) (32 * branchCount m a.branch) p

/-- Caller must.
- `leaf` and `root` are `Root` buffers, `gindex` a `GeneralizedIndex` buffer.
- `branch` holds a valid `Branch` header; its nodes may be anything.
- `valid` is an 8-byte, 8-aligned buffer apart from every input. -/
def entry (m : Memory) (a : Args) : Prop :=
  RootBuffer a.leaf ∧ RootBuffer a.root ∧ GindexBuffer a.gindex ∧ BranchHeader m a.branch ∧
  a.valid % 8 = 0 ∧ Fits a.valid 8 ∧
  Apart a.valid 8 a.leaf 32 ∧ Apart a.valid 8 a.root 32 ∧ Apart a.valid 8 a.gindex 8 ∧
  Apart a.valid 8 a.branch (branchSize m a.branch)

/-- Reads: `leaf`, `gindex`, `root`, the `Branch` header and its `count` nodes. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.leaf 32 p ∨ Within a.gindex 8 p ∨ Within a.root 32 p ∨ branchBytes m a p

/-- Write footprint: `valid`. -/
def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.valid 8 p

/-- The reference applied to the bytes at entry. -/
@[irreducible] def reference (m : Memory) (a : Args) : Except Nat Nat :=
  Reference.verifyMerkleProof (rootAt m a.leaf) (branchNodes m a.branch) (gindexAt m a.gindex)
    (rootAt m a.root)

/-- Reference result: on success status 0 and `valid` holds 1 or 0; on a refusal
its status and `valid` unchanged (proofs.md: "`valid` is not written"). -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match reference m a with
  | .ok v => status = Status.OK ∧ u64At m' a.valid = v
  | .error c => status = c ∧ SameBytes m m' a.valid 8

def spec : Spec Args where
  name := "ssz_verify_merkle_proof"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["crypto_sha256"]
  stackBound
    | .x86_64, _, _ => 704
    | .arm64, _, _ => 640
    | .riscv64, _, _ => 704

/-- Limit (proofs.md): floor(log2 index) calls of `crypto_sha256`, on 64 bytes each. -/
def hashCalls (m : Memory) (a : Args) : Nat := Nat.log2 (gindexAt m a.gindex)

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  simp only [spec, result] at h
  split at h
  · rw [h.1]; decide
  · rename_i c hc
    rw [h.1]
    simp only [reference, Reference.verifyMerkleProof, Except.map] at hc
    split at hc
    · rename_i e he
      simp only [Except.error.injEq] at hc
      subst hc
      exact Reference.withCodes_error_ne_bufferTooSmall _ _ he
    · simp at hc

end Ssz.Contract.VerifyMerkleProof
