import SszProofs.ARM64.ssz_decode_value.DoneEq

/-!
The closing argument of `ssz_decode_value` on ARM64, conditional on the body.

- `IHyp stB m a`: the induction hypothesis at a call: `EqualAt` of `bspec` at every
  admissible entry of smaller `rank`.
- `Body stB`: from an entry, an admissible machine and `IHyp`, the body reaches one of
  its two ends (`Done`: label 289 accepted, or label 280 refused).
- `step_of_body`, `equal_of_body`: `Body stB` gives the induction step and the
  contract's `Equal` with instruction bound `stB`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue

/-- The induction hypothesis at a call. -/
def IHyp (stB : Bytes → Args → Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ e' m' a', rank m' a' < rank m a → entry m' a' → bmachine.admissible e' m' a' →
    EqualAt bspec stB bmachine e' m' a'

/-- What is left: the body of one call reaches one of its two ends. -/
def Body (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → Done e m a stB

theorem step_of_body (stB : Bytes → Args → Nat) (hb : Body stB) : Step stB :=
  fun e m a he adm ih => equalAt_of_done stB he adm (hb e m a he adm ih)

theorem equal_of_body (stB : Bytes → Args → Nat) (hb : Body stB) : spec.Equal .arm64 stB machine :=
  equal_of_step stB (step_of_body stB hb)

end Ssz.ARM64.ssz_decode_value
