import SszProofs.ARM64.ssz_decode_value.KeepFrame
import SszProofs.ARM64.ssz_decode_value.Close

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.Proofs.Reference.DecodePadding (resultKeep)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- A complete bounded execution's stronger byte result. -/
def KeepsResult (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ f L, DWalk e.base e.sha 0 e.state f L →
    resultKeep m a (f.readReg64 (x 0)).toNat (fun p => f.mem.read8 p)

/-- The recursive decoder calls at smaller descriptor ranks keep unstored bytes. -/
def KeepIH (m : Bytes) (a : Args) : Prop :=
  ∀ e' m' a', rank m' a' < rank m a → entry m' a' → bmachine.admissible e' m' a' →
    KeepsResult e' m' a'

/-- The body completes with the stronger successful-store invariant. -/
def KeepBody (bound : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp bound m a → KeepIH m a →
    DoneKeeping e m a bound

/-- The rank induction closes the stronger result from its body invariant. -/
theorem keepResult_of_body (bound : Bytes → Args → Nat)
    (base : bspec.Equal .arm64 bound bmachine) (body : KeepBody bound) :
    ∀ e m a, entry m a → bmachine.admissible e m a → KeepsResult e m a := by
  suffices step : ∀ r e m a, rank m a = r → entry m a → bmachine.admissible e m a → KeepsResult e m a by
    intro e m a he A
    exact step (rank m a) e m a rfl he A
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro e m a rankEq he A
    have ihEq : IHyp bound m a := fun e' m' a' _ he' A' => equal_at base he' A'
    have ihKeep : KeepIH m a := fun e' m' a' hr he' A' => ih (rank m' a') (rankEq ▸ hr) e' m' a' rfl he' A'
    exact fun f L actual => resultKeep_of_done he A (body e m a he A ihEq ihKeep) actual

end Ssz.ARM64.ssz_decode_value
