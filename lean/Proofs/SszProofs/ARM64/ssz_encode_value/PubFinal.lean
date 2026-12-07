import SszProofs.ARM64.ssz_encode_value.BodyRefusal
import SszProofs.ARM64.ssz_encode_value.PubMain
import SszProofs.ARM64.ssz_encode_value.PubRefusalContainer
import SszProofs.ARM64.ssz_encode_value.PubRefusalSequence

/-! Public traces of the native encoder, including refused offsets and nested calls. -/
namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

theorem refusalPublicStep : PubRefusalStep := by
  intro m a he refuses ih
  have ihp : IHP m a := ⟨ih, ihyp_all refusalStep⟩
  refine pubE_of_refusedW2 (fun _ _ _ P =>
    step_refused_two P (k420_refused P ihp refuses) (k792_refused P ihp refuses) refuses) he

theorem publicStep : PubStep :=
  pubStep_of (fun _ _ _ _ _ P ih => k420_two P ih) (fun _ _ _ _ _ P ih => comp_two P ih)
    (fun _ _ _ _ _ P ih => var_two P ih) refusalPublicStep refusalStep

theorem publicTrace : spec.PublicTrace machine := publicTrace_of publicStep

theorem publicTraceN : PublicTraceN := publicTraceN_of publicStep

/-- Agreement at the narrower read footprint for a caller that initializes only the words the encoder reads. -/
theorem publicEvents (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (f₁ f₂ : State) (evs₁ evs₂ : List Event)
    (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (base : e₁.base = e₂.base) (sha : e₁.sha = e₂.sha) (sp : e₁.state.sp = e₂.state.sp)
    (ag : ∀ p, RdN m₁ a p → m₁ p = m₂ p)
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂) :
    evs₁ = evs₂ :=
  qe_all publicStep _ m₁ a he₁ (Nat.lt_succ_self (encMeasure m₁ a))
    { e₁ with stackBytes := levelStack m₁ a } { e₂ with stackBytes := levelStack m₂ a }
    m₂ f₁ f₂ evs₁ evs₂ he₂ (adm_of_contract he₁ adm₁) (adm_of_contract he₂ adm₂) base sha sp ag w₁ w₂

end Ssz.ARM64.ssz_encode_value
