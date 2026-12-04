import SszProofs.ARM64.ssz_encode_value.PubVar2

/-!
The contract's `PublicTrace` for `ssz_encode_value` on ARM64 from one open two-run
continuation: label 40, the container passes (`K420`). Every other path is proved:
the dispatch, the leaf, `ByteList`, `BitList` and packed copies, label 65 (`comp_two`)
and label 70 (`var_two`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Ssz.ARM64.Contract Ssz.Contract.EncodeValue

/-- `PublicTrace` from the container passes in both runs. -/
theorem publicTrace_of_fields
    (h420 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K420 e₁ e₂ m₁ m₂ a) :
    spec.PublicTrace machine :=
  publicTrace_of_calls h420 (fun _ _ _ _ _ P ih => comp_two P ih) (fun _ _ _ _ _ P ih => var_two P ih)

end Ssz.ARM64.ssz_encode_value
