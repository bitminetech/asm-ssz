import SszProofs.ARM64.ssz_encode_value.PubVar2
import SszProofs.ARM64.ssz_encode_value.PubCont3

/-!
The contract's `PublicTrace` for `ssz_encode_value` on ARM64 (hardened code), from two
hypotheses about calls that the reference refuses (`RANGE`):

- `RefusalStep` (Equal.lean): the one-run `EqualAt` at an entry where the reference refuses;
- `PubRefusalStep` (PubTwo2.lean): the two-run statement at such an entry.

Every accepted call is proved: the dispatch, the leaf, `ByteList`, `BitList` and packed copies,
label 40 (`k420_two`), label 65 (`comp_two`) and label 70 (`var_two`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Ssz.ARM64.Contract Ssz.Contract.EncodeValue

/-- `PublicTrace` from the refusal steps (the accepted calls are proved). -/
theorem publicTrace_of_refusal (hp : PubRefusalStep) (hr : RefusalStep) : spec.PublicTrace machine :=
  publicTrace_of_calls (fun _ _ _ _ _ P ih => k420_two P ih) (fun _ _ _ _ _ P ih => comp_two P ih)
    (fun _ _ _ _ _ P ih => var_two P ih) hp hr

/-- The narrow `PublicTraceN` from the refusal steps. -/
theorem publicTraceN_of_refusal (hp : PubRefusalStep) (hr : RefusalStep) : PublicTraceN :=
  publicTraceN_of_calls (fun _ _ _ _ _ P ih => k420_two P ih) (fun _ _ _ _ _ P ih => comp_two P ih)
    (fun _ _ _ _ _ P ih => var_two P ih) hp hr

end Ssz.ARM64.ssz_encode_value
