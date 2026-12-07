import SszProofs.ARM64.ssz_encode_value.Body
import SszProofs.ARM64.ssz_encode_value.PBits
import SszProofs.ARM64.ssz_encode_value.Cont7

/-!
`equal` for `ssz_encode_value` on ARM64: the contract's `Equal` with the step bound
`stepBound m a = 128 × (2 × levels × encoded length + 1)`, by strong induction on the
levels of the node (`equal_of_step`). The step: ENTER, the prologue and the dispatch
(`body`), each path to label 90 (`leaf_done`, `part_done`, `bits_done`, `elems_done`
with `comp_jc` and `var_jv`, `cont_j40`), then label 90, LEAVE and RET
(`equalAt_of_done`). Each child call takes its `EqualAt` from the induction hypothesis
(`call_at`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue

/-- The induction step when the reference accepts the call: the whole proof above. -/
theorem step_ok (e : Ssz.ARM64.Contract.Env) (m : Bytes) (a : Args) (he : EntryK m a)
    (adm : bmachine.admissible e m a) (ih : IHyp m a) : EqualAt bspec stepBound bmachine e m a :=
  equalAt_of_done he adm (body he adm (cont_j40 he adm ih) (bits_done he adm)
    (elems_done he adm (comp_jc he adm ih) (var_jv he adm ih)))

/-- The induction step when the reference refuses the call (status `RANGE`, `cursor` rolled
back): NOT proved; `equal_of_refusal` takes it as a hypothesis. -/
def RefusalStep : Prop :=
  ∀ (e : Ssz.ARM64.Contract.Env) (m : Bytes) (a : Args), entry m a →
    (¬∃ bytes, Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes) →
    bmachine.admissible e m a → IHyp m a → EqualAt bspec stepBound bmachine e m a

/-- `Equal` of the contract from the accepted case (proved here) and the refusal case. -/
theorem equal_of_refusal (hr : RefusalStep) : spec.Equal .arm64 stepBound machine :=
  equal_of_step stepBound fun e m a he adm ih => by
    by_cases hok : ∃ bytes, Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes
    · exact step_ok e m a ⟨he, hok⟩ adm ih
    · exact hr e m a he hok adm ih

end Ssz.ARM64.ssz_encode_value
