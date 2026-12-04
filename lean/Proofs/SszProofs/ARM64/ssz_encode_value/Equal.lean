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

theorem step (e : Ssz.ARM64.Contract.Env) (m : Bytes) (a : Args) (he : entry m a)
    (adm : bmachine.admissible e m a) (ih : IHyp m a) : EqualAt bspec stepBound bmachine e m a :=
  equalAt_of_done he adm (body he adm (cont_j40 he adm ih) (bits_done he adm)
    (elems_done he adm (comp_jc he adm ih) (var_jv he adm ih)))

theorem equal : spec.Equal .arm64 stepBound machine :=
  equal_of_step stepBound fun e m a he adm ih => step e m a he adm ih

end Ssz.ARM64.ssz_encode_value
