import SszProofs.ARM64.ssz_decode_value.Equal
import SszProofs.ARM64.ssz_decode_value.KeepPro
import SszProofs.ARM64.ssz_decode_value.KeepDispNested
import SszProofs.ARM64.ssz_decode_value.KeepLeafRest
import SszProofs.ARM64.ssz_decode_value.KeepPathB
import SszProofs.ARM64.ssz_decode_value.KeepPathC
import SszProofs.ARM64.ssz_decode_value.KeepPathD
import SszProofs.ARM64.ssz_decode_value.KeepPathE
import SszProofs.ARM64.ssz_decode_value.KeepPathF
import SszProofs.ARM64.ssz_decode_value.PathG2

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.Contract.DecodeValue

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem keepsBody : KeepBody stB := by
  intro e m a he A ih keep
  have j288 : J288K stB e m a := by
    intro u evs st core hl pc step cursor kept
    exact path_g_keeping size_facts he A core hl pc step cursor kept
  have j50 := path_e_keeping errNZ callStores e m a he A ih keep j288
  have j31 := path_b_keeping e m a he A j50 j288
  have j30 := path_d_of_keeping errNZ callStores baseLeI e m a he A ih keep j31 j288
  have j20 := path_c_of_keeping errNZ callStores e m a he A ih keep j288
  have j40 := path_f_keeping errNZ callStores e m a he A ih keep j288
  have leaf : ∀ e m a, entry m a → bmachine.admissible e m a → J288K stB e m a → JLeafK stB e m a :=
    fun _ _ _ h A j => leaf_head_keeping stB_ge256 h A (leaf_rest_keeping stB_ge70 h A j)
  exact path_pro_keeping stB e m a he A (path_a_of_keeping leaf e m a he A j20 j30 j40 j288)

/-- The actual bounded machine preserves every output byte absent from the reference stores. -/
theorem resultKeep_of_exec : ∀ e m a, entry m a → bmachine.admissible e m a → KeepsResult e m a :=
  keepResult_of_body stB equalB keepsBody

end Ssz.ARM64.ssz_decode_value
