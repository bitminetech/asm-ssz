import SszProofs.ARM64.ssz_decode_value.KeepE2
import SszProofs.ARM64.ssz_decode_value.KeepE4
import SszProofs.ARM64.ssz_decode_value.KeepE5
import SszProofs.ARM64.ssz_decode_value.KeepE55
import SszProofs.ARM64.ssz_decode_value.KeepE6568
import SszProofs.ARM64.ssz_decode_value.KeepE6916

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.Contract.DecodeValue

theorem path_e_keeping (en' : ErrNZ) (cs : CallStores) :
    ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → KeepIH m a →
      J288K stB e m a → J50K stB e m a := by
  intro e m a he adm ih keep j288
  have hB := stB_big
  have j55 := pe55_keeping partBase hB he adm j288
  exact pe_head_keeping hB he adm j55 (pe6568_keeping en' cs he adm ih keep j288)
    (pe_var_keeping hB he adm j55 (pe_chk_keeping hB he adm (pe6916_keeping en' cs he adm ih keep j288)))

end Ssz.ARM64.ssz_decode_value
