import SszProofs.ARM64.ssz_decode_value.PathF47I
import SszProofs.ARM64.ssz_decode_value.IntFacts

/-!
Group (f) closed: `path_f_closed : PathF stB`, no other open hypothesis (`ErrNZ` and
`CallStores` are `IntFacts.errNZ` and `IntFacts.callStores`).
-/

namespace Ssz.ARM64.ssz_decode_value

theorem path_f_closed : PathF stB :=
  path_f47 errNZ callStores (path47 errNZ callStores)

end Ssz.ARM64.ssz_decode_value
