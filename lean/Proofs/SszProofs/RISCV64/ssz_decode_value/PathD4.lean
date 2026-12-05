import SszProofs.RISCV64.ssz_decode_value.PathD3
import SszProofs.RISCV64.ssz_decode_value.PathE12

/-! **Group D closed**: `groupD` takes `HoldsOfResult` and `CallErrPos`; both are served by
`DecodeRequests2` (`PathE.holdsOfResult`, `PathE.callErrPos`). -/

namespace Ssz.RISCV64.ssz_decode_value

/-- **Group D** (label 30, a container in a part), with per-state runs. No hypothesis. -/
theorem groupDP : GroupDP := groupD PathE.holdsOfResult PathE.callErrPos

end Ssz.RISCV64.ssz_decode_value
