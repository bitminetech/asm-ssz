import SszProofs.RISCV64.ssz_decode_value.PathC4
import SszProofs.RISCV64.ssz_decode_value.PathE12

/-! **Group C closed**: the call hypotheses of `groupCP_of` are the served reference lemmas
(`holds_of_result`, `child_err`, `write_call_fresh` of `DecodeRequests2`), so `groupCP` has no
hypothesis. -/

namespace Ssz.RISCV64.ssz_decode_value

/-- `KidWrite` from `write_call_fresh` (the loop carries `WalkStoresIn`). -/
theorem kidWriteC : KidWrite := fun _ g hw _ _ _ _ hcall si _ _ hs =>
  Ssz.Proofs.Reference.DecodeRequests2.write_call_fresh g.ent hw hcall si hs

/-- **Group C** (label 20, a vector of fixed elements in place), with per-state runs. No hypothesis. -/
theorem groupCP : GroupCP := groupCP_of PathE.holdsOfResult PathE.callErrPos kidWriteC

end Ssz.RISCV64.ssz_decode_value
