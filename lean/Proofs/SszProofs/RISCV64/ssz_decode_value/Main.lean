import SszProofs.RISCV64.ssz_decode_value.PathB10
import SszProofs.RISCV64.ssz_decode_value.PathC5
import SszProofs.RISCV64.ssz_decode_value.PathD4
import SszProofs.RISCV64.ssz_decode_value.PathE18
import SszProofs.RISCV64.ssz_decode_value.PathF9
import SszProofs.RISCV64.ssz_decode_value.PathsP

/-! The RISC-V `ssz_decode_value` `equal` theorem.

The path groups B (ByteList and BitList), C (vectors), D (containers with a nested
descriptor), E (the remaining kind 30 values) and F (kind 40 containers) are each proved
without a hypothesis (`groupBP`, `groupCP`, `groupDP`, `PathE.groupE`, `groupFP`); group A
(`groupAP`, the leaf and the dispatch) is proved in PathsP.lean, and `equal_of_pathsBF`
joins them. -/

namespace Ssz.RISCV64.ssz_decode_value

open Ssz.Contract.DecodeValue

/-- Every admissible entry that meets the contract's entry conditions: the modeled call
terminates, and every run matches the contract (result, writes, reads, stack bound, step
bound, callees, return). The machine is the one with stack bound `bound` (24 frames). -/
theorem equal : spec.Equal .riscv64 stepBound machine :=
  equal_of_pathsBF groupBP groupCP groupDP PathE.groupE groupFP

end Ssz.RISCV64.ssz_decode_value
