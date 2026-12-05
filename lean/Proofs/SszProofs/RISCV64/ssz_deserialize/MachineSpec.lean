import SszProofs.RISCV64.ssz_deserialize.Facts
import SszProofs.RISCV64.ssz_deserialize_size.Dec

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize

/-- The LP64D contract machine of the RISC-V deserializer. -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_deserialize args bound readable writable

/-- Local setup and teardown, two decoder calls, and the output-clearing loop. -/
def stepBound (m : Bytes) (a : Args) : Nat :=
  250 + 2 * ssz_decode_value.stepsFor 22 + 5 * valueExtent m a

end Ssz.RISCV64.ssz_deserialize
