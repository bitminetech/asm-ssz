import SszProofs.RISCV64.ssz_serialize.Main
import SszProofs.RISCV64.ssz_encode_value.Main

/-! `ssz_serialize` on RISC-V: `equal` from `equal_of` and the callee's proved
`ssz_encode_value.encAll`. -/

namespace Ssz.RISCV64.ssz_serialize

/-- Section 8, all groups (see `equal_of`), with the callee's statement proved. -/
theorem equal : Ssz.Contract.Serialize.spec.Equal .riscv64 stepBound machine :=
  equal_of ssz_encode_value.encAll

end Ssz.RISCV64.ssz_serialize

