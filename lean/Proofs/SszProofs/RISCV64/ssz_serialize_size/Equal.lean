import SszProofs.RISCV64.ssz_serialize_size.Main
import SszProofs.RISCV64.ssz_encode_value.Main

/-! `ssz_serialize_size` on RISC-V: `equal` from `equal_of` and the callee's proved
`ssz_encode_value.encAll`. -/

namespace Ssz.RISCV64.ssz_serialize_size

/-- Section 8, all groups (see `equal_of`), with the callee's statement proved. -/
theorem equal : Ssz.Contract.SerializeSize.spec.Equal .riscv64 stepBound machine :=
  equal_of ssz_encode_value.encAll

end Ssz.RISCV64.ssz_serialize_size

