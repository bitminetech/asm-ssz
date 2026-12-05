import SszProofs.RISCV64.ssz_decode_value.PubA5

/-! The callee statement at every stack bound that holds its frames (`DecAll`), derived from the
decode path groups. -/

namespace Ssz.RISCV64.ssz_deserialize_size

theorem decAll : ssz_decode_value.DecAll :=
  ssz_decode_value.decAll

end Ssz.RISCV64.ssz_deserialize_size
