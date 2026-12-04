import SszProofs.RISCV64.ssz_serialize.PubMain
import SszProofs.RISCV64.ssz_encode_value.Main

/-! `ssz_serialize` on RISC-V: `public_trace` from `public_trace_of` and the callee's proved
`ssz_encode_value.encAll`. -/

namespace Ssz.RISCV64.ssz_serialize

/-- Section 8, confidentiality: two runs from entries with the same public state and the same
readable bytes have the same reads, writes, calls and step count. -/
theorem public_trace : Ssz.Contract.Serialize.spec.PublicTrace machine :=
  public_trace_of ssz_encode_value.encAll

end Ssz.RISCV64.ssz_serialize
