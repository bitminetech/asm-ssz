import SszProofs.RISCV64.ssz_serialize.PubMain
import SszProofs.RISCV64.ssz_encode_value.Main

/-! `ssz_serialize` on RISC-V: `public_trace` from `public_trace_of`, the callee's proved
`ssz_encode_value.equal` and its trace statement (the `TraceAt` half of
`ssz_encode_value.encAll` at the contract machine). -/

namespace Ssz.RISCV64.ssz_serialize

/-- The callee's trace statement at the contract machine, from `encAll`. -/
theorem encTr : EncTr := fun m a ent =>
  (ssz_encode_value.encAll ssz_encode_value.bound m a ent
    (by have := ssz_encode_value.levels_le ent; unfold ssz_encode_value.frameBytes ssz_encode_value.bound; omega)
    le_rfl).2

/-- Section 8, confidentiality: two runs from entries with the same public state and the same
readable bytes have the same reads, writes, calls and step count. -/
theorem public_trace : Ssz.Contract.Serialize.spec.PublicTrace machine :=
  public_trace_of ssz_encode_value.equal encTr

end Ssz.RISCV64.ssz_serialize
