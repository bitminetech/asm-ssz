import SszProofs.X86_64.ssz_decode_value.Public
import SszProofs.X86_64.ssz_deserialize.Public

namespace Ssz.X86_64.ssz_deserialize

/-- The public trace composes the native measurement and writing calls into the decoder. -/
theorem publicTrace : Ssz.Contract.Deserialize.spec.PublicTrace machine :=
  publicTrace_of_decoders ssz_decode_value.measure_trace
    (fun e₁ e₂ m₁ m₂ a => ssz_decode_value.write_trace m₁ a e₁ e₂ m₂)

end Ssz.X86_64.ssz_deserialize
