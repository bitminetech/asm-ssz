import SszProofs.X86_64.ssz_decode_value.Main
import SszProofs.X86_64.ssz_deserialize_size.Final
import SszProofs.X86_64.ssz_deserialize_size.Witness

namespace Ssz.X86_64.ssz_deserialize_size

/-- The native caller uses the decoder at the bounded recursive stack grant. -/
theorem equal : Ssz.Contract.DeserializeSize.spec.Equal .x86_64
    Ssz.X86_64.DeSer.stepBound Ssz.X86_64.DeSer.machine :=
  Ssz.X86_64.DeSer.equal_of_decode_paths ssz_decode_value.paths

namespace Witness

theorem nonvacuous : ∃ e m a, Ssz.Contract.DeserializeSize.spec.entry m a ∧
    Ssz.X86_64.DeSer.machine.admissible e m a :=
  Ssz.X86_64.DeSer.Witness.nonvacuous

end Witness
end Ssz.X86_64.ssz_deserialize_size
