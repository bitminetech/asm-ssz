import SszProofs.X86_64.ssz_decode_value.DecodePubMeasure
import SszProofs.X86_64.ssz_deserialize_size.Closing
import SszProofs.X86_64.ssz_deserialize_size.Public

namespace Ssz.X86_64.ssz_deserialize_size

/-- The actual decoder calls and caller instructions have the same public trace. -/
theorem publicTrace : Ssz.Contract.DeserializeSize.spec.PublicTrace Ssz.X86_64.DeSer.machine :=
  Ssz.X86_64.DeSer.public_trace_of_measure
    (Ssz.X86_64.DeSer.equalB_of_W ssz_decode_value.storesIn
      (ssz_decode_value.equalW_of_body (ssz_decode_value.body_of_paths ssz_decode_value.paths)))
    ssz_decode_value.measure_trace Ssz.X86_64.DeSer.decode_step_bound

end Ssz.X86_64.ssz_deserialize_size
