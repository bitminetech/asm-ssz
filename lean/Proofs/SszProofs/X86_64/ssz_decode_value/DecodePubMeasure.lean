import SszProofs.X86_64.ssz_decode_value.DecodePubVariableJoin
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableChildren
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsBodyLoop
import SszProofs.X86_64.ssz_decode_value.Main

namespace Ssz.X86_64.ssz_decode_value

private theorem measured_functional :
    specW.Equal .x86_64 stepBound machineW :=
  equalW_of_body (body_of_paths paths)

theorem measure_trace : Ssz.X86_64.DeSer.DecodeMeasureTrace :=
  DecodePub.measure_trace_of_variable_children_and_container measured_functional
    (DecodePub.variable_children measured_functional)
    (fun _ _ ih => DecodePub.container_variable measured_functional ih)

end Ssz.X86_64.ssz_decode_value
