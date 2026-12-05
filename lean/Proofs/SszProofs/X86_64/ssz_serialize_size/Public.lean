import SszProofs.X86_64.ssz_serialize_size.PubMain
import SszProofs.X86_64.ssz_serialize_size.Final2
import SszProofs.X86_64.ssz_encode_value.PubFinal

namespace Ssz.X86_64.ssz_serialize_size

theorem publicTrace : Ssz.Contract.SerializeSize.spec.PublicTrace machine :=
  public_trace_of_callee ssz_encode_value.equal ssz_encode_value.publicTraceN

end Ssz.X86_64.ssz_serialize_size
