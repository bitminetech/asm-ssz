import SszProofs.X86_64.ssz_serialize.PubMain
import SszProofs.X86_64.ssz_serialize.Final2
import SszProofs.X86_64.ssz_encode_value.PubFinal

namespace Ssz.X86_64.ssz_serialize

theorem publicTrace : Ssz.Contract.Serialize.spec.PublicTrace machine :=
  public_trace_of_callee ssz_encode_value.equal ssz_encode_value.publicTraceN

end Ssz.X86_64.ssz_serialize
