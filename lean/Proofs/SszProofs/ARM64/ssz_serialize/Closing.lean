import SszProofs.ARM64.ssz_serialize.Equal
import SszProofs.ARM64.ssz_serialize.PubFinal
import SszProofs.ARM64.ssz_encode_value.PubFinal

namespace Ssz.ARM64.ssz_serialize

theorem equal : Ssz.Contract.Serialize.spec.Equal .arm64 stepBound machine :=
  equal_of_enc ssz_encode_value.equal

theorem publicTrace : Ssz.Contract.Serialize.spec.PublicTrace machine :=
  public_trace_of_rdN ssz_encode_value.equal ssz_encode_value.publicEvents

end Ssz.ARM64.ssz_serialize
