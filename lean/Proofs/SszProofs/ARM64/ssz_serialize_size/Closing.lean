import SszProofs.ARM64.ssz_serialize_size.Equal
import SszProofs.ARM64.ssz_serialize_size.PubBridge
import SszProofs.ARM64.ssz_encode_value.PubFinal

namespace Ssz.ARM64.ssz_serialize_size

theorem equal : Ssz.Contract.SerializeSize.spec.Equal .arm64 stepBound machine :=
  equal_of_enc ssz_encode_value.equal

theorem publicTrace : Ssz.Contract.SerializeSize.spec.PublicTrace machine :=
  public_trace_of_rdN ssz_encode_value.equal ssz_encode_value.publicEvents

end Ssz.ARM64.ssz_serialize_size
