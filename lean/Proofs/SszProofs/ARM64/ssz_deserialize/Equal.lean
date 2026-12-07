import SszProofs.ARM64.ssz_decode_value.Keep
import SszProofs.ARM64.ssz_deserialize.WriteClose

namespace Ssz.ARM64.ssz_deserialize

open Ssz.Contract.Deserialize

/-- The ARM64 deserializer implements the reference with the exact instruction bound. -/
theorem equal : spec.Equal .arm64 stepBound machine :=
  equal_of_keep Ssz.ARM64.ssz_decode_value.resultKeep_of_exec

end Ssz.ARM64.ssz_deserialize
