import SszProofs.ARM64.ssz_decode_value.PathA

/-!
Group (a): `path_a : PathA stB`, no open hypothesis (`CurAt` holds `next` modulo 2^64).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.Contract.DecodeValue

/-- **Group (a)**. -/
theorem path_a : PathA stB := path_a_fit

end Ssz.ARM64.ssz_decode_value
