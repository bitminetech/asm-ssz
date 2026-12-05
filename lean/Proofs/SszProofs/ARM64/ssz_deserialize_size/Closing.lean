import SszProofs.ARM64.ssz_deserialize_size.Equal
import SszProofs.ARM64.ssz_decode_value.Equal
import SszProofs.ARM64.ssz_decode_value.IntFacts

/-!
`ssz_deserialize_size` on ARM64, closed: `equal_of` applied to the proved `ssz_decode_value`
(`equalB`, the bounded form, and `errNZ`).
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Ssz.Contract Ssz.Contract.DeserializeSize

/-- **`ssz_deserialize_size` meets its contract on ARM64.** -/
theorem equal : spec.Equal .arm64 stepBound machine :=
  equal_of Ssz.ARM64.ssz_decode_value.equalB Ssz.ARM64.ssz_decode_value.errNZ

end Ssz.ARM64.ssz_deserialize_size
