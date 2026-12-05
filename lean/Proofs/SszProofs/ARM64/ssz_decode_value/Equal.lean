import SszProofs.ARM64.ssz_decode_value.IntClose
import SszProofs.ARM64.ssz_decode_value.PathA2
import SszProofs.ARM64.ssz_decode_value.PathJ8
import SszProofs.ARM64.ssz_decode_value.PathF47J

/-!
`equal` for `ssz_decode_value` on ARM64, with no open hypothesis.

- `equal`: the contract's `Equal` (`spec.Equal .arm64 stB machine`), from group A (`path_a`,
  PathA2), group B (`path_b`, PathJ8) and group F (`path_f_closed`, PathF47J) by `equal_of_ABF`
  (IntClose); groups C, D, E and G and the prologue are proved in the files they come from.
- `equalB`: the bounded contract (`bspec`, `bmachine`, stack grant by frames) from the same
  three groups; `ssz_deserialize` takes it as its hypothesis for its calls.
-/

namespace Ssz.ARM64.ssz_decode_value

open Ssz.Contract.DecodeValue

/-- **`ssz_decode_value` on ARM64.** -/
theorem equal : spec.Equal .arm64 stB machine :=
  equal_of_ABF path_a path_b path_f_closed

/-- The bounded contract (stack grant by frames). -/
theorem equalB : bspec.Equal .arm64 stB bmachine :=
  equalB_of_ABF path_a path_b path_f_closed

end Ssz.ARM64.ssz_decode_value
