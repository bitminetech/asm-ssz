import SszProofs.ARM64.ssz_decode_value.IntGroups
import SszProofs.ARM64.ssz_decode_value.IntA
import SszProofs.ARM64.ssz_decode_value.ProDone
import SszProofs.ARM64.ssz_decode_value.PathG2

/-!
The closing theorems of `ssz_decode_value` on ARM64 with groups A, B and F as the only
inputs (the `stB` of Paths.lean).

- Group A: `PathA stB` (the statement of Paths.lean; `an_of_a` turns it into `PathAN`).
- Group B: `PathBN stB` (PathsN.lean: label 31 with at most 48 events).
- Group F: `PathF stB` (the statement of Paths.lean).
- Proved here or before: `path_pro`, `path_c`, `path_dN`, `path_e'`, `path_g`, `NestFit`.
- `equal_of_ABF`: the contract's `Equal` (constant stack grant); `equalB_of_ABF`: the
  bounded contract `bspec` (stack grant by frames), for callers with less stack.
-/

namespace Ssz.ARM64.ssz_decode_value

open Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue

theorem nestFitI : NestFit := fun m a he hpl => Ssz.Proofs.Reference.DecodeRequests.nest_fit m a he hpl

theorem pathsN_of_ABF (pa : PathA stB) (pb : PathBN stB) (pf : PathF stB) : PathsN stB :=
  ⟨path_pro stB, an_of_a nestFitI pa, pb, path_c, path_dN, path_e', pf, path_g⟩

/-- **`ssz_decode_value` on ARM64** from groups A, B and F. -/
theorem equal_of_ABF (pa : PathA stB) (pb : PathBN stB) (pf : PathF stB) : spec.Equal .arm64 stB machine :=
  equal_of_pathsN (pathsN_of_ABF pa pb pf)

/-- The bounded contract (`bspec`, `bmachine`) from groups A, B and F. -/
theorem equalB_of_ABF (pa : PathA stB) (pb : PathBN stB) (pf : PathF stB) :
    bspec.Equal .arm64 stB bmachine :=
  equalB_of_pathsN (pathsN_of_ABF pa pb pf)

end Ssz.ARM64.ssz_decode_value
