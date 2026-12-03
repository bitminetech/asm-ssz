import SszProofs.RISCV64.ssz_decode_value.PathE5

/-! Group E assembled from its three continuations: `E55` (label 55, the empty part),
`EFix` (0x9e2: fixed-size elements after the checks) and `ETab` (0xb00: variable-size
elements after the table checks). -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value

/-- **Group E from its continuations.** -/
theorem groupE_of (H55 : ∀ C, Good C → Is30 C → (nd C).kind ≠ kindContainer → E55 C) (HF : ∀ C, Good C → Is30 C → EFix C)
    (HT : ∀ C, Good C → Is30 C → ETab C) : GroupE := by
  intro C g h30 k1 k2 k3
  have hs := (Good.seqKindE g) h30 k1 k2 k3
  have hkL := (Good.kLgeE g)
  show Outcome C 0x624 (V30 C) (ME C) (decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C)
    (scope C.m C.a) (endAddr C.m C.a) (stA C)) (kL C)
  rw [decPart_elems k1 k2 k3]
  show Outcome C 0x624 (V30 C) (ME C) (vE C) (kL C)
  have P := pre50 g hs
  by_cases hes : (en C).sszSize = 0
  · rcases hs with hv | hl
    · exact (Outcome.pre P (vec60 g h30 hv hes (HT C g h30))).le (by omega)
    · exact (Outcome.pre P (list62 g h30 hl hes (H55 C g h30 k1) (HT C g h30))).le (by omega)
  · exact (Outcome.pre P (fix50 g h30 hs hes (H55 C g h30 k1) (HF C g h30))).le (by omega)

end Ssz.RISCV64.ssz_decode_value.PathE
