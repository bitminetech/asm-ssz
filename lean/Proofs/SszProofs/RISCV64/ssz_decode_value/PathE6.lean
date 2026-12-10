import SszProofs.RISCV64.ssz_decode_value.PathE5

/-! Group E assembled from its three continuations: `E55` (label 55, the empty part),
`EFix` (0x1a2e: fixed-size elements after the checks) and `ETab` (0x1b50: variable-size
elements after the table checks). -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value

/-- Group E with per-state runs (the child calls of loops 52 and 68 need them, as in
`GroupDP`). -/
def GroupEP : Prop := ∀ C, Good C → Is30 C → (nd C).kind ≠ kindContainer →
  (nd C).kind ≠ kindByteList → (nd C).kind ≠ kindBitList → Out30P C (kL C)

/-- **Group E from its continuations.** -/
theorem groupE_of (H55 : ∀ C, Good C → Is30 C → (nd C).kind ≠ kindContainer → E55 C) (HF : ∀ C, Good C → Is30 C → EFix C)
    (HT : ∀ C, Good C → Is30 C → ETab C) : GroupEP := by
  intro C g h30 k1 k2 k3
  have hs := (Good.seqKindE g) h30 k1 k2 k3
  have hkL := (Good.kLgeE g)
  show OutcomeP C 0x1668 (V30 C) (ME C) (decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C)
    (scope C.m C.a) (endAddr C.m C.a) (stA C)) (kL C)
  rw [decPart_elems g k1 k2 k3]
  show OutcomeP C 0x1668 (V30 C) (ME C) (vE C) (kL C)
  have P := pre50 g hs
  by_cases hes : (en C).sszSize = 0
  · rcases hs with hv | hl
    · exact (OutcomeP.preE P (vec60 g h30 hv hes (HT C g h30))).leE (by omega)
    · exact (OutcomeP.preE P (list62 g h30 hl hes (H55 C g h30 k1) (HT C g h30))).leE (by omega)
  · exact (OutcomeP.preE P (fix50 g h30 hs hes (H55 C g h30 k1) (HF C g h30))).leE (by omega)

end Ssz.RISCV64.ssz_decode_value.PathE
