import SszProofs.RISCV64.ssz_progressive_root.Main
import SszProofs.RISCV64.MerkleRecSteps

/-! `ssz_progressive_root` step of the joint induction (`MerkleRec.ProgStep`), from
`ssz_progressive_root.step`. -/

namespace Ssz.RISCV64.ssz_progressive_root

open Ssz.Layout
open Ssz.RISCV64.Machine (Bytes)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (subStepsP progStepsP)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

/-- The step of `ssz_progressive_root` for the joint induction. -/
theorem progStep : MerkleRec.ProgStep := by
  intro b m a ent hb1 hb2 eqS
  obtain ⟨hl1, -⟩ := MerkleRec.prog_stackT ent
  have hv := ent.1.1
  have hb1' : MerkleRec.tP (MerkleRec.lvP m a) ≤ b := hb1
  have hb : 144 + 576 ≤ b := by unfold MerkleRec.tP at hb1'; omega
  refine step ent hb hb2 (sbS := MerkleRec.sbSub) eqS (KS := subStepsP MerkleRec.cst MerkleRec.KK (MerkleRec.lvP m a))
    (fun mc r t hag => ?_) (sbP := MerkleRec.sbProg) ?_
  · have hlv := MerkleRec.levelsOf_agree hv hag a.node
    show subStepsP MerkleRec.cst MerkleRec.KK (levelsOf (descriptorAt mc a.desc) a.node) ≤
      subStepsP MerkleRec.cst MerkleRec.KK (MerkleRec.lvP m a)
    rw [hlv]
    exact Nat.le_refl _
  · exact Nat.le_of_eq rfl

end Ssz.RISCV64.ssz_progressive_root
