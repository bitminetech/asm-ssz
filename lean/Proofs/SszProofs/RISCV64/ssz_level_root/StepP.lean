import SszProofs.RISCV64.ssz_level_root.Main
import SszProofs.RISCV64.MerkleRecSteps

/-! `ssz_level_root` step of the joint induction (`MerkleRec.RootStep`), from `ssz_level_root.step`. -/

namespace Ssz.RISCV64.ssz_level_root

open Ssz.Layout
open Ssz.RISCV64.Machine (Bytes)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

theorem afB_eq : afB = MerkleRec.afBound := rfl

theorem cst_root : MerkleRec.cst.root = 57 := rfl
theorem cst_hp : MerkleRec.cst.hp = ssz_hash_pair.steps := rfl
theorem cst_af : MerkleRec.cst.af = afB := rfl

/-- The step of `ssz_level_root` for the joint induction. -/
theorem rootStep : MerkleRec.RootStep := by
  intro b m a ent hb1 hb2 eqS eqP
  obtain ⟨hl1, -⟩ := MerkleRec.root_stackT ent
  have hv := ent.1.1
  have hl : 1 ≤ levelsOf (descriptorAt m a.desc) a.node := hl1
  have hb1' : MerkleRec.tR (levelsOf (descriptorAt m a.desc) a.node) ≤ b := hb1
  have hb : 144 + 576 ≤ b := by unfold MerkleRec.tR at hb1'; omega
  refine step ent hb hb2 (sbS := MerkleRec.sbSub) eqS (sbP := MerkleRec.sbProg) eqP (sbR := MerkleRec.sbRoot)
    (fun mc r hag => ?_) (fun mc r hag => ?_)
  · have hlv := MerkleRec.levelsOf_agree hv hag a.node
    have := Ssz.Proofs.Reference.CallSite.ProgressiveBounds.steps_root_sub MerkleRec.cst MerkleRec.KK
      (levelsOf (descriptorAt m a.desc) a.node)
    show 57 + Ssz.Proofs.Reference.CallSite.ProgressiveBounds.subStepsP MerkleRec.cst MerkleRec.KK
      (levelsOf (descriptorAt mc a.desc) a.node) + ssz_hash_pair.steps + afB ≤
      Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP MerkleRec.cst MerkleRec.KK
        (levelsOf (descriptorAt m a.desc) a.node)
    rw [hlv]
    rw [cst_root, cst_hp, cst_af] at this
    omega
  · have hlv := MerkleRec.levelsOf_agree hv hag a.node
    have := Ssz.Proofs.Reference.CallSite.ProgressiveBounds.steps_root_prog MerkleRec.cst MerkleRec.KK
      (levelsOf (descriptorAt m a.desc) a.node)
    show 57 + Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP MerkleRec.cst MerkleRec.KK
      (levelsOf (descriptorAt mc a.desc) a.node) + ssz_hash_pair.steps + afB ≤
      Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP MerkleRec.cst MerkleRec.KK
        (levelsOf (descriptorAt m a.desc) a.node)
    rw [hlv]
    rw [cst_root, cst_hp, cst_af] at this
    omega

end Ssz.RISCV64.ssz_level_root
