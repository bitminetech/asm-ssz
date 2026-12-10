import SszProofs.X86_64.ssz_build_proof.MixBlocks
import SszProofs.X86_64.MerkleRecMain

/-! The step bounds of the callee of `ssz_build_proof` by nesting `l`: `subS` for
`ssz_subtree_root`, `progS` for `ssz_progressive_root` (`MerkleRecDefs.stSub`, `stProg`), and
their monotonicity. -/
namespace Ssz.X86_64.ssz_build_proof
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds

/-- The step bound of `ssz_subtree_root` on a node of nesting `l`. -/
def subS (l : Nat) : Nat := subStepsP MerkleRec.cst MerkleRec.K l
/-- The step bound of `ssz_progressive_root` on a node of nesting `l`. -/
def progS (l : Nat) : Nat := progStepsP MerkleRec.cst MerkleRec.K l

theorem leafS_mono' {l l' : Nat} (h : l ≤ l') : leafStepsP MerkleRec.cst MerkleRec.K l ≤ leafStepsP MerkleRec.cst MerkleRec.K l' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (leafStepsP_mono _ _ _)

theorem subS_mono {l l' : Nat} (h : l ≤ l') : subS l ≤ subS l' :=
  subBody_mono _ _ (leafS_mono' h)

theorem progS_mono {l l' : Nat} (h : l ≤ l') : progS l ≤ progS l' :=
  progBody_mono _ _ (leafS_mono' h)

end Ssz.X86_64.ssz_build_proof
