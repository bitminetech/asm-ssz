import SszProofs.RISCV64.MerkleRecBase
import SszProofs.Reference.CallSiteBounds
import SszProofs.Reference.CallSiteLevelRoot2
import SszProofs.Reference.CallSiteLeaf
import SszProofs.Reference.CallSiteProgressiveMeasure
import SszProofs.Reference.CallSiteProgressiveBounds
import SszProofs.Reference.CallSiteProgressiveCalls
import SszReference.Contract.ssz_hash_pair
import SszProofs.RISCV64.ssz_hash_pair.Run

/-! The tight stack bounds, step bounds and measures of the joint induction over `ssz_level_root`,
`ssz_progressive_root`, `ssz_subtree_root` and `ssz_level_leaf` on RISC-V (MerkleRec).

The induction states every member with the stack bound `b` as a PARAMETER, for each `b` from the
TIGHT bound of the node's nesting `l = levelsOf D node` (`tR l = 512 l + 480`, `tP`, `tS`, `tL`: each
96 below `rootStack`, `progStack`, `subStack`, `leafStack` of `CallSite.ProgressiveBounds`) up to the
contract's bound. Loose forms follow by taking `b` larger (`tX_le`). Step bounds:
`ProgressiveBounds.rootStepsP` and kin over the constants `cst` and `KK = 2^64`. -/

namespace Ssz.RISCV64.MerkleRec

open Ssz.Layout
open Ssz.Contract (Isa)
open Ssz.RISCV64.Machine (Bytes)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Proofs.Reference.CallSite.MeasureP (measure4 Fn4)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (rootStack progStack subStack leafStack)
open Ssz.Contract.L0 (cycleFrame deepestCall)

theorem cf_eq : cycleFrame .riscv64 = 512 := rfl
theorem dc_eq : deepestCall .riscv64 = 576 := rfl
theorem fr_eq : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.fRoot .riscv64 = 144 := rfl
theorem fp_eq : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.fProg .riscv64 = 144 := rfl
theorem fs_eq : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.fSub .riscv64 = 128 := rfl

/-- The nesting of the node of each call. -/
def lvR (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) : Nat := levelsOf (descriptorAt m a.desc) a.node
def lvP (m : Bytes) (a : Ssz.Contract.ProgressiveRoot.Args) : Nat := levelsOf (descriptorAt m a.desc) a.node
def lvS (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Nat := levelsOf (descriptorAt m a.desc) a.node
def lvL (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Nat := levelsOf (descriptorAt m a.desc) a.node

/-- The tight stack bounds by nesting `l`: `ssz_level_root`, `ssz_progressive_root`,
`ssz_subtree_root`, `ssz_level_leaf` (frames 144, 144, 128, 96; hash_pair 576, child_level 128). -/
def tR (l : Nat) : Nat := l * 512 + 480
def tP (l : Nat) : Nat := l * 512 + 336
def tS (l : Nat) : Nat := l * 512 + 192
def tL (l : Nat) : Nat := l * 512 + 64

theorem tR_le (l : Nat) : tR l ≤ rootStack .riscv64 l := by
  unfold tR rootStack; rw [cf_eq, dc_eq]; omega
theorem tP_le (l : Nat) : tP l ≤ progStack .riscv64 l := by
  unfold tP progStack rootStack; rw [cf_eq, dc_eq, fr_eq]; omega
theorem tS_le (l : Nat) : tS l ≤ subStack .riscv64 l := by
  unfold tS subStack progStack rootStack; rw [cf_eq, dc_eq, fr_eq, fp_eq]; omega
theorem tL_le (l : Nat) : tL l ≤ leafStack .riscv64 l := by
  unfold tL leafStack subStack progStack rootStack; rw [cf_eq, dc_eq, fr_eq, fp_eq, fs_eq]; omega

/-! The stack obligations of each call edge (callee bound plus own frame at most the caller bound). -/
section
variable {l : Nat}
theorem stackT_root_prog (hl : 1 ≤ l) : 144 + tP l ≤ tR l := by unfold tP tR; omega
theorem stackT_root_sub (hl : 1 ≤ l) : 144 + tS l ≤ tR l := by unfold tS tR; omega
theorem stackT_root_hash (hl : 1 ≤ l) : 144 + 576 ≤ tR l := by unfold tR; omega
theorem stackT_prog_sub (hl : 1 ≤ l) : 144 + tS l ≤ tP l := by unfold tS tP; omega
theorem stackT_prog_hash (hl : 1 ≤ l) : 144 + 576 ≤ tP l := by unfold tP; omega
theorem stackT_sub_leaf (hl : 1 ≤ l) : 128 + tL l ≤ tS l := by unfold tL tS; omega
theorem stackT_sub_hash (hl : 1 ≤ l) : 128 + 576 ≤ tS l := by unfold tS; omega
theorem stackT_leaf_child (hl : 1 ≤ l) : 96 + 128 ≤ tL l := by unfold tL; omega
theorem stackT_leaf_root {l' : Nat} (hl : l' + 1 ≤ l) : 96 + tR l' ≤ tL l := by unfold tR tL; omega
end

theorem root_stackT {m : Bytes} {a : Ssz.Contract.LevelRoot.Args} (he : Ssz.Contract.LevelRoot.entry m a) :
    1 ≤ lvR m a ∧ tR (lvR m a) ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a :=
  ⟨(Ssz.Proofs.Reference.CallSite.Bounds.root_stack .riscv64 he).1,
    Nat.le_trans (tR_le _) (Ssz.Proofs.Reference.CallSite.Bounds.root_stack .riscv64 he).2⟩
theorem prog_stackT {m : Bytes} {a : Ssz.Contract.ProgressiveRoot.Args} (he : Ssz.Contract.ProgressiveRoot.entry m a) :
    1 ≤ lvP m a ∧ tP (lvP m a) ≤ Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 m a :=
  ⟨(Ssz.Proofs.Reference.CallSite.Bounds.prog_stack .riscv64 he).1,
    Nat.le_trans (tP_le _) (Ssz.Proofs.Reference.CallSite.Bounds.prog_stack .riscv64 he).2⟩
theorem sub_stackT {m : Bytes} {a : Ssz.Contract.SubtreeRoot.Args} (he : Ssz.Contract.SubtreeRoot.entry m a) :
    1 ≤ lvS m a ∧ tS (lvS m a) ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a :=
  ⟨(Ssz.Proofs.Reference.CallSite.Bounds.sub_stack .riscv64 he).1,
    Nat.le_trans (tS_le _) (Ssz.Proofs.Reference.CallSite.Bounds.sub_stack .riscv64 he).2⟩
theorem leaf_stackT {m : Bytes} {a : Ssz.Contract.LevelLeaf.Args} (he : Ssz.Contract.LevelLeaf.entry m a) :
    1 ≤ lvL m a ∧ tL (lvL m a) ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a :=
  ⟨(Ssz.Proofs.Reference.CallSite.Bounds.leaf_stack .riscv64 he).1,
    Nat.le_trans (tL_le _) (Ssz.Proofs.Reference.CallSite.Bounds.leaf_stack .riscv64 he).2⟩

/-- Step constants: the instructions of each function outside its callees and loops (generous),
`loop` per leaf turn with up to 64 merges, `afBound` the bound of `ssz_active_fields_word`, `cl` the bound
of `ssz_child_level` (`400 + 5 index + 6 count`, both u64). -/
def afBound : Nat := 13 * 2 ^ 64 + 20

def cst : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.StepConstsP :=
  { root := 57, prog := 1000, sub := 800, leaf := 120, loop := 64 * (ssz_hash_pair.steps + 64) + 400,
    packed := 600, hash := 64, spine := 100, hp := ssz_hash_pair.steps, cl := 400 + 11 * 2 ^ 64, af := afBound }

/-- The leaf bound: a `Level` count is below 2^64. -/
def KK : Nat := 2 ^ 64

def sbRoot (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) : Nat :=
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst KK (lvR m a)
def sbProg (m : Bytes) (a : Ssz.Contract.ProgressiveRoot.Args) : Nat :=
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst KK (lvP m a)
def sbSub (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Nat :=
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds.subStepsP cst KK (lvS m a)
def sbLeaf (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Nat :=
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds.leafStepsP cst KK (lvL m a)

/-- The measures of the four members (`MeasureP.measure4`). -/
def muR (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) : Nat := measure4 (descriptorAt m a.desc) a.node .root
def muP (m : Bytes) (a : Ssz.Contract.ProgressiveRoot.Args) : Nat := measure4 (descriptorAt m a.desc) a.node .progressive
def muS (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Nat := measure4 (descriptorAt m a.desc) a.node .subtree
def muL (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Nat := measure4 (descriptorAt m a.desc) a.node .leaf

/-- The arguments of the child call of `ssz_level_leaf`. -/
def leafRootArgs (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Ssz.Contract.LevelRoot.Args :=
  Ssz.Proofs.Reference.CallSite.LeafCall.lrArgs a (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
    (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).2

end Ssz.RISCV64.MerkleRec
