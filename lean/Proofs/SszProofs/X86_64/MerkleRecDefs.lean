import SszProofs.X86_64.MerkleRecMachines
import SszProofs.Reference.CallSiteBounds
import SszProofs.Reference.CallSiteLevelRoot2
import SszProofs.Reference.CallSiteSubtree2
import SszProofs.Reference.CallSiteLeaf
import SszProofs.Reference.CallSiteProgressiveBounds
import SszProofs.Reference.CallSiteProgressiveMeasure
import SszProofs.Reference.CallSiteProgressiveCalls
import SszProofs.Reference.FrameMerkle
import SszProofs.Reference.MerkleWalkBounds
import SszReference.Contract.ssz_progressive_root
import SszReference.Contract.ssz_active_fields_word

set_option linter.unusedVariables false

/-!
The machines and bounds of the joint induction over `ssz_level_root`, `ssz_progressive_root`,
`ssz_subtree_root` and `ssz_level_leaf` on x86-64 (MerkleRec).

The induction runs on the contracts `withBC` with the TIGHT cumulative stack bounds `tR`, `tP`,
`tS`, `tL` of the node's nesting `ℓ = levelsOf D node` (each 64 below `rootStack`, `progStack`,
`subStack`, `leafStack` of `CallSite.ProgressiveBounds`: a leaf of nesting 1 never calls
`ssz_level_root`, so `tL 1 = 576` is enough) and the transitive callee list `closure`
(MerkleRecBound). `equalAt_mono` (MerkleRecBound) lifts the result to the contract's constant
stack bound or to any larger grant. Step bounds: `ProgressiveBounds.rootStepsP` and its kin over
the constants `cst` and the leaf bound `K = 2^64` (a `Level` count and an index are u64 words).
-/

namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (rootStack progStack subStack leafStack)

theorem cf_eq : cycleFrame .x86_64 = 432 := rfl
theorem dc_eq : deepestCall .x86_64 = 576 := rfl
theorem fr_eq : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.fRoot .x86_64 = 112 := rfl
theorem fp_eq : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.fProg .x86_64 = 128 := rfl
theorem fs_eq : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.fSub .x86_64 = 128 := rfl

/-- The nesting of the node of each call. -/
abbrev rootLv (m : Bytes) (a : LevelRoot.Args) : Nat := levelsOf (LevelRoot.D m a) a.node
abbrev subLv (m : Bytes) (a : SubtreeRoot.Args) : Nat := levelsOf (SubtreeRoot.D m a) a.node
abbrev leafLv (m : Bytes) (a : LevelLeaf.Args) : Nat := levelsOf (LevelLeaf.D m a) a.node
abbrev progLv (m : Bytes) (a : ProgressiveRoot.Args) : Nat := levelsOf (ProgressiveRoot.D m a) a.node

/-- The tight stack bounds by nesting `l`: `ssz_level_root`, `ssz_progressive_root`,
`ssz_subtree_root`, `ssz_level_leaf` (frames 112, 128, 128, 64; hash_pair 576, child_level 104). -/
def tR (l : Nat) : Nat := l * 432 + 512
def tP (l : Nat) : Nat := l * 432 + 400
def tS (l : Nat) : Nat := l * 432 + 272
def tL (l : Nat) : Nat := l * 432 + 144

theorem tR_le (l : Nat) : tR l ≤ rootStack .x86_64 l := by
  unfold tR rootStack; rw [cf_eq, dc_eq]; omega
theorem tP_le (l : Nat) : tP l ≤ progStack .x86_64 l := by
  unfold tP progStack rootStack; rw [cf_eq, dc_eq, fr_eq]; omega
theorem tS_le (l : Nat) : tS l ≤ subStack .x86_64 l := by
  unfold tS subStack progStack rootStack; rw [cf_eq, dc_eq, fr_eq, fp_eq]; omega
theorem tL_le (l : Nat) : tL l ≤ leafStack .x86_64 l := by
  unfold tL leafStack subStack progStack rootStack; rw [cf_eq, dc_eq, fr_eq, fp_eq, fs_eq]; omega

/-! The stack obligations of each call edge (callee bound plus own frame at most the caller bound). -/
section
variable {l : Nat}
theorem stackT_root_prog (hl : 1 ≤ l) : 112 + tP l ≤ tR l := by unfold tP tR; omega
theorem stackT_root_sub (hl : 1 ≤ l) : 112 + tS l ≤ tR l := by unfold tS tR; omega
theorem stackT_root_hash (hl : 1 ≤ l) : 112 + 576 ≤ tR l := by unfold tR; omega
theorem stackT_root_active (hl : 1 ≤ l) : 112 + 8 ≤ tR l := by unfold tR; omega
theorem stackT_prog_sub (hl : 1 ≤ l) : 128 + tS l ≤ tP l := by unfold tS tP; omega
theorem stackT_prog_hash (hl : 1 ≤ l) : 128 + 576 ≤ tP l := by unfold tP; omega
theorem stackT_sub_leaf (hl : 1 ≤ l) : 128 + tL l ≤ tS l := by unfold tL tS; omega
theorem stackT_sub_hash (hl : 1 ≤ l) : 128 + 576 ≤ tS l := by unfold tS; omega
theorem stackT_leaf_child (hl : 1 ≤ l) : 64 + 104 ≤ tL l := by unfold tL; omega
theorem stackT_leaf_own (hl : 1 ≤ l) : 64 ≤ tL l := by unfold tL; omega
theorem stackT_leaf_root {l' : Nat} (hl : l' + 1 ≤ l) : 64 + tR l' ≤ tL l := by unfold tR tL; omega
end

/-- The tight stack bound of each function as a function of the entry. -/
def bRoot (m : Bytes) (a : LevelRoot.Args) : Nat := tR (rootLv m a)
def bProg (m : Bytes) (a : ProgressiveRoot.Args) : Nat := tP (progLv m a)
def bSub (m : Bytes) (a : SubtreeRoot.Args) : Nat := tS (subLv m a)
def bLeaf (m : Bytes) (a : LevelLeaf.Args) : Nat := tL (leafLv m a)

theorem root_stackT {m : Bytes} {a : LevelRoot.Args} (he : LevelRoot.entry m a) :
    1 ≤ rootLv m a ∧ bRoot m a ≤ LevelRoot.spec.stackBound .x86_64 m a :=
  ⟨(root_stack .x86_64 he).1, Nat.le_trans (tR_le _) (root_stack .x86_64 he).2⟩
theorem prog_stackT {m : Bytes} {a : ProgressiveRoot.Args} (he : ProgressiveRoot.entry m a) :
    1 ≤ progLv m a ∧ bProg m a ≤ ProgressiveRoot.spec.stackBound .x86_64 m a :=
  ⟨(prog_stack .x86_64 he).1, Nat.le_trans (tP_le _) (prog_stack .x86_64 he).2⟩
theorem sub_stackT {m : Bytes} {a : SubtreeRoot.Args} (he : SubtreeRoot.entry m a) :
    1 ≤ subLv m a ∧ bSub m a ≤ SubtreeRoot.spec.stackBound .x86_64 m a :=
  ⟨(sub_stack .x86_64 he).1, Nat.le_trans (tS_le _) (sub_stack .x86_64 he).2⟩
theorem leaf_stackT {m : Bytes} {a : LevelLeaf.Args} (he : LevelLeaf.entry m a) :
    1 ≤ leafLv m a ∧ bLeaf m a ≤ LevelLeaf.spec.stackBound .x86_64 m a :=
  ⟨(leaf_stack .x86_64 he).1, Nat.le_trans (tL_le _) (leaf_stack .x86_64 he).2⟩

/-- Step constants: own instructions of each function outside its callees and loops (generous),
per leaf turn of `ssz_subtree_root` with up to 64 merges, and the callees' bounds:
`ssz_hash_pair.stepBound = 38 + callSteps 64`; `ssz_child_level.stepBound =
120 + 5 * idx + 9 * count` and `ssz_active_fields_word.stepBound = 13 * count + 12` with `idx` and
`count` below 2^64. -/
def cst : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.StepConstsP :=
  { root := 256, prog := 256, sub := 512, leaf := 512,
    loop := 64 + 64 * (38 + Crypto.X86_64.callSteps 64 + 64), packed := 1024, hash := 64,
    spine := 1024, hp := 38 + Crypto.X86_64.callSteps 64,
    cl := 200 + 20 * 2 ^ 64, af := 13 * 2 ^ 64 + 12 }

/-- The leaf bound: an index and a count are u64 words. -/
def K : Nat := 2 ^ 64

open Ssz.Proofs.Reference.CallSite.ProgressiveBounds in
def stRoot (m : Bytes) (a : LevelRoot.Args) : Nat := rootStepsP cst K (rootLv m a)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds in
def stProg (m : Bytes) (a : ProgressiveRoot.Args) : Nat := progStepsP cst K (progLv m a)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds in
def stSub (m : Bytes) (a : SubtreeRoot.Args) : Nat := subStepsP cst K (subLv m a)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds in
def stLeaf (m : Bytes) (a : LevelLeaf.Args) : Nat := leafStepsP cst K (leafLv m a)

/-- The contracts and machines of the induction. -/
def rootSpec : Ssz.Contract.Spec LevelRoot.Args := withBC LevelRoot.spec bRoot
def progSpec : Ssz.Contract.Spec ProgressiveRoot.Args := withBC ProgressiveRoot.spec bProg
def subSpec : Ssz.Contract.Spec SubtreeRoot.Args := withBC SubtreeRoot.spec bSub
def leafSpec : Ssz.Contract.Spec LevelLeaf.Args := withBC LevelLeaf.spec bLeaf

def rootM : Ssz.Contract.Machine LevelRoot.Args := Root.machineAt bRoot
def progM : Ssz.Contract.Machine ProgressiveRoot.Args := Prog.machineAt bProg
def subM : Ssz.Contract.Machine SubtreeRoot.Args := Sub.machineAt bSub
def leafM : Ssz.Contract.Machine LevelLeaf.Args := Leaf.machineAt bLeaf

/-! ## Nesting and measure under descriptor agreement -/

theorem levelsOf_same {D D' : Descriptor} (hD : Ssz.Proofs.Reference.Frame.DescSame D D') (i : Nat) :
    levelsOf D' i = levelsOf D i := by
  unfold levelsOf; rw [Ssz.Proofs.Reference.Frame.info_same hD, Ssz.Proofs.Reference.Frame.fuel_same hD]

theorem measure4_same {D D' : Descriptor} (hD : Ssz.Proofs.Reference.Frame.DescSame D D') (i : Nat)
    (f : Ssz.Proofs.Reference.CallSite.MeasureP.Fn4) :
    Ssz.Proofs.Reference.CallSite.MeasureP.measure4 D' i f = Ssz.Proofs.Reference.CallSite.MeasureP.measure4 D i f := by
  unfold Ssz.Proofs.Reference.CallSite.MeasureP.measure4; rw [Ssz.Proofs.Reference.Frame.workNeed_same hD]

theorem u64_lt (m : Bytes) (p : Nat) : u64At m p < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

end Ssz.X86_64.MerkleRec
