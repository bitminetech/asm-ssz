import SszProofs.ARM64.MerkleRecCall
import SszProofs.Reference.CallSiteBounds
import SszProofs.Reference.CallSiteLevelRoot2
import SszProofs.Reference.CallSiteSubtree2
import SszProofs.Reference.CallSiteLeaf
import SszProofs.Reference.CallSiteProgressiveBounds
import SszProofs.Reference.CallSiteProgressiveCalls
import SszReference.Contract.ssz_progressive_root
import SszReference.Contract.ssz_active_fields_word

/-!
The machines and bounds of the joint induction over `ssz_level_root`,
`ssz_subtree_root` and `ssz_level_leaf` (MerkleRec).

The induction runs on the contracts with the TIGHT cumulative stack bounds `tR`, `tP`,
`tS`, `tL` of the node's nesting (each 96 below `rootStack`, `progStack`, `subStack`,
`leafStack` of `CallSite.ProgressiveBounds`: a leaf of nesting 1 never calls `ssz_level_root`,
so `tL 1 = 512` is enough) and the transitive callee list `names`; `equalAt_lift` (MerkleRecBase)
lifts the result to the contracts' constant stack bound or to any grant of at least the tight bound
(`ssz_hash_tree_root` calls `ssz_level_root` with 6560 bytes = `tR 12 + 0`). Step bounds: `CallSite.Bounds.rootSteps` and its kin over the
constants `cst` and the leaf bound `K = 2^64` (a `Level` count is a u64).
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (rootStack progStack subStack leafStack)
open Ssz.Contract.L0 (cycleFrame deepestCall)

theorem cf_eq : cycleFrame .arm64 = 512 := rfl
theorem dc_eq : deepestCall .arm64 = 512 := rfl
theorem fr_eq : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.fRoot .arm64 = 144 := rfl
theorem fp_eq : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.fProg .arm64 = 144 := rfl
theorem fs_eq : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.fSub .arm64 = 128 := rfl

/-- Every function a run of one of the three may reach. -/
def names : List String :=
  ["ssz_level_leaf", "ssz_subtree_root", "ssz_level_root", "ssz_progressive_root", "ssz_active_fields_word",
   "ssz_child_level", "ssz_value_level", "ssz_hash_pair", "crypto_sha256"]

def rootArgs (a : LevelRoot.Args) : List Nat := [a.ctx, a.level, a.work, a.out]
def subArgs (a : SubtreeRoot.Args) : List Nat := [a.ctx, a.level, a.range, a.work, a.out]
def leafArgs (a : LevelLeaf.Args) : List Nat := [a.ctx, a.level, a.index, a.work, a.out]
def progArgs (a : ProgressiveRoot.Args) : List Nat := [a.ctx, a.level, a.range, a.work, a.out]

/-- The nesting of the node of each call. -/
abbrev rootLv (m : Bytes) (a : LevelRoot.Args) : Nat := levelsOf (LevelRoot.D m a) a.node
abbrev subLv (m : Bytes) (a : SubtreeRoot.Args) : Nat := levelsOf (SubtreeRoot.D m a) a.node
abbrev leafLv (m : Bytes) (a : LevelLeaf.Args) : Nat := levelsOf (LevelLeaf.D m a) a.node
abbrev progLv (m : Bytes) (a : ProgressiveRoot.Args) : Nat := levelsOf (ProgressiveRoot.D m a) a.node

/-- The tight stack bounds by nesting `l`: `ssz_level_root`, `ssz_progressive_root`,
`ssz_subtree_root`, `ssz_level_leaf` (frames 144, 144, 128, 96; hash_pair 512, child_level 128). -/
def tR (l : Nat) : Nat := l * 512 + 416
def tP (l : Nat) : Nat := l * 512 + 272
def tS (l : Nat) : Nat := l * 512 + 128
def tL (l : Nat) : Nat := l * 512

theorem tR_le (l : Nat) : tR l ≤ rootStack .arm64 l := by
  unfold tR rootStack; rw [cf_eq, dc_eq]; omega
theorem tP_le (l : Nat) : tP l ≤ progStack .arm64 l := by
  unfold tP progStack rootStack; rw [cf_eq, dc_eq, fr_eq]; omega
theorem tS_le (l : Nat) : tS l ≤ subStack .arm64 l := by
  unfold tS subStack progStack rootStack; rw [cf_eq, dc_eq, fr_eq, fp_eq]; omega
theorem tL_le (l : Nat) : tL l ≤ leafStack .arm64 l := by
  unfold tL leafStack subStack progStack rootStack; rw [cf_eq, dc_eq, fr_eq, fp_eq, fs_eq]; omega

/-! The stack obligations of each call edge (callee bound plus own frame at most the caller bound). -/
section
variable {l : Nat}
theorem stackT_root_prog (hl : 1 ≤ l) : 144 + tP l ≤ tR l := by unfold tP tR; omega
theorem stackT_root_sub (hl : 1 ≤ l) : 144 + tS l ≤ tR l := by unfold tS tR; omega
theorem stackT_root_hash (hl : 1 ≤ l) : 144 + 512 ≤ tR l := by unfold tR; omega
theorem stackT_root_active (hl : 1 ≤ l) : 144 + 0 ≤ tR l := by unfold tR; omega
theorem stackT_prog_sub (hl : 1 ≤ l) : 144 + tS l ≤ tP l := by unfold tS tP; omega
theorem stackT_prog_hash (hl : 1 ≤ l) : 144 + 512 ≤ tP l := by unfold tP; omega
theorem stackT_sub_leaf (hl : 1 ≤ l) : 128 + tL l ≤ tS l := by unfold tL tS; omega
theorem stackT_sub_hash (hl : 1 ≤ l) : 128 + 512 ≤ tS l := by unfold tS; omega
theorem stackT_leaf_child (hl : 1 ≤ l) : 96 + 128 ≤ tL l := by unfold tL; omega
theorem stackT_leaf_own (hl : 1 ≤ l) : 96 ≤ tL l := by unfold tL; omega
theorem stackT_leaf_root {l' : Nat} (hl : l' + 1 ≤ l) : 96 + tR l' ≤ tL l := by unfold tR tL; omega
end

theorem root_stackT {m : Bytes} {a : LevelRoot.Args} (he : LevelRoot.entry m a) :
    1 ≤ rootLv m a ∧ tR (rootLv m a) ≤ LevelRoot.spec.stackBound .arm64 m a :=
  ⟨(root_stack .arm64 he).1, Nat.le_trans (tR_le _) (root_stack .arm64 he).2⟩
theorem prog_stackT {m : Bytes} {a : ProgressiveRoot.Args} (he : ProgressiveRoot.entry m a) :
    1 ≤ progLv m a ∧ tP (progLv m a) ≤ ProgressiveRoot.spec.stackBound .arm64 m a :=
  ⟨(prog_stack .arm64 he).1, Nat.le_trans (tP_le _) (prog_stack .arm64 he).2⟩
theorem sub_stackT {m : Bytes} {a : SubtreeRoot.Args} (he : SubtreeRoot.entry m a) :
    1 ≤ subLv m a ∧ tS (subLv m a) ≤ SubtreeRoot.spec.stackBound .arm64 m a :=
  ⟨(sub_stack .arm64 he).1, Nat.le_trans (tS_le _) (sub_stack .arm64 he).2⟩
theorem leaf_stackT {m : Bytes} {a : LevelLeaf.Args} (he : LevelLeaf.entry m a) :
    1 ≤ leafLv m a ∧ tL (leafLv m a) ≤ LevelLeaf.spec.stackBound .arm64 m a :=
  ⟨(leaf_stack .arm64 he).1, Nat.le_trans (tL_le _) (leaf_stack .arm64 he).2⟩

def rootSpec : Spec LevelRoot.Args := withStack LevelRoot.spec (fun m a => tR (rootLv m a)) names
def progSpec : Spec ProgressiveRoot.Args := withStack ProgressiveRoot.spec (fun m a => tP (progLv m a)) names
def subSpec : Spec SubtreeRoot.Args := withStack SubtreeRoot.spec (fun m a => tS (subLv m a)) names
def leafSpec : Spec LevelLeaf.Args := withStack LevelLeaf.spec (fun m a => tL (leafLv m a)) names

def rootM : Machine LevelRoot.Args := machine rootSpec 1216 rootArgs
def subM : Machine SubtreeRoot.Args := machine subSpec 1424 subArgs
def progM : Machine ProgressiveRoot.Args := machine progSpec 1920 progArgs
def leafM : Machine LevelLeaf.Args := machine leafSpec 976 leafArgs

/-- Step constants: own instructions of each function (generous), per leaf turn with up
to 64 merges, and the two leaf callees' bounds (`ssz_hash_pair.stepBound` = 6293,
`ssz_child_level.stepBound` = 120 + 6 × index + 8 × node length, both below 2^64). -/
def cst : Ssz.Proofs.Reference.CallSite.ProgressiveBounds.StepConstsP :=
  { root := 64, prog := 64, sub := 256, leaf := 64, loop := 64 + 64 * (6293 + 32), packed := 256, hash := 32,
    spine := 64, hp := 6293, cl := 120 + 14 * 2 ^ 64, af := 13 * 2 ^ 64 + 9 }

/-- The leaf bound: a `Level` count is below 2^64. -/
def K : Nat := 2 ^ 64

def stRoot (m : Bytes) (a : LevelRoot.Args) : Nat := Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst K (rootLv m a)
def stProg (m : Bytes) (a : ProgressiveRoot.Args) : Nat := Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst K (progLv m a)
def stSub (m : Bytes) (a : SubtreeRoot.Args) : Nat := Ssz.Proofs.Reference.CallSite.ProgressiveBounds.subStepsP cst K (subLv m a)
def stLeaf (m : Bytes) (a : LevelLeaf.Args) : Nat := Ssz.Proofs.Reference.CallSite.ProgressiveBounds.leafStepsP cst K (leafLv m a)

/-! Fields of the induction's contracts, as equations (never by unfolding at use). -/

theorem rootSpec_readable : rootSpec.readable = LevelRoot.readable := rfl
theorem rootSpec_writable : rootSpec.writable = LevelRoot.writable := rfl
theorem rootSpec_result : rootSpec.result = LevelRoot.result := rfl
theorem rootSpec_entry : rootSpec.entry = LevelRoot.entry := rfl
theorem rootSpec_callees : rootSpec.callees = names := rfl
theorem rootSpec_stack (isa : Isa) (m : Bytes) (a : LevelRoot.Args) :
    rootSpec.stackBound isa m a = tR (rootLv m a) := rfl
theorem progSpec_readable : progSpec.readable = ProgressiveRoot.readable := rfl
theorem progSpec_writable : progSpec.writable = ProgressiveRoot.writable := rfl
theorem progSpec_result : progSpec.result = ProgressiveRoot.result := rfl
theorem progSpec_entry : progSpec.entry = ProgressiveRoot.entry := rfl
theorem progSpec_callees : progSpec.callees = names := rfl
theorem progSpec_stack (isa : Isa) (m : Bytes) (a : ProgressiveRoot.Args) :
    progSpec.stackBound isa m a = tP (progLv m a) := rfl
theorem subSpec_readable : subSpec.readable = SubtreeRoot.readable := rfl
theorem subSpec_writable : subSpec.writable = SubtreeRoot.writable := rfl
theorem subSpec_result : subSpec.result = SubtreeRoot.result := rfl
theorem subSpec_entry : subSpec.entry = SubtreeRoot.entry := rfl
theorem subSpec_callees : subSpec.callees = names := rfl
theorem subSpec_stack (isa : Isa) (m : Bytes) (a : SubtreeRoot.Args) :
    subSpec.stackBound isa m a = tS (subLv m a) := rfl
theorem leafSpec_readable : leafSpec.readable = LevelLeaf.readable := rfl
theorem leafSpec_writable : leafSpec.writable = LevelLeaf.writable := rfl
theorem leafSpec_result : leafSpec.result = LevelLeaf.result := rfl
theorem leafSpec_entry : leafSpec.entry = LevelLeaf.entry := rfl
theorem leafSpec_callees : leafSpec.callees = names := rfl
theorem leafSpec_stack (isa : Isa) (m : Bytes) (a : LevelLeaf.Args) :
    leafSpec.stackBound isa m a = tL (leafLv m a) := rfl

end Ssz.ARM64.MerkleRec
