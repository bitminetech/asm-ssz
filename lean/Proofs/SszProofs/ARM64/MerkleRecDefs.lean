import SszProofs.ARM64.MerkleRecCall
import SszProofs.ARM64.ssz_hash_pair.Equal
import SszProofs.ARM64.ssz_child_level.Equal
import SszProofs.Reference.CallSiteBounds
import SszProofs.Reference.CallSiteLevelRoot2
import SszProofs.Reference.CallSiteSubtree2
import SszProofs.Reference.CallSiteLeaf

/-!
The machines and bounds of the joint induction over `ssz_level_root`,
`ssz_subtree_root` and `ssz_level_leaf` (MerkleRec).

The induction runs on the contracts with the cumulative stack bounds of
`CallSite.Bounds` (`rootStack`, `subStack`, `leafStack` of the node's levels) and the
transitive callee list `names`; `equalAt_lift` lifts the result to the contracts'
constant stack bound. Step bounds: `CallSite.Bounds.rootSteps` and its kin over the
constants `cst` and the leaf bound `K = 2^64` (a `Level` count is a u64).
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

/-- Every function a run of one of the three may reach. -/
def names : List String :=
  ["ssz_level_leaf", "ssz_subtree_root", "ssz_level_root", "ssz_child_level", "ssz_value_level",
   "ssz_hash_pair", "crypto_sha256"]

def rootArgs (a : LevelRoot.Args) : List Nat := [a.ctx, a.level, a.work, a.out]
def subArgs (a : SubtreeRoot.Args) : List Nat := [a.ctx, a.level, a.range, a.work, a.out]
def leafArgs (a : LevelLeaf.Args) : List Nat := [a.ctx, a.level, a.index, a.work, a.out]

/-- The nesting of the node of each call. -/
abbrev rootLv (m : Bytes) (a : LevelRoot.Args) : Nat := levelsOf (LevelRoot.D m a) a.node
abbrev subLv (m : Bytes) (a : SubtreeRoot.Args) : Nat := levelsOf (SubtreeRoot.D m a) a.node
abbrev leafLv (m : Bytes) (a : LevelLeaf.Args) : Nat := levelsOf (LevelLeaf.D m a) a.node

def rootSpec : Spec LevelRoot.Args := withStack LevelRoot.spec (fun m a => rootStack .arm64 (rootLv m a)) names
def subSpec : Spec SubtreeRoot.Args := withStack SubtreeRoot.spec (fun m a => subStack .arm64 (subLv m a)) names
def leafSpec : Spec LevelLeaf.Args := withStack LevelLeaf.spec (fun m a => leafStack .arm64 (leafLv m a)) names

def rootM : Machine LevelRoot.Args := machine rootSpec 5760 rootArgs
def subM : Machine SubtreeRoot.Args := machine subSpec 5920 subArgs
def leafM : Machine LevelLeaf.Args := machine leafSpec 5536 leafArgs

/-- Step constants: own instructions of each function (generous), per leaf turn with up
to 64 merges, and the two leaf callees' bounds (`ssz_hash_pair.stepBound` = 6293,
`ssz_child_level.stepBound` = 110 + 6 × index, index below 2^64). -/
def cst : StepConsts :=
  { root := 64, sub := 256, leaf := 64, loop := 64 + 64 * (6293 + 32), packed := 256, hash := 32,
    hp := 6293, cl := 110 + 6 * 2 ^ 64 }

/-- The leaf bound: a `Level` count is below 2^64. -/
def K : Nat := 2 ^ 64

def stRoot (m : Bytes) (a : LevelRoot.Args) : Nat := rootSteps cst K (rootLv m a)
def stSub (m : Bytes) (a : SubtreeRoot.Args) : Nat := subSteps cst K (subLv m a)
def stLeaf (m : Bytes) (a : LevelLeaf.Args) : Nat := leafSteps cst K (leafLv m a)

/-! Fields of the induction's contracts, as equations (never by unfolding at use). -/

theorem rootSpec_readable : rootSpec.readable = LevelRoot.readable := rfl
theorem rootSpec_writable : rootSpec.writable = LevelRoot.writable := rfl
theorem rootSpec_result : rootSpec.result = LevelRoot.result := rfl
theorem rootSpec_entry : rootSpec.entry = LevelRoot.entry := rfl
theorem rootSpec_callees : rootSpec.callees = names := rfl
theorem rootSpec_stack (isa : Isa) (m : Bytes) (a : LevelRoot.Args) :
    rootSpec.stackBound isa m a = rootStack .arm64 (rootLv m a) := rfl
theorem subSpec_readable : subSpec.readable = SubtreeRoot.readable := rfl
theorem subSpec_writable : subSpec.writable = SubtreeRoot.writable := rfl
theorem subSpec_result : subSpec.result = SubtreeRoot.result := rfl
theorem subSpec_entry : subSpec.entry = SubtreeRoot.entry := rfl
theorem subSpec_callees : subSpec.callees = names := rfl
theorem subSpec_stack (isa : Isa) (m : Bytes) (a : SubtreeRoot.Args) :
    subSpec.stackBound isa m a = subStack .arm64 (subLv m a) := rfl
theorem leafSpec_readable : leafSpec.readable = LevelLeaf.readable := rfl
theorem leafSpec_writable : leafSpec.writable = LevelLeaf.writable := rfl
theorem leafSpec_result : leafSpec.result = LevelLeaf.result := rfl
theorem leafSpec_entry : leafSpec.entry = LevelLeaf.entry := rfl
theorem leafSpec_callees : leafSpec.callees = names := rfl
theorem leafSpec_stack (isa : Isa) (m : Bytes) (a : LevelLeaf.Args) :
    leafSpec.stackBound isa m a = leafStack .arm64 (leafLv m a) := rfl

end Ssz.ARM64.MerkleRec
