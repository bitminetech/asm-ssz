import SszProofs.ARM64.MerkleRecDefs

/-!
Tight cumulative stack bounds for the joint induction of `ssz_level_root`,
`ssz_subtree_root` and `ssz_level_leaf` (ARM64).

`MerkleRecDefs` uses `rootStack ℓ = 368 ℓ + 512`. A leaf of nesting 1 never calls
`ssz_level_root`, so the tight bounds are
- `ssz_level_root`: `rootT ℓ = 368 ℓ + 416`,
- `ssz_subtree_root`: `subT ℓ = 368 ℓ + 272` (`rootT − 144`),
- `ssz_level_leaf`: `leafT ℓ = 368 ℓ + 144` (`subT − 128`).
For `ℓ ≤ 12`, `rootT ℓ ≤ 4832`, which with the 128-byte frame of `ssz_hash_tree_root`
is its contract bound 4960; `subT ℓ ≤ 4688`, which with the 192-byte frame of
`ssz_build_proof` is its contract bound 4880. The loose bounds give 4928 and 4784.

The folders `TRoot`, `TSub`, `TLeaf` hold the three step proofs of `ssz_level_root`,
`ssz_subtree_root`, `ssz_level_leaf` restated at these bounds (copies with only the
bound names changed); `TJoint` the induction.
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Contract.L0 (cycleFrame deepestCall)

def rootT (l : Nat) : Nat := l * 368 + 416
def subT (l : Nat) : Nat := l * 368 + 272
def leafT (l : Nat) : Nat := l * 368 + 144

section
variable {l : Nat}

theorem stackT_root_sub (hl : 1 ≤ l) : 144 + subT l ≤ rootT l := by unfold subT rootT; omega
theorem stackT_root_hash (hl : 1 ≤ l) : 144 + 512 ≤ rootT l := by unfold rootT; omega
theorem stackT_sub_leaf (hl : 1 ≤ l) : 128 + leafT l ≤ subT l := by unfold leafT subT; omega
theorem stackT_sub_hash (hl : 1 ≤ l) : 128 + 512 ≤ subT l := by unfold subT; omega
theorem stackT_leaf_child (hl : 1 ≤ l) : 96 + 128 ≤ leafT l := by unfold leafT; omega
theorem stackT_leaf_own (hl : 1 ≤ l) : 96 ≤ leafT l := by unfold leafT; omega
theorem stackT_leaf_root {l' : Nat} (hl : l' + 1 ≤ l) : 96 + rootT l' ≤ leafT l := by unfold rootT leafT; omega

theorem cf_eq : cycleFrame .arm64 = 368 := rfl
theorem dc_eq : deepestCall .arm64 = 512 := rfl
theorem fr_eq : frameRoot .arm64 = 144 := rfl
theorem fs_eq : frameSub .arm64 = 128 := rfl

theorem rootT_le (l : Nat) : rootT l ≤ rootStack .arm64 l := by
  unfold rootT rootStack; rw [cf_eq, dc_eq]; omega
theorem subT_le (l : Nat) : subT l ≤ subStack .arm64 l := by
  unfold subT subStack rootStack; rw [cf_eq, dc_eq, fr_eq]; omega
theorem leafT_le (l : Nat) : leafT l ≤ leafStack .arm64 l := by
  unfold leafT leafStack subStack rootStack; rw [cf_eq, dc_eq, fr_eq, fs_eq]; omega

end

theorem rootT_stack {m : Bytes} {a : LevelRoot.Args} (he : LevelRoot.entry m a) :
    1 ≤ levelsOf (LevelRoot.D m a) a.node ∧
      rootT (levelsOf (LevelRoot.D m a) a.node) ≤ LevelRoot.spec.stackBound .arm64 m a :=
  ⟨(root_stack .arm64 he).1, Nat.le_trans (rootT_le _) (root_stack .arm64 he).2⟩

theorem subT_stack {m : Bytes} {a : SubtreeRoot.Args} (he : SubtreeRoot.entry m a) :
    1 ≤ levelsOf (SubtreeRoot.D m a) a.node ∧
      subT (levelsOf (SubtreeRoot.D m a) a.node) ≤ SubtreeRoot.spec.stackBound .arm64 m a :=
  ⟨(sub_stack .arm64 he).1, Nat.le_trans (subT_le _) (sub_stack .arm64 he).2⟩

theorem leafT_stack {m : Bytes} {a : LevelLeaf.Args} (he : LevelLeaf.entry m a) :
    1 ≤ levelsOf (LevelLeaf.D m a) a.node ∧
      leafT (levelsOf (LevelLeaf.D m a) a.node) ≤ LevelLeaf.spec.stackBound .arm64 m a :=
  ⟨(leaf_stack .arm64 he).1, Nat.le_trans (leafT_le _) (leaf_stack .arm64 he).2⟩

/-- The root bound at 12 levels: 4832 bytes. -/
theorem rootT_12 {l : Nat} (hl : l ≤ 12) : rootT l ≤ 4832 := by unfold rootT; omega
/-- The subtree bound at 12 levels: 4688 bytes. -/
theorem subT_12 {l : Nat} (hl : l ≤ 12) : subT l ≤ 4688 := by unfold subT; omega

def rootSpecT : Spec LevelRoot.Args := withStack LevelRoot.spec (fun m a => rootT (rootLv m a)) names
def subSpecT : Spec SubtreeRoot.Args := withStack SubtreeRoot.spec (fun m a => subT (subLv m a)) names
def leafSpecT : Spec LevelLeaf.Args := withStack LevelLeaf.spec (fun m a => leafT (leafLv m a)) names

def rootMT : Machine LevelRoot.Args := machine rootSpecT 5760 rootArgs
def subMT : Machine SubtreeRoot.Args := machine subSpecT 5920 subArgs
def leafMT : Machine LevelLeaf.Args := machine leafSpecT 5536 leafArgs

theorem rootSpecT_readable : rootSpecT.readable = LevelRoot.readable := rfl
theorem rootSpecT_writable : rootSpecT.writable = LevelRoot.writable := rfl
theorem rootSpecT_result : rootSpecT.result = LevelRoot.result := rfl
theorem rootSpecT_entry : rootSpecT.entry = LevelRoot.entry := rfl
theorem rootSpecT_callees : rootSpecT.callees = names := rfl
theorem rootSpecT_stack (isa : Isa) (m : Bytes) (a : LevelRoot.Args) :
    rootSpecT.stackBound isa m a = rootT (rootLv m a) := rfl
theorem subSpecT_readable : subSpecT.readable = SubtreeRoot.readable := rfl
theorem subSpecT_writable : subSpecT.writable = SubtreeRoot.writable := rfl
theorem subSpecT_result : subSpecT.result = SubtreeRoot.result := rfl
theorem subSpecT_entry : subSpecT.entry = SubtreeRoot.entry := rfl
theorem subSpecT_callees : subSpecT.callees = names := rfl
theorem subSpecT_stack (isa : Isa) (m : Bytes) (a : SubtreeRoot.Args) :
    subSpecT.stackBound isa m a = subT (subLv m a) := rfl
theorem leafSpecT_readable : leafSpecT.readable = LevelLeaf.readable := rfl
theorem leafSpecT_writable : leafSpecT.writable = LevelLeaf.writable := rfl
theorem leafSpecT_result : leafSpecT.result = LevelLeaf.result := rfl
theorem leafSpecT_entry : leafSpecT.entry = LevelLeaf.entry := rfl
theorem leafSpecT_callees : leafSpecT.callees = names := rfl
theorem leafSpecT_stack (isa : Isa) (m : Bytes) (a : LevelLeaf.Args) :
    leafSpecT.stackBound isa m a = leafT (leafLv m a) := rfl

end Ssz.ARM64.MerkleRec
