import SszProofs.X86_64.MerkleRec
import SszProofs.X86_64.ssz_level_leaf.Step
import SszProofs.X86_64.ssz_subtree_root.Step
import SszProofs.X86_64.ssz_level_root.Step
import SszProofs.X86_64.ssz_progressive_root.Main

/-! Adapters from the machine proofs' `step` theorems to the step statements of `MerkleRecSteps`. -/
namespace Ssz.X86_64.MerkleRec
open Ssz.Contract Ssz.Layout

theorem leafStepG : LeafStep := by
  intro b sb m a ent big T bR sbR hS hT
  refine (ssz_level_leaf.step b sb m a ent big T bR sbR hS ?_).1
  have := u64_lt m a.index
  have h5 : LevelLeaf.idx m a = u64At m a.index := rfl
  unfold ssz_level_leaf.stepsWith
  unfold cst at hT
  simp only at hT
  omega

theorem subStepG : SubStep := by
  intro b sb m a ent big T bL sbL hL hT
  refine ssz_subtree_root.step b sb m a ent big T bL sbL hL ?_
  have hmm : ssz_subtree_root.mm m a ≤ K := by
    have := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt m a.level
    have : ssz_subtree_root.cnt m a = (Ssz.Layout.levelAt m a.level).count := rfl
    have : ssz_subtree_root.mm m a ≤ ssz_subtree_root.cnt m a - ssz_subtree_root.lo0 m a := by
      unfold ssz_subtree_root.mm Ssz.Reference.subtreeLeaves; split <;> omega
    unfold K; omega
  have hmul := Nat.mul_le_mul hmm (Nat.le_refl (ssz_subtree_root.turnSteps T))
  have hlp : ssz_subtree_root.turnSteps T ≤ T + cst.loop := by
    unfold ssz_subtree_root.turnSteps ssz_subtree_root.mergeTurn ssz_subtree_root.hpSteps cst; simp only
    omega
  have h2 := Nat.mul_le_mul (Nat.le_refl K) hlp
  unfold ssz_subtree_root.stepsWith ssz_subtree_root.stepsTo ssz_subtree_root.closeTurn ssz_subtree_root.hpSteps
  unfold ssz_subtree_root.turnSteps ssz_subtree_root.mergeTurn ssz_subtree_root.hpSteps at hmul h2 ⊢
  unfold cst at hT h2
  simp only at hT h2
  obtain ⟨cs, hcs⟩ : ∃ cs, Crypto.X86_64.callSteps 64 = cs := ⟨_, rfl⟩
  simp only [hcs] at hmul h2 hT ⊢
  generalize K = KK at *
  generalize ssz_subtree_root.mm m a = mk at *
  simp only [Nat.add_mul, Nat.mul_add] at hmul h2 hT ⊢
  omega

theorem progStepG : ProgStep := Ssz.X86_64.ssz_progressive_root.progStep

theorem rootStepG : RootStep := by
  intro b sb m a ent big TS TP bS sbS bP sbP hS hP hT
  refine ssz_level_root.step b sb m a ent big TS TP bS sbS bP sbP hS hP ?_
  have h1 : ssz_level_root.afSteps ≤ cst.af := by unfold ssz_level_root.afSteps cst; simp only; omega
  have h2 : 38 + Crypto.X86_64.callSteps 64 ≤ cst.hp := by unfold cst; simp only; omega
  have h3 : 48 ≤ cst.root := by unfold cst; simp only; omega
  unfold ssz_level_root.stepsWith
  omega

/-- The four joint statements. -/
theorem jointG : ∀ n, Joint n := joint leafStepG subStepG progStepG rootStepG

/-- Tight forms, for callers with a stack grant between the tight and the contract bound. -/
theorem leaf_tight : ∀ m a, LevelLeaf.entry m a → LocalCall.EqualAt leafSpec .x86_64 stLeaf leafM m a :=
  fun m a ent => (jointG _).1 m a ent (Nat.lt_succ_self _)

theorem sub_tight : ∀ m a, SubtreeRoot.entry m a → LocalCall.EqualAt subSpec .x86_64 stSub subM m a :=
  fun m a ent => (jointG _).2.1 m a ent (Nat.lt_succ_self _)

theorem prog_tight : ∀ m a, ProgressiveRoot.entry m a → LocalCall.EqualAt progSpec .x86_64 stProg progM m a :=
  fun m a ent => (jointG _).2.2.1 m a ent (Nat.lt_succ_self _)

theorem root_tight : ∀ m a, LevelRoot.entry m a → LocalCall.EqualAt rootSpec .x86_64 stRoot rootM m a :=
  fun m a ent => (jointG _).2.2.2 m a ent (Nat.lt_succ_self _)

end Ssz.X86_64.MerkleRec

namespace Ssz.X86_64.ssz_level_leaf
open Ssz.Contract
theorem equal : LevelLeaf.spec.Equal .x86_64 MerkleRec.stLeaf
    (MerkleRec.Leaf.machineAt (LevelLeaf.spec.stackBound .x86_64)) :=
  MerkleRec.equal_leaf_of MerkleRec.leafStepG MerkleRec.subStepG MerkleRec.progStepG MerkleRec.rootStepG
end Ssz.X86_64.ssz_level_leaf

namespace Ssz.X86_64.ssz_subtree_root
open Ssz.Contract
theorem equal : SubtreeRoot.spec.Equal .x86_64 MerkleRec.stSub
    (MerkleRec.Sub.machineAt (SubtreeRoot.spec.stackBound .x86_64)) :=
  MerkleRec.equal_sub_of MerkleRec.leafStepG MerkleRec.subStepG MerkleRec.progStepG MerkleRec.rootStepG
end Ssz.X86_64.ssz_subtree_root

namespace Ssz.X86_64.ssz_progressive_root
open Ssz.Contract
theorem equal : ProgressiveRoot.spec.Equal .x86_64 MerkleRec.stProg
    (MerkleRec.Prog.machineAt (ProgressiveRoot.spec.stackBound .x86_64)) :=
  MerkleRec.equal_prog_of MerkleRec.leafStepG MerkleRec.subStepG MerkleRec.progStepG MerkleRec.rootStepG
end Ssz.X86_64.ssz_progressive_root

namespace Ssz.X86_64.ssz_level_root
open Ssz.Contract
theorem equal : LevelRoot.spec.Equal .x86_64 MerkleRec.stRoot
    (MerkleRec.Root.machineAt (LevelRoot.spec.stackBound .x86_64)) :=
  MerkleRec.equal_root_of MerkleRec.leafStepG MerkleRec.subStepG MerkleRec.progStepG MerkleRec.rootStepG
end Ssz.X86_64.ssz_level_root
