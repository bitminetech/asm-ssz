import SszProofs.RISCV64.ssz_hash_tree_root.PubNLeaf
import SszProofs.RISCV64.ssz_hash_tree_root.PubNRoot
import SszProofs.RISCV64.ssz_hash_tree_root.PubNSub2

/-! The two-run joint induction at the tight bounds with the narrow sets, closed:
`ssz_level_root` at every stack bound from `rootT` of its nesting to the contract's bound has the
same trace for two memories that agree on `RdRn` (`rootPubT`). -/

namespace Ssz.RISCV64.ssz_hash_tree_root.PubT

open Ssz.Layout
open Ssz.Contract.L0
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf measure Fn)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.LevelRootCall (stArgs)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_hash_tree_root.Tight

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000 in
/-- **The two-run induction step at the tight bounds** (the arithmetic of `Tight.jointT_succ`). -/
theorem qpT_succ (hR : RootPubStepN) (hS : SubPubStepN) (hL : LeafPubStepN) (n : Nat) (ih : QPT n) :
    QPT (n + 1) := by
  obtain ⟨ihR, ihS, ihL⟩ := ih
  have J := jointT_all n
  obtain ⟨jR, jS, jL⟩ := J
  refine ⟨?_, ?_, ?_⟩
  · -- ssz_level_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := root_stack .riscv64 ent
    have eD : Ssz.Contract.LevelRoot.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hv := ent.1.1
    have side : ∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) → AgreeOn (descriptorBytes m a.desc) m mc →
        muS mc (stArgs a r) < n ∧ subT (lvS mc (stArgs a r)) ≤ b - 144 ∧
        b - 144 ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (stArgs a r) := by
      intro mc r he hag
      have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      refine ⟨?_, ?_, ?_⟩
      · show measure (descriptorAt mc a.desc) a.node .subtree < n
        unfold muR at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu ⊢
        rw [hw]; omega
      · show subT (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
        rw [hlv]; unfold lvR rootT at hb1; unfold subT; omega
      · have e1 : Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (stArgs a r) =
            Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    refine hR b m a ent (by unfold lvR rootT at hb1; omega) hb2 (fun mc r he hag => ?_) (fun mc r he hag => ?_)
    · obtain ⟨s1, s2, s3⟩ := side mc r he hag
      exact jS mc _ _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := side mc r he hag
      exact ihS mc _ _ he s1 s2 s3
  · -- ssz_subtree_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := sub_stack .riscv64 ent
    have hv := ent.1.1
    have side : ∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
        ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
        muL mc ac < n ∧ leafT (lvL mc ac) ≤ b - 128 ∧
        b - 128 ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac := by
      intro mc ac he hd hn hag
      have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      refine ⟨?_, ?_, ?_⟩
      · show measure (descriptorAt mc ac.desc) ac.node .leaf < n
        rw [hd, hn]
        unfold muS at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu ⊢
        rw [hw]; omega
      · show leafT (levelsOf (descriptorAt mc ac.desc) ac.node) ≤ b - 128
        rw [hd, hn, hlv]; unfold lvS subT at hb1; unfold leafT; omega
      · have e1 : Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac =
            Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    refine hS b m a ent hb1 hb2 (fun mc ac he hd hn hag => ?_) (fun mc ac he hd hn hag => ?_)
    · obtain ⟨s1, s2, s3⟩ := side mc ac he hd hn hag
      exact jL mc ac _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := side mc ac he hd hn hag
      exact ihL mc ac _ he s1 s2 s3
  · -- ssz_level_leaf
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := leaf_stack .riscv64 ent
    have eD : Ssz.Contract.LevelLeaf.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hv := ent.1.1
    have hLv := ent.2.1
    have hk := ent.2.2.2.2.2.2.1
    have side : (Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked → ∀ mc,
        Ssz.Contract.LevelRoot.entry mc (ssz_level_leaf.rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
        muR mc (ssz_level_leaf.rootArgs m a) < n ∧ rootT (lvR mc (ssz_level_leaf.rootArgs m a)) ≤ b - 96 ∧
        b - 96 ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 mc (ssz_level_leaf.rootArgs m a) := by
      intro hm mc he hag
      have hcl := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.desc a.node a.slot _ _ hv hLv hm hk
      have hmeas := Ssz.Proofs.Reference.CallSite.Measure.measure_leaf_root m a.desc a.node a.slot _ _ hv hLv hm hk
      have hw := workNeed_agree hv hag (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
      have hlv := levelsOf_agree hv hag (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
      refine ⟨?_, ?_, ?_⟩
      · show measure (descriptorAt mc a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root < n
        unfold muL at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu hmeas ⊢
        rw [hw]
        have : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
        rw [this]; omega
      · show rootT (levelsOf (descriptorAt mc a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1) ≤ b - 96
        have ec : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
        rw [hlv, ec]; unfold lvL leafT at hb1; unfold rootT
        rw [← ec] at hcl ⊢
        generalize levelsOf (descriptorAt m a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 = l' at hcl ⊢
        generalize levelsOf (descriptorAt m a.desc) a.node = l at hcl hb1
        have : (l' + 1) * 368 ≤ l * 368 := Nat.mul_le_mul_right _ hcl
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have e1 : Ssz.Contract.LevelRoot.spec.stackBound .riscv64 mc (ssz_level_leaf.rootArgs m a) =
            Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    refine hL b m a ent (by unfold lvL leafT at hb1; omega) hb2
      (fun hm mc he hag => ?_) (fun hm mc he hag => ?_)
    · obtain ⟨s1, s2, s3⟩ := side hm mc he hag
      exact jR mc _ _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := side hm mc he hag
      exact ihR mc _ _ he s1 s2 s3

theorem qpT_all (hR : RootPubStepN) (hS : SubPubStepN) (hL : LeafPubStepN) : ∀ n, QPT n
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => qpT_succ hR hS hL n (qpT_all hR hS hL n)

/-- `ssz_level_root` at the tight bound: two runs from memories that agree on `RdRn` have the
same accesses, calls and step count. -/
theorem rootPubT {m : Bytes} {a : Ssz.Contract.LevelRoot.Args} {b : Nat} (ent : Ssz.Contract.LevelRoot.entry m a)
    (hb1 : rootT (lvR m a) ≤ b) (hb2 : b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a) : PubRn b m a :=
  (qpT_all Ssz.RISCV64.ssz_level_root.root_pubNw Ssz.RISCV64.ssz_subtree_root.sub_pubNw
    Ssz.RISCV64.ssz_level_leaf.leaf_pubNw (muR m a + 1)).1 m a b ent (Nat.lt_succ_self _) hb1 hb2

end Ssz.RISCV64.ssz_hash_tree_root.PubT
