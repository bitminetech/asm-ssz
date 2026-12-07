import SszProofs.RISCV64.ssz_build_proof.PubSubX3
import SszProofs.RISCV64.ssz_build_proof.PubSubFin

/-! `ssz_build_proof` public trace on RISC-V: `SubExit` proved. The exit step `sub_exitNx` takes the same
leaf hypotheses as `sub_pubNw`, which the joint inductions `jointT_all` (functional) and `qpT_all` (trace)
give for the leaf calls; this is the sub-tree case of `PubT.qpT_succ` for the exit step. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L0
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible EqualAt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf measure Fn)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.RISCV64.ssz_hash_tree_root.PubT
open Ssz.RISCV64.ssz_hash_tree_root.Tight

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000 in
/-- **The exit half of `SubFin`**: two runs of `ssz_subtree_root` at the tight bound 4752 from entries that
agree on `RdSn` end with the same 80 `Level` bytes. -/
theorem subExit : SubExit := by
  intro m₁ m₂ ac e₁ e₂ ent₁ ent₂ hl adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂
  have hb1 : subT (lvS m₁ ac) ≤ 4752 := by unfold subT; omega
  have hb2 : 4752 ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m₁ ac := by
    show 4752 ≤ Ssz.Contract.L0.recursiveStack .riscv64
    have : Ssz.Contract.L0.recursiveStack .riscv64 = 4992 := rfl
    omega
  obtain ⟨n, hmu⟩ : ∃ n, muS m₁ ac < n := ⟨_, Nat.lt_succ_self _⟩
  obtain ⟨jR, jS, jL⟩ := jointT_all n
  obtain ⟨ihR, ihS, ihL⟩ := qpT_all Ssz.RISCV64.ssz_level_root.root_pubNw Ssz.RISCV64.ssz_subtree_root.sub_pubNw
    Ssz.RISCV64.ssz_level_leaf.leaf_pubNw n
  obtain ⟨hl1, -⟩ := sub_stack .riscv64 ent₁
  have hv := ent₁.1.1
  have side : ∀ mc (ac' : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac' → ac'.desc = ac.desc →
      ac'.node = ac.node → AgreeOn (descriptorBytes m₁ ac.desc) m₁ mc →
      muL mc ac' < n ∧ leafT (lvL mc ac') ≤ 4752 - 128 ∧
      4752 - 128 ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac' := by
    intro mc ac' he hd hn hag
    have hw := workNeed_agree hv hag ac.node
    have hlv := levelsOf_agree hv hag ac.node
    refine ⟨?_, ?_, ?_⟩
    · show measure (descriptorAt mc ac'.desc) ac'.node .leaf < n
      rw [hd, hn]
      unfold muS at hmu
      simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu ⊢
      rw [hw]; omega
    · show leafT (levelsOf (descriptorAt mc ac'.desc) ac'.node) ≤ 4752 - 128
      rw [hd, hn, hlv]; unfold lvS subT at hb1; unfold leafT; omega
    · have e1 : Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac' =
          Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m₁ ac := rfl
      rw [e1]; omega
  exact Ssz.RISCV64.ssz_subtree_root.sub_exitNx 4752 m₁ ac ent₁ hb1 hb2 (fun mc ac' he hd hn hag => by
      obtain ⟨s1, s2, s3⟩ := side mc ac' he hd hn hag
      exact jL mc ac' _ he s1 s2 s3) (fun mc ac' he hd hn hag => by
      obtain ⟨s1, s2, s3⟩ := side mc ac' he hd hn hag
      exact ihL mc ac' _ he s1 s2 s3) m₂ e₁ e₂ ent₂ adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂

/-- **The public trace of `ssz_build_proof` on RISC-V.** -/
theorem publicTrace : spec.PublicTrace machine :=
  publicTrace_of_exit subExit

end Ssz.RISCV64.ssz_build_proof
