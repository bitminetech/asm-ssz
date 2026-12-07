import SszProofs.X86_64.ssz_build_proof.PubPieces

/-! Public values of two runs with memories that agree on the readable bytes: the index, the
branch and scratch size words, and `SP`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

theorem Pr.sp_eq : SP e₂ = SP e₁ := by unfold SP; rw [pr.E.rsp]

theorem Pr.index_same : index m₂ a = index m₁ a := by
  obtain ⟨_, ⟨_, g8⟩, _⟩ := pr.h₁.entry
  unfold index gindexAt
  exact Frame.u64At_same (Frame.sameBytes_of_agree (fun p hp => (pr.ag p (Or.inr (Or.inr (Or.inl hp)))).symm)
    (by unfold Fits at g8; omega))

theorem Pr.dOf_same : dOf m₂ a = dOf m₁ a := by unfold dOf; rw [pr.index_same]

theorem Pr.branchSize_same : branchSize m₂ a.branch = branchSize m₁ a.branch := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := pr.h₁.entry
  unfold branchSize
  exact Frame.u64At_same (Frame.sameBytes_of_agree
    (fun p hp => (pr.ag p (Or.inr (Or.inr (Or.inr (Or.inr hp))))).symm) (by unfold Fits at bF; omega))

theorem Pr.scratchSize_same : scratchSize m₂ a.scratch = scratchSize m₁ a.scratch := by
  obtain ⟨_, _, ⟨_, s8, sF⟩, _⟩ := pr.h₁.entry
  unfold scratchSize
  exact Frame.u64At_same (Frame.sameBytes_of_agree
    (fun p hp => (pr.ag p (Or.inr (Or.inr (Or.inr (Or.inl hp))))).symm) (by unfold Fits at sF; omega))

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

theorem Pr.descSame : Frame.DescSame (descriptorAt m₁ a.type) (descriptorAt m₂ a.type) :=
  desc_agree pr.h₁.desc_valid (fun p hp => pr.ag p (Or.inl hp))

theorem Pr.rootAddr_same : rootAddr m₂ a = rootAddr m₁ a := by
  have hD := pr.descSame
  unfold rootAddr; rw [Frame.nodeAddr_same hD, hD.root]

theorem Pr.rootNode_same : rootNode m₂ a.type = rootNode m₁ a.type := by
  have hD := pr.descSame
  unfold rootNode; rw [hD.root, hD.node]

end

end Ssz.X86_64.ssz_build_proof
