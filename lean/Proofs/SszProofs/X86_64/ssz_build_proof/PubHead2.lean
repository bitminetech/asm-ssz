import SszProofs.X86_64.ssz_build_proof.PubHead

/-! `Pr.head` (`HeadPair`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_child_level (PT)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- **`HeadPair`**: the head of both runs. -/
theorem Pr.head : HeadPair e₁ e₂ m₁ m₂ a := by
  obtain ⟨u₁, x₁, H₁, X₁⟩ := pr.h₁.head_pt
  obtain ⟨u₂, x₂, H₂, X₂⟩ := pr.h₂.head_pt
  have i := pr.index_same
  have sc := pr.scratchSize_same
  have rn := pr.rootNode_same
  have ra := pr.rootAddr_same
  have er : e₂.cpu.regs.get .rsp = e₁.cpu.regs.get .rsp := pr.E.rsp.symm
  have hN : headN m₂ a = headN m₁ a := by unfold headN; rw [i]
  have hA : headA e₂ m₂ a = headA e₁ m₁ a := by
    unfold headA argL enterL sizeL; rw [i, pr.sp_eq, er, ra]
  rw [i, sc, rn] at H₂
  refine ⟨_, u₁, u₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl hN hA rfl), H₁, H₂, ?_⟩
  by_cases i0 : index m₁ a = 0
  · rw [if_pos i0]; exact Or.inl rfl
  by_cases i1 : index m₁ a = 1
  · rw [if_neg i0, if_pos i1]; exact Or.inr (Or.inl rfl)
  by_cases hs : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch
  · rw [if_neg i0, if_neg i1, if_pos hs]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [if_neg i0, if_neg i1, if_neg hs]
    refine Or.inr (Or.inr (Or.inr ⟨rfl, by omega, hs, ?_⟩))
    show ¬_
    rw [sc, rn]; exact hs

end

end Ssz.X86_64.ssz_build_proof
