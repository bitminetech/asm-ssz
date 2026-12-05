import SszProofs.RISCV64.ssz_build_proof.PubStart

/-! `ssz_build_proof` public trace: the start (`Pr.start`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- **The start**: the entry to label 30 of pass 0 in both runs, one access list. -/
theorem Pr.start (h0 : index m₁ a ≠ 0) (h1 : index m₁ a ≠ 1) (hbig : ¬scr m₁ a < nScr m₁ a) :
    ∃ u₁ u₂ A, SegP e₁ e₂ e₁.cpu u₁ e₂.cpu u₂ A (4 * dD m₁ a + 57) [] ∧ At30 bound e₁ m₁ a 0 u₁ ∧
      At30 bound e₂ m₂ a 0 u₂ := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have h0' : index m₂ a ≠ 0 := by rw [pr.index_same]; exact h0
  have h1' : index m₂ a ≠ 1 := by rw [pr.index_same]; exact h1
  have hbig' : ¬scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hbig
  obtain ⟨u₁, g₁, c₁⟩ := startT pr.ent₁ pr.adm₁ hb h0 h1 hbig
  obtain ⟨u₂, g₂, c₂⟩ := startT pr.ent₂ pr.adm₂ hb h0' h1' hbig'
  have hA : toL30T_acc_A (e := e₂) (m := m₂) (a := a) = toL30T_acc_A (e := e₁) (m := m₁) (a := a) := by
    simp only [toL30T_acc_A, toCheck_acc_A, ctxA_acc_A, ctxB_acc_A, pre_acc_A, ldC_acc_A, pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.nd_same, pr.nOff_same, pr.fOff_same, pr.rootI_same]
  rw [hA, pr.dD_same] at g₂
  exact ⟨u₁, u₂, _, ⟨g₁, g₂⟩, c₁, c₂⟩

end

end Ssz.RISCV64.ssz_build_proof
