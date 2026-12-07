import SszProofs.RISCV64.ssz_build_proof.PubStart2

/-! `ssz_build_proof` public trace: the end of a pass at label 70 (`Pr.seg0`, `Pr.seg1`) and LEAVE from
exit states (`Pr.finishE`: no result needed). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (slot savedReg)

local notation "ofN" => BitVec.ofNat 64

/-- LEAVE from a state at label LEAVE with the saved words in the frame: the run to the return. -/
theorem finishD {b : Nat} {e : Env} {m : Bytes} {a : Args} (adm : Adm b e m a) (hb : 192 ≤ b) {u : CPU}
    (pc : u.pc = e.base + ofN 0xa9c) (sp : u.reg 2 = sp1 e)
    (slots : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k))
    (auth : Auth e.cpu.mem u.mem) : ∃ t, Done e.base u t (finAcc e.base (e.cpu.reg 2)) 13 [] := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true :=
    fun j h0 hj => (adm.stackPerm _ (ssz_level_root.stack_below j h0 (by omega) big rfl)).1
  obtain ⟨t, d, -⟩ := Ssz.RISCV64.FrameMacros.leave (F := 192) (e.cpu.reg 2) adm.placed auth pc
    (by imgB) (by decide) (by decide) (by decide) (by omega) adm.spAligned sp listed_leave at_242 at_244 canR
  exact ⟨t, d⟩

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- LEAVE of both runs from exit states: one access list. -/
theorem Pr.finishE {c₁ c₂ : Nat} {u₁ u₂ : CPU} (x₁ : ExitSt bound e₁ m₁ a c₁ u₁) (x₂ : ExitSt bound e₂ m₂ a c₂ u₂) :
    ∃ t₁ t₂, Done e₁.base u₁ t₁ (finAcc e₁.base (e₁.cpu.reg 2)) 13 [] ∧
      Done e₂.base u₂ t₂ (finAcc e₁.base (e₁.cpu.reg 2)) 13 [] := by
  have hb : 192 ≤ bound := by unfold bound; omega
  obtain ⟨t₁, d₁⟩ := finishD pr.adm₁ hb x₁.pc x₁.sp x₁.inv.slots x₁.auth
  obtain ⟨t₂, d₂⟩ := finishD pr.adm₂ hb x₂.pc x₂.sp x₂.inv.slots x₂.auth
  have hA : finAcc e₂.base (e₂.cpu.reg 2) = finAcc e₁.base (e₁.cpu.reg 2) := by rw [pr.base, pr.sp]
  rw [hA] at d₂
  exact ⟨t₁, t₂, d₁, d₂⟩

/-- The end of pass 1 at label 70 in both runs: status `SSZ_OK`. -/
theorem Pr.seg1 {lv₁ w₁ i₁ lv₂ w₂ i₂ : Nat} {s₁ s₂ : SlotRef} {used₁ used₂ : Nat} {acc₁ acc₂ : List ByteArray}
    {u₁ u₂ : CPU} (h₁ : Cr bound e₁ m₁ a 1 lv₁ w₁ i₁ s₁ used₁ acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xa5e)
    (h₂ : Cr bound e₂ m₂ a 1 lv₂ w₂ i₂ s₂ used₂ acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xa5e) :
    ∃ t₁ t₂ A, SegP e₁ e₂ u₁ t₁ u₂ t₂ A 4 [] ∧ ExitSt bound e₁ m₁ a 0 t₁ ∧ ExitSt bound e₂ m₂ a 0 t₂ := by
  have hb : 192 ≤ bound := by unfold bound; omega
  obtain ⟨t₁, g₁, -, x₁, -⟩ := seg70_ok_acc pr.adm₁ hb h₁ pc₁
  obtain ⟨t₂, g₂, -, x₂, -⟩ := seg70_ok_acc pr.adm₂ hb h₂ pc₂
  exact ⟨t₁, t₂, _, SegP.mk' g₁ g₂ (by simp only [seg70_ok_acc_A, pr.base, pr.sp, pr.sp1_same]), x₁, x₂⟩

theorem Pr.branchSize_same : branchSize m₂ a.branch = branchSize m₁ a.branch := pr.u64_ag (rd_branch pr.ent₁)

/-- The end of pass 0 at label 70 in both runs: the branch is too small (status 1) or large enough (pass 1). -/
theorem Pr.seg0 (hs₁ : 144 ≤ scr m₁ a) {lv₁ w₁ i₁ lv₂ w₂ i₂ : Nat} {s₁ s₂ : SlotRef} {used₁ used₂ : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU} (h₁ : Cr bound e₁ m₁ a 0 lv₁ w₁ i₁ s₁ used₁ acc₁ u₁)
    (pc₁ : u₁.pc = e₁.base + ofN 0xa5e) (h₂ : Cr bound e₂ m₂ a 0 lv₂ w₂ i₂ s₂ used₂ acc₂ u₂)
    (pc₂ : u₂.pc = e₂.base + ofN 0xa5e) :
    ∃ t₁ t₂ A n, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n [] ∧
      ((branchSize m₁ a.branch < 24 + 32 * dD m₁ a ∧ n = 8 ∧ ExitSt bound e₁ m₁ a 1 t₁ ∧
          ExitSt bound e₂ m₂ a 1 t₂) ∨
        (¬branchSize m₁ a.branch < 24 + 32 * dD m₁ a ∧ n = 12 ∧ At30 bound e₁ m₁ a 1 t₁ ∧
          At30 bound e₂ m₂ a 1 t₂)) := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  by_cases hsm : branchSize m₁ a.branch < 24 + 32 * dD m₁ a
  · have hsm₂ : branchSize m₂ a.branch < 24 + 32 * dD m₂ a := by
      rw [pr.branchSize_same, pr.dD_same]; exact hsm
    obtain ⟨t₁, g₁, -, x₁⟩ := seg70_small_acc pr.ent₁ pr.adm₁ hb h₁ pc₁ hsm
    obtain ⟨t₂, g₂, -, x₂⟩ := seg70_small_acc pr.ent₂ pr.adm₂ hb h₂ pc₂ hsm₂
    exact ⟨t₁, t₂, _, _, SegP.mk' g₁ g₂ (by simp only [seg70_small_acc_A, r70_acc_A, pr.base, pr.sp, pr.sp1_same]),
      Or.inl ⟨hsm, rfl, x₁, x₂⟩⟩
  · have hsm₂ : ¬branchSize m₂ a.branch < 24 + 32 * dD m₂ a := by
      rw [pr.branchSize_same, pr.dD_same]; exact hsm
    obtain ⟨t₁, g₁, -, x₁⟩ := seg70_next_acc pr.ent₁ pr.adm₁ hb hs₁ h₁ pc₁ hsm
    obtain ⟨t₂, g₂, -, x₂⟩ := seg70_next_acc pr.ent₂ pr.adm₂ hb hs₂ h₂ pc₂ hsm₂
    exact ⟨t₁, t₂, _, _, SegP.mk' g₁ g₂ (by simp only [seg70_next_acc_A, r70_acc_A, r70next_acc_A, pr.base, pr.sp,
      pr.sp1_same]), Or.inr ⟨hsm, rfl, x₁, x₂⟩⟩

end

end Ssz.RISCV64.ssz_build_proof
