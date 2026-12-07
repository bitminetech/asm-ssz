import SszProofs.RISCV64.ssz_build_proof.PubDef

/-! `ssz_build_proof` public trace: LEAVE of both runs (`Pr.finish`) and the three refusals before
SETUP_CTX (`Pr.early0`, `Pr.early1`, `Pr.earlySmall`), each as a `DonP`. -/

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

/-- LEAVE of both runs from `AtL` states with one status: one access list. -/
theorem Pr.finish {st : Nat} (hst : st < 2 ^ 64) {u₁ u₂ : CPU} (h₁ : AtL bound e₁ m₁ a st u₁)
    (h₂ : AtL bound e₂ m₂ a st u₂) :
    ∃ t₁ t₂, Done e₁.base u₁ t₁ (finAcc e₁.base (e₁.cpu.reg 2)) 13 [] ∧
      Done e₂.base u₂ t₂ (finAcc e₁.base (e₁.cpu.reg 2)) 13 [] := by
  have hb : 192 ≤ bound := by unfold bound; omega
  obtain ⟨t₁, d₁, -⟩ := Ssz.RISCV64.ssz_build_proof.finish pr.adm₁ hb hst h₁
  obtain ⟨t₂, d₂, -⟩ := Ssz.RISCV64.ssz_build_proof.finish pr.adm₂ hb hst h₂
  have hA : finAcc e₂.base (e₂.cpu.reg 2) = finAcc e₁.base (e₁.cpu.reg 2) := by rw [pr.base, pr.sp]
  rw [hA] at d₂
  exact ⟨t₁, t₂, d₁, d₂⟩

theorem Pr.early0 (h0 : index m₁ a = 0) : ∃ A n cs, DonP e₁ e₂ A n cs := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have h0' : index m₂ a = 0 := by rw [pr.index_same]; exact h0
  obtain ⟨u₁, g₁, -, l₁⟩ := pathZero_acc pr.ent₁ pr.adm₁ hb h0
  obtain ⟨u₂, g₂, -, l₂⟩ := pathZero_acc pr.ent₂ pr.adm₂ hb h0'
  have hA : pathZero_acc_A (e := e₂) (a := a) = pathZero_acc_A (e := e₁) (a := a) := by
    simp only [pathZero_acc_A, pr.base, pr.sp]
  rw [hA] at g₂
  obtain ⟨t₁, t₂, d₁, d₂⟩ := pr.finish (by decide) l₁ l₂
  exact ⟨_, _, _, SegP.done rfl rfl ⟨g₁, g₂⟩ d₁ d₂⟩

theorem Pr.early1 (h0 : index m₁ a ≠ 0) (h1 : index m₁ a = 1) : ∃ A n cs, DonP e₁ e₂ A n cs := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have h0' : index m₂ a ≠ 0 := by rw [pr.index_same]; exact h0
  have h1' : index m₂ a = 1 := by rw [pr.index_same]; exact h1
  obtain ⟨u₁, g₁, -, l₁⟩ := pathOne_acc pr.ent₁ pr.adm₁ hb h0 h1
  obtain ⟨u₂, g₂, -, l₂⟩ := pathOne_acc pr.ent₂ pr.adm₂ hb h0' h1'
  have hA : pathOne_acc_A (e := e₂) (a := a) = pathOne_acc_A (e := e₁) (a := a) := by
    simp only [pathOne_acc_A, pr.base, pr.sp]
  rw [hA] at g₂
  obtain ⟨t₁, t₂, d₁, d₂⟩ := pr.finish (by decide) l₁ l₂
  exact ⟨_, _, _, SegP.done rfl rfl ⟨g₁, g₂⟩ d₁ d₂⟩

theorem Pr.earlySmall (h0 : index m₁ a ≠ 0) (h1 : index m₁ a ≠ 1) (hsm : scr m₁ a < nScr m₁ a) :
    ∃ A n cs, DonP e₁ e₂ A n cs := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have h0' : index m₂ a ≠ 0 := by rw [pr.index_same]; exact h0
  have h1' : index m₂ a ≠ 1 := by rw [pr.index_same]; exact h1
  have hsm' : scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hsm
  obtain ⟨u₁, g₁, -, l₁⟩ := pathSmall_acc pr.ent₁ pr.adm₁ hb h0 h1 hsm
  obtain ⟨u₂, g₂, -, l₂⟩ := pathSmall_acc pr.ent₂ pr.adm₂ hb h0' h1' hsm'
  have hA : pathSmall_acc_A (e := e₂) (m := m₂) (a := a) = pathSmall_acc_A (e := e₁) (m := m₁) (a := a) := by
    simp only [pathSmall_acc_A, pr.base, pr.sp, pr.nd_same]
  rw [hA] at g₂
  obtain ⟨t₁, t₂, d₁, d₂⟩ := pr.finish (by decide) l₁ l₂
  exact ⟨_, _, _, SegP.done rfl rfl ⟨g₁, g₂⟩ d₁ d₂⟩

end

end Ssz.RISCV64.ssz_build_proof
