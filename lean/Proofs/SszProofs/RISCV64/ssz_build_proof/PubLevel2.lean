import SszProofs.RISCV64.ssz_build_proof.PubLevel1

/-! `ssz_build_proof` public trace, level induction: a block that ends in LEAVE (`Pr.exitP`) and the
case of a mixin level whose index bit is 1 with more bits below (`Pr.caseMixErr`, `PATH_INTO_MIXIN`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)

local notation "ofN" => BitVec.ofNat 64

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- **A block of straight code from two `Cr` states to LEAVE with one status and one access list.** -/
theorem Pr.exitP {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (h₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ u₁) (h₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ u₂) {N : Nat}
    (pc₁ : u₁.pc = e₁.base + ofN N) (pc₂ : u₂.pc = e₂.base + ofN N) {R₁ R₂ : Regs} {A₁ A₂ : List Access}
    {n : Nat}
    (B₁ : RQ Tr e₁.base u₁ (Q bound e₁ m₁ a) N [] (viewK m₁ a e₁ lv w used) 0xe60 [] R₁ A₁ n)
    (B₂ : RQ Tr e₂.base u₂ (Q bound e₂ m₂ a) N [] (viewK m₂ a e₂ lv w used) 0xe60 [] R₂ A₂ n)
    {c : Nat} (a₁ : R₁ 2 = some (sp1 e₁)) (b₁ : R₁ 10 = some (ofN c)) (a₂ : R₂ 2 = some (sp1 e₂))
    (b₂ : R₂ 10 = some (ofN c)) (hA : A₂ = A₁) :
    ∃ t₁ t₂, SegP e₁ e₂ u₁ t₁ u₂ t₂ A₁ n [] ∧ ExitSt bound e₁ m₁ a c t₁ ∧ ExitSt bound e₂ m₂ a c t₂ := by
  obtain ⟨t₁, g₁, st₁⟩ := B₁.1 h₁.placed u₁ (h₁.start pc₁)
  obtain ⟨t₂, g₂, st₂⟩ := B₂.1 h₂.placed u₂ (h₂.start pc₂)
  exact ⟨t₁, t₂, SegP.mk' (Seg.lift h₁.auth g₁) (Seg.lift h₂.auth g₂) hA, exit_of h₁ st₁ rfl a₁ b₁,
    exit_of h₂ st₂ rfl a₂ b₂⟩

/-- **A mixin level, index bit 1, bits below**: `PATH_INTO_MIXIN` in both runs. -/
theorem Pr.caseMixErr {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hag : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s)
    (h₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xbec)
    (h₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xbec)
    (hu : used < dD m₁ a) (hmx : (refL m₁ a i s).mixin ≠ 0) (hbit : bitM m₁ a used = 1)
    (hl1 : dD m₁ a - used - 1 ≠ 0) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
      OutP e₁ m₁ a P acc₁ (.error Status.PATH_INTO_MIXIN) t₁ ∧
      OutP e₂ m₂ a P acc₂ (.error Status.PATH_INTO_MIXIN) t₂ := by
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hmx₂ : (refL m₂ a i s).mixin ≠ 0 := by rw [hL]; exact hmx
  have hbit₂ : bitM m₂ a used = 1 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  have hl1₂ : dD m₂ a - used - 1 ≠ 0 := by rw [pr.dD_same]; exact hl1
  obtain ⟨B₁, r2₁, r10₁⟩ := mixMix_acc pr.ent₁ pr.adm₁ h₁ hu hmx hbit hl1
  obtain ⟨B₂, r2₂, r10₂⟩ := mixMix_acc pr.ent₂ pr.adm₂ h₂ hu₂ hmx₂ hbit₂ hl1₂
  obtain ⟨t₁, t₂, S, x₁, x₂⟩ := pr.exitP h₁ h₂ pc₁ pc₂ B₁ B₂ r2₁ (c := Status.PATH_INTO_MIXIN) r10₁ r2₂ r10₂
    (by simp only [mixMix_acc_A, pr.base])
  exact ⟨t₁, t₂, _, _, _, S, ⟨by decide, x₁⟩, ⟨by decide, x₂⟩⟩

end

end Ssz.RISCV64.ssz_build_proof
