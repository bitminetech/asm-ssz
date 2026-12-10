import SszProofs.RISCV64.ssz_build_proof.PubPieces

/-! `ssz_build_proof` public trace, level induction: the generic pair of a block run from `Cr` states
(`Pr.runP`) and the first case of a level, no index bit left (`Pr.caseEnd`). -/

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

/-- **A block of straight code with frame stores only, from two `Cr` states with one access list.** -/
theorem Pr.runP {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hs₁ : 144 ≤ scr m₁ a) (h₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ u₁)
    (h₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ u₂) {N N' : Nat} (pc₁ : u₁.pc = e₁.base + ofN N)
    (pc₂ : u₂.pc = e₂.base + ofN N) {W₁ W₂ : List (Addr × Addr)} {R₁ R₂ : Regs} {A₁ A₂ : List Access} {n : Nat}
    (B₁ : RQ Tr e₁.base u₁ (Q bound e₁ m₁ a) N [] (viewK m₁ a e₁ lv w used) N' W₁ R₁ A₁ n)
    (B₂ : RQ Tr e₂.base u₂ (Q bound e₂ m₂ a) N [] (viewK m₂ a e₂ lv w used) N' W₂ R₂ A₂ n)
    (hR₁ : ∀ x v, viewK m₁ a e₁ lv w used x = some v → R₁ x = some v)
    (hR₂ : ∀ x v, viewK m₂ a e₂ lv w used x = some v → R₂ x = some v)
    (hW₁ : ∀ w ∈ W₁, ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ w.1 = sp1 e₁ + ofN k)
    (hW₂ : ∀ w ∈ W₂, ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ w.1 = sp1 e₂ + ofN k) (hA : A₂ = A₁) :
    ∃ t₁ t₂, SegP e₁ e₂ u₁ t₁ u₂ t₂ A₁ n [] ∧ St Tr e₁.base u₁ N' W₁ R₁ t₁ ∧ St Tr e₂.base u₂ N' W₂ R₂ t₂ ∧
      Cr bound e₁ m₁ a P lv w i s used acc₁ t₁ ∧ Cr bound e₂ m₂ a P lv w i s used acc₂ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  obtain ⟨t₁, g₁, -, st₁, c₁⟩ := Cr.run pr.ent₁ pr.adm₁ hb hs₁ h₁ pc₁ B₁ hR₁ hW₁
  obtain ⟨t₂, g₂, -, st₂, c₂⟩ := Cr.run pr.ent₂ pr.adm₂ hb hs₂ h₂ pc₂ B₂ hR₂ hW₂
  exact ⟨t₁, t₂, SegP.mk' g₁ g₂ hA, st₁, st₂, c₁, c₂⟩

/-- **The end of a level** (`dD - used = 0`): label 31 to label 70, in both runs. -/
theorem Pr.caseEnd {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hs₁ : 144 ≤ scr m₁ a) (h₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xbec)
    (h₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xbec)
    (ht : dD m₁ a - used = 0) (hl₁ : P = 1 → acc₁.length = used) (hl₂ : P = 1 → acc₂.length = used) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧ OutP e₁ m₁ a P acc₁ (.ok []) t₁ ∧
      OutP e₂ m₂ a P acc₂ (.ok []) t₂ := by
  have ht₂ : dD m₂ a - used = 0 := by rw [pr.dD_same]; exact ht
  obtain ⟨t₁, t₂, S, st₁, st₂, c₁, c₂⟩ := pr.runP hs₁ h₁ h₂ pc₁ pc₂ (r31end h₁ ht) (r31end h₂ ht₂)
    (by unfold view31 viewK; wkr) (by unfold view31 viewK; wkr) (fun y hy => absurd hy List.not_mem_nil)
    (fun y hy => absurd hy List.not_mem_nil) (by rw [pr.base])
  have hu₁ : used = dD m₁ a := by have := h₁.usedLe; omega
  have hu₂ : used = dD m₂ a := by rw [pr.dD_same]; exact hu₁
  refine ⟨t₁, t₂, _, _, _, S, ⟨st₁.pc, ⟨lv, w, i, s, ?_⟩, ?_⟩, ⟨st₂.pc, ⟨lv, w, i, s, ?_⟩, ?_⟩⟩
  · rw [List.append_nil, ← hu₁]; exact c₁
  · intro hP; rw [List.append_nil, hl₁ hP]; omega
  · rw [List.append_nil, ← hu₂]; exact c₂
  · intro hP; rw [List.append_nil, hl₂ hP]; omega

end

end Ssz.RISCV64.ssz_build_proof
