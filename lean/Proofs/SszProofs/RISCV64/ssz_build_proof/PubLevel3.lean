import SszProofs.RISCV64.ssz_build_proof.PubLevel2

/-! `ssz_build_proof` public trace, level induction: the blocks from label 31 to label 35
(`Pr.preTree0`: no mixin; `Pr.preTreeL0`, `Pr.preTreeL1`: a mixin level, index bit 0, pass 0 and 1) and the
case of a mixin level with the last index bit 1 in pass 0 (`Pr.caseMixR0`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)
open EthLib.Serialization.Ssz (lengthWord)

local notation "ofN" => BitVec.ofNat 64

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- A level with no mixin: label 31 to label 35 in both runs. -/
theorem Pr.preTree0 {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hs₁ : 144 ≤ scr m₁ a) (hag : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s)
    (h₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xbec)
    (h₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xbec)
    (ht : dD m₁ a - used ≠ 0) (hmx : (refL m₁ a i s).mixin = 0) :
    ∃ t₁ t₂ A n, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n [] ∧ t₁.pc = e₁.base + ofN 0xc78 ∧ t₂.pc = e₂.base + ofN 0xc78 ∧
      Cr bound e₁ m₁ a P lv w i s used acc₁ t₁ ∧ Cr bound e₂ m₂ a P lv w i s used acc₂ t₂ := by
  have ht₂ : dD m₂ a - used ≠ 0 := by rw [pr.dD_same]; exact ht
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hmx₂ : (refL m₂ a i s).mixin = 0 := by rw [hL]; exact hmx
  obtain ⟨t₁, t₂, S, st₁, st₂, c₁, c₂⟩ := pr.runP hs₁ h₁ h₂ pc₁ pc₂ (r31tree_acc pr.ent₁ pr.adm₁ h₁ ht hmx)
    (r31tree_acc pr.ent₂ pr.adm₂ h₂ ht₂ hmx₂) (by unfold view31 viewK; wkr) (by unfold view31 viewK; wkr)
    (fun y hy => absurd hy List.not_mem_nil) (fun y hy => absurd hy List.not_mem_nil)
    (by simp only [r31tree_acc_A, pr.base])
  exact ⟨t₁, t₂, _, _, S, st₁.pc, st₂.pc, c₁, c₂⟩

/-- A mixin level, index bit 0, pass 0: label 31 to label 35 in both runs, one more bit used. -/
theorem Pr.preTreeL0 {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hs₁ : 144 ≤ scr m₁ a) (hag : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s)
    (h₁ : Cr bound e₁ m₁ a 0 lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xbec)
    (h₂ : Cr bound e₂ m₂ a 0 lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xbec)
    (hu : used < dD m₁ a) (hmx : (refL m₁ a i s).mixin ≠ 0) (hbit : bitM m₁ a used = 0) :
    ∃ t₁ t₂ A n, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n [] ∧ t₁.pc = e₁.base + ofN 0xc78 ∧ t₂.pc = e₂.base + ofN 0xc78 ∧
      Cr bound e₁ m₁ a 0 lv w i s (used + 1) acc₁ t₁ ∧ Cr bound e₂ m₂ a 0 lv w i s (used + 1) acc₂ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hmx₂ : (refL m₂ a i s).mixin ≠ 0 := by rw [hL]; exact hmx
  have hbit₂ : bitM m₂ a used = 0 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  obtain ⟨B₁, hR₁⟩ := mixL0_acc pr.ent₁ pr.adm₁ hb h₁ hu hmx hbit
  obtain ⟨B₂, hR₂⟩ := mixL0_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hmx₂ hbit₂
  obtain ⟨t₁, g₁, st₁⟩ := B₁.1 h₁.placed u₁ (h₁.start pc₁)
  obtain ⟨t₂, g₂, st₂⟩ := B₂.1 h₂.placed u₂ (h₂.start pc₂)
  have cr₁ := h₁.frame pr.ent₁ pr.adm₁ hb hs₁ st₁ (used' := used + 1) hR₁ (fun y hy => absurd hy List.not_mem_nil)
    (by omega) (fun h1 => absurd h1 (by decide))
  have cr₂ := h₂.frame pr.ent₂ pr.adm₂ hb hs₂ st₂ (used' := used + 1) hR₂ (fun y hy => absurd hy List.not_mem_nil)
    (by omega) (fun h1 => absurd h1 (by decide))
  exact ⟨t₁, t₂, _, _, SegP.mk' (Seg.lift h₁.auth g₁) (Seg.lift h₂.auth g₂) (by simp only [mixL0_acc_A, r31m_acc_A, r31mix_acc_A, pr.base, pr.sp, pr.sp1_same]),
    st₁.pc, st₂.pc, cr₁.any0, cr₂.any0⟩

/-- A mixin level, index bit 0, pass 1: label 31 to label 35 in both runs, the length word written. -/
theorem Pr.preTreeL1 {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hs₁ : 144 ≤ scr m₁ a) (hag : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s)
    (h₁ : Cr bound e₁ m₁ a 1 lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xbec)
    (h₂ : Cr bound e₂ m₂ a 1 lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xbec)
    (hl₁ : acc₁.length = used) (hl₂ : acc₂.length = used)
    (hu : used < dD m₁ a) (hmx : (refL m₁ a i s).mixin ≠ 0) (hml : (refL m₁ a i s).mixin = mixinLength)
    (hbit : bitM m₁ a used = 0) :
    ∃ t₁ t₂ A n, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n [] ∧ t₁.pc = e₁.base + ofN 0xc78 ∧ t₂.pc = e₂.base + ofN 0xc78 ∧
      Cr bound e₁ m₁ a 1 lv w i s (used + 1) (acc₁ ++ [lengthWord (refL m₁ a i s).length]) t₁ ∧
      Cr bound e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [lengthWord (refL m₁ a i s).length]) t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hmx₂ : (refL m₂ a i s).mixin ≠ 0 := by rw [hL]; exact hmx
  have hbit₂ : bitM m₂ a used = 0 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  obtain ⟨B₁, hR₁⟩ := mixL1_acc pr.ent₁ pr.adm₁ hb hs₁ h₁ hl₁ hu hmx hml hbit
  obtain ⟨B₂, hR₂⟩ := mixL1_acc pr.ent₂ pr.adm₂ hb hs₂ h₂ hl₂ hu₂ hmx₂ (by rw [hL]; exact hml) hbit₂
  obtain ⟨t₁, g₁, st₁⟩ := B₁.1 h₁.placed u₁ (h₁.start pc₁)
  obtain ⟨t₂, g₂, st₂⟩ := B₂.1 h₂.placed u₂ (h₂.start pc₂)
  have cr₁ := h₁.node pr.ent₁ pr.adm₁ hb hs₁ hl₁ hu st₁ hR₁
  have cr₂ := h₂.node pr.ent₂ pr.adm₂ hb hs₂ hl₂ hu₂ st₂ hR₂
  rw [hL] at cr₂
  refine ⟨t₁, t₂, _, _, SegP.mk' (Seg.lift h₁.auth g₁) (Seg.lift h₂.auth g₂) ?_, st₁.pc, st₂.pc, cr₁, cr₂⟩
  simp only [mixL1_acc_A, pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.nd_same, nodeAt]

/-- **A mixin level, last index bit 1, pass 0**: the level is done (the nodes are free in pass 0). -/
theorem Pr.caseMixR0 {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hs₁ : 144 ≤ scr m₁ a) (hag : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s)
    (h₁ : Cr bound e₁ m₁ a 0 lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xbec)
    (h₂ : Cr bound e₂ m₂ a 0 lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xbec)
    (hu : used < dD m₁ a) (hmx : (refL m₁ a i s).mixin ≠ 0) (hbit : bitM m₁ a used = 1)
    (hl1 : dD m₁ a - used - 1 = 0) (X : List ByteArray) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧ OutP e₁ m₁ a 0 acc₁ (.ok X) t₁ ∧
      OutP e₂ m₂ a 0 acc₂ (.ok X) t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hmx₂ : (refL m₂ a i s).mixin ≠ 0 := by rw [hL]; exact hmx
  have hbit₂ : bitM m₂ a used = 1 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  have hl1₂ : dD m₂ a - used - 1 = 0 := by rw [pr.dD_same]; exact hl1
  obtain ⟨B₁, hR₁⟩ := mixR0_acc pr.ent₁ pr.adm₁ hb h₁ hu hmx hbit hl1
  obtain ⟨B₂, hR₂⟩ := mixR0_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hmx₂ hbit₂ hl1₂
  obtain ⟨t₁, g₁, st₁⟩ := B₁.1 h₁.placed u₁ (h₁.start pc₁)
  obtain ⟨t₂, g₂, st₂⟩ := B₂.1 h₂.placed u₂ (h₂.start pc₂)
  have cr₁ := h₁.frame pr.ent₁ pr.adm₁ hb hs₁ st₁ (used' := used + 1) hR₁ (fun y hy => absurd hy List.not_mem_nil)
    (by omega) (fun h1 => absurd h1 (by decide))
  have cr₂ := h₂.frame pr.ent₂ pr.adm₂ hb hs₂ st₂ (used' := used + 1) hR₂ (fun y hy => absurd hy List.not_mem_nil)
    (by omega) (fun h1 => absurd h1 (by decide))
  have e₁' : used + 1 = dD m₁ a := by omega
  have e₂' : used + 1 = dD m₂ a := by rw [pr.dD_same]; exact e₁'
  rw [e₁'] at cr₁
  rw [e₂'] at cr₂
  exact ⟨t₁, t₂, _, _, _, SegP.mk' (Seg.lift h₁.auth g₁) (Seg.lift h₂.auth g₂) (by simp only [mixR0_acc_A, r31m_acc_A, r31mix_acc_A, pr.base, pr.sp, pr.sp1_same]),
    ⟨st₁.pc, ⟨lv, w, i, s, cr₁.any0⟩, fun h1 => absurd h1 (by decide)⟩,
    ⟨st₂.pc, ⟨lv, w, i, s, cr₂.any0⟩, fun h1 => absurd h1 (by decide)⟩⟩

end

end Ssz.RISCV64.ssz_build_proof
