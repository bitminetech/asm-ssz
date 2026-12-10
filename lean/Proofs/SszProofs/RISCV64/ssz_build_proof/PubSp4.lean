import SszProofs.RISCV64.ssz_build_proof.PubSp3

/-! `ssz_build_proof` public trace, the spine: the right turn of pass 0 and the left turn of pass 0 in two runs. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (idxBit treeLoop valueLevel proofLevels proofData proofSpine proofTree proofSpineRoot)
open Ssz.Proofs.Reference.Frame (SlotAgree)
open Ssz.RISCV64.PubExtract

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- A right turn in pass 0 below the last level: the head, the two branches, the advance. -/
theorem stR0L (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : AtSp b e m a 0 lv w i s used acc k u)
    (hu : used < dD m a) (hc : spM k < (refL m a i s).count) (hbit : bitM m a used = 1) (hk : k < 32) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xd74
      ([] ++ [(sp1 e + 0x60, ofN (spM (k + 1)))] ++ [(sp1 e + 0x58, ofN (2 * (k + 1)))]) R A (11 + 1 + 1 + 9) ∧
      ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v := by
  have R0 := spGo_acc ent adm hb h hu hc
  obtain ⟨R1', hR⟩ := spAdvL_acc (W := []) (lv := lv) (w := w) (m := m) (a := a) adm hb h.cr.auth (used' := used + 1) hk
  exact ⟨_, _, ((R0.trans (q1 hfq (brT (T := 0xde0) at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_true (by rw [hbit]; decide))
    (by decide)))).trans
    (q1 hfq (brT (T := 0xe02) at_2d0 (by imgB) (by decide) rfl rfl (by decide) (by decide)))).trans
    (R1'.strengthen (viewLo_sp m a e lv w used _ _ _ _ _)), hR⟩

extract_lists stR0L as stR0L_acc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- A right turn in pass 0 at the last level. -/
theorem stR032 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : AtSp b e m a 0 lv w i s used acc 32 u)
    (hu : used < dD m a) (hc : spM 32 < (refL m a i s).count) (hbit : bitM m a used = 1) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xd74
      ([] ++ [(sp1 e + 0x60, ofN (spM (32 + 1)))] ++ [(sp1 e + 0x58, ofN (2 * (32 + 1)))]) R A (11 + 1 + 1 + 10) ∧
      ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v := by
  have R0 := spGo_acc ent adm hb h hu hc
  obtain ⟨R1', hR⟩ := spAdv32_acc (W := []) (lv := lv) (w := w) (m := m) (a := a) adm hb h.cr.auth (used' := used + 1)
  exact ⟨_, _, ((R0.trans (q1 hfq (brT (T := 0xde0) at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_true (by rw [hbit]; decide))
    (by decide)))).trans
    (q1 hfq (brT (T := 0xe02) at_2d0 (by imgB) (by decide) rfl rfl (by decide) (by decide)))).trans
    (R1'.strengthen (viewLo_sp m a e lv w used _ _ _ _ _)), hR⟩

extract_lists stR032 as stR032_acc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A left turn in pass 0: the head and the two branches, up to label 37. -/
theorem stL0blk (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : AtSp b e m a 0 lv w i s used acc k u)
    (hu : used < dD m a) (hc : spM k < (refL m a i s).count) (hbit : bitM m a used = 0) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xc8a []
      (viewSp m a e lv w used (spM k) (2 * k) (refL m a i s).count (bitM m a used) 0) A (11 + 1 + 1) := by
  have R0 := spGo_acc ent adm hb h hu hc
  exact ⟨_, (R0.trans (q1 hfq (brF at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_false (by rw [hbit]; decide))))).trans
    (q1 hfq (brT (T := 0xc8a) at_28a (by imgB) (by decide) rfl rfl (by decide) (by decide)))⟩

extract_lists stL0blk as stL0blk_acc

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The advance of the spine loop after a block** in both runs (two single-run states, one access list). -/
theorem Pr.advP {P lv w i : Nat} {s : SlotRef} {used₀ used' k : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hs₁ : 144 ≤ scr m₁ a) (C₁ : Cr bound e₁ m₁ a P lv w i s used₀ acc₁ u₁) (C₂ : Cr bound e₂ m₂ a P lv w i s used₀ acc₂ u₂)
    {N : Nat} (pc₁ : u₁.pc = e₁.base + ofN N) (pc₂ : u₂.pc = e₂.base + ofN N) {R₁ R₂ : Regs} {A₁ A₂ : List Access}
    {n : Nat}
    (RR₁ : RQ Tr e₁.base u₁ (Q bound e₁ m₁ a) N [] (viewK m₁ a e₁ lv w used₀) 0xd74
      ([] ++ [(sp1 e₁ + 0x60, ofN (spM (k + 1)))] ++ [(sp1 e₁ + 0x58, ofN (2 * (k + 1)))]) R₁ A₁ n)
    (RR₂ : RQ Tr e₂.base u₂ (Q bound e₂ m₂ a) N [] (viewK m₂ a e₂ lv w used₀) 0xd74
      ([] ++ [(sp1 e₂ + 0x60, ofN (spM (k + 1)))] ++ [(sp1 e₂ + 0x58, ofN (2 * (k + 1)))]) R₂ A₂ n)
    (hR₁ : ∀ x v, viewK m₁ a e₁ lv w used' x = some v → R₁ x = some v)
    (hR₂ : ∀ x v, viewK m₂ a e₂ lv w used' x = some v → R₂ x = some v) (hU : used' ≤ dD m₁ a)
    (hlen₁ : P = 1 → acc₁.length = used') (hlen₂ : P = 1 → acc₂.length = used')
    (hd : (refL m₁ a i s).depth = depthSpine) (hk : k + 1 ≤ 33) (hA : A₂ = A₁) (lvb : LvB lv u₁ u₂)
    (hL : refL m₂ a i s = refL m₁ a i s) :
    ∃ t₁ t₂, SegP e₁ e₂ u₁ t₁ u₂ t₂ A₁ n [] ∧ AtSp bound e₁ m₁ a P lv w i s used' acc₁ (k + 1) t₁ ∧
      AtSp bound e₂ m₂ a P lv w i s used' acc₂ (k + 1) t₂ ∧ LvB lv t₁ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  obtain ⟨t₁, g₁, A₁', k₁⟩ := atSp_adv pr.ent₁ pr.adm₁ hb hs₁ C₁ pc₁ RR₁ hR₁ hU hlen₁ hd hk
  obtain ⟨t₂, g₂, A₂', k₂⟩ := atSp_adv pr.ent₂ pr.adm₂ hb hs₂ C₂ pc₂ RR₂ hR₂ (by rw [pr.dD_same]; exact hU) hlen₂
    (by rw [hL]; exact hd) hk
  exact ⟨t₁, t₂, SegP.mk' g₁ g₂ hA, A₁', A₂', lvb.step k₁ k₂⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **A right turn of pass 0** in both runs. -/
theorem Pr.stepR0 (hs₁ : 144 ≤ scr m₁ a) {lv w i : Nat} {s : SlotRef} {used k : Nat} {acc₁ acc₂ : List ByteArray}
    {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s) (h₁ : AtSp bound e₁ m₁ a 0 lv w i s used acc₁ k u₁)
    (h₂ : AtSp bound e₂ m₂ a 0 lv w i s used acc₂ k u₂) (hu : used < dD m₁ a) (hc : spM k < (refL m₁ a i s).count)
    (hbit : bitM m₁ a used = 1) (lvb : LvB lv u₁ u₂) :
    ∃ t₁ t₂ A n, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n [] ∧ AtSp bound e₁ m₁ a 0 lv w i s (used + 1) acc₁ (k + 1) t₁ ∧
      AtSp bound e₂ m₂ a 0 lv w i s (used + 1) acc₂ (k + 1) t₂ ∧ LvB lv t₁ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hk := k32_of_lt h₁ hc
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hc₂ : spM k < (refL m₂ a i s).count := by rw [hL]; exact hc
  have hbit₂ : bitM m₂ a used = 1 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  have dl := dD_lt m₁ a
  by_cases hk32 : k < 32
  · obtain ⟨B₁, hR₁⟩ := stR0L_acc pr.ent₁ pr.adm₁ hb h₁ hu hc hbit hk32
    obtain ⟨B₂, hR₂⟩ := stR0L_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hc₂ hbit₂ hk32
    obtain ⟨t₁, t₂, S, A₁, A₂, lv'⟩ := pr.advP hs₁ h₁.cr h₂.cr h₁.pc h₂.pc B₁ B₂ hR₁ hR₂ (by omega)
      (fun h1 => absurd h1 (by decide)) (fun h1 => absurd h1 (by decide)) h₁.hd (by omega)
      (by delta stR0L_acc_A spGo_acc_A spAdvL_acc_A; simp only [pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.index_same, hL]) lvb hL
    exact ⟨t₁, t₂, _, _, S, A₁, A₂, lv'⟩
  · obtain rfl : k = 32 := by omega
    obtain ⟨B₁, hR₁⟩ := stR032_acc pr.ent₁ pr.adm₁ hb h₁ hu hc hbit
    obtain ⟨B₂, hR₂⟩ := stR032_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hc₂ hbit₂
    obtain ⟨t₁, t₂, S, A₁, A₂, lv'⟩ := pr.advP hs₁ h₁.cr h₂.cr h₁.pc h₂.pc B₁ B₂ hR₁ hR₂ (by omega)
      (fun h1 => absurd h1 (by decide)) (fun h1 => absurd h1 (by decide)) h₁.hd (by omega)
      (by delta stR032_acc_A spGo_acc_A spAdv32_acc_A; simp only [pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.index_same, hL]) lvb hL
    exact ⟨t₁, t₂, _, _, S, A₁, A₂, lv'⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **A left turn of pass 0** in both runs: the tree of depth `2k` from leaf `spM k`. -/
theorem Pr.stepL0 (hs₁ : 144 ≤ scr m₁ a) {lv w i : Nat} {s : SlotRef} {used k : Nat} {acc₁ acc₂ acc₁' acc₂' : List ByteArray}
    {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s) (h₁ : AtSp bound e₁ m₁ a 0 lv w i s used acc₁ k u₁)
    (h₂ : AtSp bound e₂ m₂ a 0 lv w i s used acc₂ k u₂) (hu : used < dD m₁ a) (hc : spM k < (refL m₁ a i s).count)
    (hbit : bitM m₁ a used = 0) (lvb : LvB lv u₁ u₂) :
    ∃ t₁ t₂ A n, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n [] ∧
      At36 bound e₁ m₁ a 0 lv w i s (used + 1) acc₁' (spM k) (2 * k) (dD m₁ a - (used + 1)) 0 0 [] t₁ ∧
      At36 bound e₂ m₂ a 0 lv w i s (used + 1) acc₂' (spM k) (2 * k) (dD m₁ a - (used + 1)) 0 0 [] t₂ ∧
      LvB lv t₁ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hk := k32_of_lt h₁ hc
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hc₂ : spM k < (refL m₂ a i s).count := by rw [hL]; exact hc
  have hbit₂ : bitM m₂ a used = 0 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  have dl := dD_lt m₁ a
  have B₁ := stL0blk_acc pr.ent₁ pr.adm₁ hb h₁ hu hc hbit
  have B₂ := stL0blk_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hc₂ hbit₂
  obtain ⟨t₁, g₁, st₁⟩ := B₁.1 h₁.cr.placed u₁ (h₁.cr.start h₁.pc)
  obtain ⟨t₂, g₂, st₂⟩ := B₂.1 h₂.cr.placed u₂ (h₂.cr.start h₂.pc)
  have cr₁ := h₁.cr.frame pr.ent₁ pr.adm₁ hb hs₁ st₁ (used' := used + 1) (by unfold viewSp; wkr)
    (fun y hy => absurd hy List.not_mem_nil) (by omega) (fun h1 => absurd h1 (by decide))
  have cr₂ := h₂.cr.frame pr.ent₂ pr.adm₂ hb hs₂ st₂ (used' := used + 1) (by unfold viewSp; wkr)
    (fun y hy => absurd hy List.not_mem_nil) (by omega) (fun h1 => absurd h1 (by decide))
  have k₁ := lv_keepW pr.ent₁ h₁.cr.st (frame_keepW pr.adm₁ hb st₁ (fun y hy => absurd hy List.not_mem_nil))
  have k₂ := lv_keepW pr.ent₂ h₂.cr.st (frame_keepW pr.adm₂ hb st₂ (fun y hy => absurd hy List.not_mem_nil))
  have hm₁ : t₁.mem = writes u₁.mem [] := st₁.mem
  have hm₂ : t₂.mem = writes u₂.mem [] := st₂.mem
  obtain ⟨v₁, v₂, A2, S2, T₁, T₂, lv2⟩ := pr.tree37 hs₁ hag cr₁.any0 st₁.pc cr₂.any0 st₂.pc (lvb.step k₁ k₂)
    (fun h1 => absurd h1 (by decide)) (fun h1 => absurd h1 (by decide)) (acc₁ := acc₁') (acc₂ := acc₂')
    (by rw [hm₁]; exact h₁.loW) (by rw [hm₁]; exact h₁.dW) (by rw [hm₂]; exact h₂.loW) (by rw [hm₂]; exact h₂.dW)
    (by have := h₁.hk; omega) (by rw [h₁.hd, depthSpine_eq]; omega) (Or.inr ⟨h₁.hd, k, inSp hk⟩) (spM_lt k)
  exact ⟨v₁, v₂, _, _, (SegP.mk' (Seg.lift h₁.cr.auth g₁) (Seg.lift h₂.cr.auth g₂)
    (by delta stL0blk_acc_A spGo_acc_A; simp only [pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.index_same, hL])).trans S2,
    T₁, T₂, lv2⟩

end

end Ssz.RISCV64.ssz_build_proof
