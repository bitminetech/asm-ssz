import SszProofs.RISCV64.ssz_build_proof.PubSp4

/-! `ssz_build_proof` public trace, the spine: the right turn of pass 1 (the call of `ssz_subtree_root`) in two runs. -/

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

theorem rangeW_frame (e : Env) (lo dp : Nat) :
    ∀ y ∈ rangeW e lo dp, ∃ kk, kk + 8 ≤ 112 ∧ kk % 8 = 0 ∧ kk ≠ 56 ∧ y.1 = sp1 e + ofN kk := by
  intro y hy
  simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨32, by omega, by omega, by omega, rfl⟩
  · exact ⟨40, by omega, by omega, by omega, rfl⟩

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The state at the call of a right spine turn. -/
theorem atS_R1 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : AtSp b e m a 1 lv w i s used acc k u) (hu : used < dD m a) (hk : k ≤ 32) {t : CPU}
    (st : St Tr e.base u 0xdfa (rangeW e (spM k) (2 * k)) (viewCall m a e lv w used) t) :
    AtS b e m a lv w i s used acc (spM k) (2 * k) 0xdfa t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have C := h.cr
  have hal := h.alen rfl
  have cr := C.frame ent adm hb hs st (used' := used + 1) (by unfold viewK viewCall; wkr) (rangeW_frame e _ _)
    (by omega) (fun _ => by omega)
  have dsp := depthSpine_eq
  have S2 := fr_sepL (e := e) big (y := sp1 e + 0x20) (x := sp1 e + 0x28) (j := 40) (k := 32) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨cr, st.pc, st.known 10 _ (by unfold viewCall; rfl), st.known 11 _ (by unfold viewCall; rfl),
      st.known 12 _ (by unfold viewCall; rfl), st.known 13 _ (by unfold viewCall; rfl),
      st.known 14 _ (by unfold viewCall; rfl),
      by rw [st.mem]; unfold rangeW; rw [snoc_miss _ _ S2, snoc_hit],
      by rw [st.mem]; unfold rangeW; rw [snoc_hit],
      spM_lt k, by rw [h.hd, dsp]; omega, Or.inr ⟨h.hd, k, inSp hk⟩, hal⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After a call from a spine turn the two frame words are those before the call. -/
theorem r1_words (adm : Adm b e m a) (hb : 208 ≤ b) (h : AtSp b e m a P lv w i s used acc k u) {t out : CPU} {lo dp : Nat}
    (hm : t.mem = writes u.mem (rangeW e lo dp))
    (fw : ∀ j, j + 8 ≤ 208 → out.mem.read64 (sp1 e + ofN j) = t.mem.read64 (sp1 e + ofN j)) :
    out.mem.read64 (sp1 e + 0x60) = ofN (spM k) ∧ out.mem.read64 (sp1 e + 0x58) = ofN (2 * k) := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hap : ∀ y : Nat, y % 8 = 0 → y + 8 ≤ 208 → y ≠ 32 → y ≠ 40 →
      ∀ w' ∈ rangeW e lo dp, ∀ i < 8, 8 ≤ (sp1 e + ofN y + ofN i - w'.1).toNat := by
    intro y hy1 hy2 hy3 hy4 w' hw' i hi
    simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact fr_sep (e := e) big (j := 32) (k := y) (by omega) hy1 (by omega) (by omega) hy2 i hi
    · exact fr_sep (e := e) big (j := 40) (k := y) (by omega) hy1 (by omega) (by omega) hy2 i hi
  constructor
  · have e1 := fw 96 (by omega)
    have e2 : t.mem.read64 (sp1 e + ofN 96) = ofN (spM k) := by
      rw [hm]
      exact rd_after u.mem (y := sp1 e + ofN 96) h.loW (hap 96 (by omega) (by omega) (by omega) (by omega))
    exact e1.trans e2
  · have e1 := fw 88 (by omega)
    have e2 : t.mem.read64 (sp1 e + ofN 88) = ofN (2 * k) := by
      rw [hm]
      exact rd_after u.mem (y := sp1 e + ofN 88) h.dW (hap 88 (by omega) (by omega) (by omega) (by omega))
    exact e1.trans e2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- After the call of a right spine turn below the last level: reload and advance. -/
theorem spPostL (adm : Adm b e m a) (hb : 208 ≤ b) {out : CPU} (C : Cr b e m a 1 lv w i s (used + 1) acc out)
    (loW : out.mem.read64 (sp1 e + 0x60) = ofN (spM k)) (dW : out.mem.read64 (sp1 e + 0x58) = ofN (2 * k))
    (hk : k < 32) :
    ∃ A R, RQ Tr e.base out (Q b e m a) 0xdfe [] (viewK m a e lv w (used + 1)) 0xd74
      ([] ++ [(sp1 e + 0x60, ofN (spM (k + 1)))] ++ [(sp1 e + 0x58, ofN (2 * (k + 1)))]) R A (2 + 9) ∧
      ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v := by
  have L := spLd_acc adm hb C loW dW
  obtain ⟨R1', hR⟩ := spAdvL_acc (W := []) (lv := lv) (w := w) (m := m) (a := a) adm hb C.auth (used' := used + 1) hk
  exact ⟨_, _, L.trans R1', hR⟩

extract_lists spPostL as spPostL_acc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- After the call of a right spine turn at the last level: reload and advance. -/
theorem spPost32 (adm : Adm b e m a) (hb : 208 ≤ b) {out : CPU} (C : Cr b e m a 1 lv w i s (used + 1) acc out)
    (loW : out.mem.read64 (sp1 e + 0x60) = ofN (spM 32)) (dW : out.mem.read64 (sp1 e + 0x58) = ofN (2 * 32)) :
    ∃ A R, RQ Tr e.base out (Q b e m a) 0xdfe [] (viewK m a e lv w (used + 1)) 0xd74
      ([] ++ [(sp1 e + 0x60, ofN (spM (32 + 1)))] ++ [(sp1 e + 0x58, ofN (2 * (32 + 1)))]) R A (2 + 10) ∧
      ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v := by
  have L := spLd_acc adm hb C loW dW
  obtain ⟨R1', hR⟩ := spAdv32_acc (W := []) (lv := lv) (w := w) (m := m) (a := a) adm hb C.auth (used' := used + 1)
  exact ⟨_, _, L.trans R1', hR⟩

extract_lists spPost32 as spPost32_acc

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **A right turn of pass 1** in both runs: the call of `ssz_subtree_root` on `(lo, d)`. -/
theorem Pr.stepR1 (hsf : SubFin) (hbig : ¬scr m₁ a < nScr m₁ a) {lv w i : Nat} {s : SlotRef} {used k : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : AtSp bound e₁ m₁ a 1 lv w i s used acc₁ k u₁) (h₂ : AtSp bound e₂ m₂ a 1 lv w i s used acc₂ k u₂)
    (hu : used < dD m₁ a) (hc : spM k < (refL m₁ a i s).count) (hbit : bitM m₁ a used = 1) (lvb : LvB lv u₁ u₂) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
      AtSp bound e₁ m₁ a 1 lv w i s (used + 1) (acc₁ ++ [sibR m₁ a i s (spM k) (2 * k)]) (k + 1) t₁ ∧
      AtSp bound e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [sibR m₁ a i s (spM k) (2 * k)]) (k + 1) t₂ ∧
      LvB lv t₁ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hbig
  have hk := k32_of_lt h₁ hc
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hc₂ : spM k < (refL m₂ a i s).count := by rw [hL]; exact hc
  have hbit₂ : bitM m₂ a used = 1 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  have dl := dD_lt m₁ a
  have B₁ := stR1blk_acc pr.ent₁ pr.adm₁ hb h₁ hu hc hbit
  have B₂ := stR1blk_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hc₂ hbit₂
  obtain ⟨v₁, g₁, st₁⟩ := B₁.1 h₁.cr.placed u₁ (h₁.cr.start h₁.pc)
  obtain ⟨v₂, g₂, st₂⟩ := B₂.1 h₂.cr.placed u₂ (h₂.cr.start h₂.pc)
  have AS₁ := atS_R1 pr.ent₁ pr.adm₁ hb hs₁ h₁ hu hk st₁
  have AS₂ := atS_R1 pr.ent₂ pr.adm₂ hb hs₂ h₂ hu₂ hk st₂
  have k₁ := lv_keepW pr.ent₁ h₁.cr.st (frame_keepW pr.adm₁ hb st₁ (rangeW_frame e₁ _ _))
  have k₂ := lv_keepW pr.ent₂ h₂.cr.st (frame_keepW pr.adm₂ hb st₂ (rangeW_frame e₂ _ _))
  have S0 := SegP.mk' (Seg.lift h₁.cr.auth g₁) (Seg.lift h₂.cr.auth g₂)
    (by delta stR1blk_acc_A spGo_acc_A; simp only [pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.index_same, pr.nodeAt_same, hL])
  obtain ⟨o₁, o₂, A1, n1, cs1, S1, opc₁, opc₂, cr₁, cr₂, lv1, fk₁, fk₂⟩ :=
    pr.callS2 hsf hbig hag AS₁ AS₂ (lvb.step k₁ k₂) at_2ea (by imgB) (by decide) (by decide)
  have opc₁' : o₁.pc = e₁.base + ofN 0xdfe := by
    rw [opc₁, AS₁.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have opc₂' : o₂.pc = e₂.base + ofN 0xdfe := by
    rw [opc₂, AS₂.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  obtain ⟨wl₁, wd₁⟩ := r1_words pr.adm₁ hb h₁ st₁.mem fk₁
  obtain ⟨wl₂, wd₂⟩ := r1_words pr.adm₂ hb h₂ st₂.mem fk₂
  have hlen₁ : (acc₁ ++ [sibR m₁ a i s (spM k) (2 * k)]).length = used + 1 := by
    rw [List.length_append, List.length_singleton, h₁.alen rfl]
  have hlen₂ : (acc₂ ++ [sibR m₁ a i s (spM k) (2 * k)]).length = used + 1 := by
    rw [List.length_append, List.length_singleton, h₂.alen rfl]
  have hcr₂ : Cr bound e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [sibR m₁ a i s (spM k) (2 * k)]) o₂ := cr₂
  by_cases hk32 : k < 32
  · obtain ⟨PB₁, hP₁⟩ := spPostL_acc pr.adm₁ hb cr₁ wl₁ wd₁ hk32
    obtain ⟨PB₂, hP₂⟩ := spPostL_acc pr.adm₂ hb hcr₂ wl₂ wd₂ hk32
    obtain ⟨t₁, t₂, S2, A₁, A₂, lv2⟩ := pr.advP hs₁ cr₁ hcr₂ opc₁' opc₂' PB₁ PB₂ hP₁ hP₂ (by omega)
      (fun _ => hlen₁) (fun _ => hlen₂) h₁.hd (by omega)
      (by delta spPostL_acc_A spLd_acc_A spAdvL_acc_A; simp only [pr.base, pr.sp, pr.sp1_same]) lv1 hL
    exact ⟨t₁, t₂, _, _, _, (S0.trans S1).trans S2, A₁, A₂, lv2⟩
  · obtain rfl : k = 32 := by omega
    obtain ⟨PB₁, hP₁⟩ := spPost32_acc pr.adm₁ hb cr₁ wl₁ wd₁
    obtain ⟨PB₂, hP₂⟩ := spPost32_acc pr.adm₂ hb hcr₂ wl₂ wd₂
    obtain ⟨t₁, t₂, S2, A₁, A₂, lv2⟩ := pr.advP hs₁ cr₁ hcr₂ opc₁' opc₂' PB₁ PB₂ hP₁ hP₂ (by omega)
      (fun _ => hlen₁) (fun _ => hlen₂) h₁.hd (by omega)
      (by delta spPost32_acc_A spLd_acc_A spAdv32_acc_A; simp only [pr.base, pr.sp, pr.sp1_same]) lv1 hL
    exact ⟨t₁, t₂, _, _, _, (S0.trans S1).trans S2, A₁, A₂, lv2⟩

end

end Ssz.RISCV64.ssz_build_proof
