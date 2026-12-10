import SszProofs.RISCV64.ssz_build_proof.PubCallC2
import SszProofs.RISCV64.ssz_build_proof.PubTree3

/-! `ssz_build_proof` public trace, level induction: the tree part of a level for two runs (`Pr.treeTailG`):
label 35, the tree loop (`Pr.treeRun`), then label 38: the end of the pass (label 70), the refusals
(`PATH_INTO_PACKED`, `PATH_INTO_GAP`) or the call of `ssz_child_level` (`Pr.callC2`) and the level
induction hypothesis `IH` on the child. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.Frame (SlotAgree)
open Ssz.Proofs.Reference.ChildSlot (childSlot)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (childLevel childLevelWalk treeLoop proofLevels proofTree)

local notation "ofN" => BitVec.ofNat 64

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **The tree part of a level** (label 36, the tree of depth `TD` from leaf `base`, to the end of the pass, a
refusal, or the child level) in both runs. -/
theorem Pr.treeTailG (hsf : SubFin) (hbig : ¬scr m₁ a < nScr m₁ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU} {f base TD : Nat} (IH : LevelsP e₁ e₂ m₁ m₂ a P f)
    (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : At36 bound e₁ m₁ a P lv w i s used acc₁ base TD (dD m₁ a - used) 0 0 [] u₁)
    (h₂ : At36 bound e₂ m₂ a P lv w i s used acc₂ base TD (dD m₁ a - used) 0 0 [] u₂) (lvb : LvB lv u₁ u₂)
    (hlev : levelsOf (descriptorAt m₁ a.type) i ≤ f + 1) {r : Except Nat (List ByteArray)}
    (hr : r = proofTree (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) (dD m₁ a - used) base TD) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧ OutP e₁ m₁ a P acc₁ r t₁ ∧ OutP e₂ m₂ a P acc₂ r t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hv := pr.ent₁.1.1
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have dl := dD_lt m₁ a
  have uL := h₁.cr.usedLe
  have TDle := h₁.TDle
  obtain ⟨u₁', u₂', A2, n2, cs2, st', q', nd₁, nd₂, S2, h38₁, h38₂, lv2⟩ :=
    pr.treeRun hsf hbig hag TD 0 0 [] [] u₁ u₂ (Nat.sub_zero _) h₁ h₂ lvb
  have hT := h38₁.hT
  have sT := h38₁.sT
  have sD := h38₁.sD
  have stop := h38₁.stop
  have hfe : sibR m₂ a i s = sibR m₁ a i s := funext fun lo => funext fun dp => pr.sibR_same hag lo dp
  have f₂ := h38₂.fin
  rw [hfe, pr.index_same] at f₂
  have hnd : nd₂ = nd₁ := (Prod.mk.inj (f₂.symm.trans h38₁.fin)).2
  rw [hnd] at h38₂
  unfold proofTree at hr
  dsimp only at hr
  rw [h38₁.fin] at hr
  have hql : q' < 2 ^ 64 := Nat.lt_of_lt_of_le h38₁.qlt (Nat.pow_le_pow_right (by omega) (by omega))
  have C₁ := h38₁.cr
  have C₂ := h38₂.cr
  have S12 := S2
  by_cases hle : dD m₁ a - used ≤ TD
  · -- the pass ends at label 70
    rw [if_pos hle] at hr
    subst hr
    have hst : st' = dD m₁ a - used := by omega
    have hle₂ := hle
    have E₁ := r38end (b := bound) (m := m₁) (a := a) (e := e₁) (u := u₁') (lv := lv) (w := w)
      (used := used + st') (by omega) (by omega) hle
    have E₂ := r38end (b := bound) (m := m₂) (a := a) (e := e₂) (u := u₂') (lv := lv) (w := w)
      (used := used + st') (by omega) (by omega) hle₂
    obtain ⟨t₃₁, g₃₁, st₃₁⟩ := E₁.1 C₁.placed u₁' h38₁.st
    obtain ⟨t₃₂, g₃₂, st₃₂⟩ := E₂.1 C₂.placed u₂' h38₂.st
    have cr₁ := C₁.frame pr.ent₁ pr.adm₁ hb hs₁ st₃₁ (used' := used + st') (by unfold view38 viewK; wkr)
      (fun y hy => absurd hy List.not_mem_nil) C₁.usedLe C₁.len
    have cr₂ := C₂.frame pr.ent₂ pr.adm₂ hb hs₂ st₃₂ (used' := used + st') (by unfold view38 viewK; wkr)
      (fun y hy => absurd hy List.not_mem_nil) C₂.usedLe C₂.len
    rw [show used + st' = dD m₁ a by omega] at cr₁
    rw [show used + st' = dD m₂ a by rw [pr.dD_same]; omega] at cr₂
    exact ⟨t₃₁, t₃₂, _, _, _, S12.trans (SegP.mk' (Seg.lift C₁.auth g₃₁) (Seg.lift C₂.auth g₃₂) (by rw [pr.base])),
      ⟨st₃₁.pc, ⟨lv, w, i, s, cr₁⟩, fun hP => by rw [h38₁.alen hP]; omega⟩,
      ⟨st₃₂.pc, ⟨lv, w, i, s, cr₂⟩, fun hP => by rw [h38₂.alen hP, pr.dD_same]; omega⟩⟩
  · rw [if_neg hle] at hr
    dsimp only at hr
    have hst : st' = TD := by omega
    have dlt : TD < 2 ^ 64 := by omega
    have hlt₂ : TD < dD m₁ a - used := by omega
    have hb64 := h38₁.b64
    by_cases hp : (refL m₁ a i s).mode = modePacked
    · rw [if_pos hp] at hr
      subst hr
      have hp₂ : (refL m₂ a i s).mode = 0 := by rw [hL]; exact hp
      have B₁ := r38packed_acc pr.ent₁ pr.adm₁ C₁ (T := dD m₁ a - used) (by omega) dlt (by omega) (by rw [hp]; rfl)
      have B₂ := r38packed_acc pr.ent₂ pr.adm₂ C₂ (T := dD m₁ a - used) (by omega) dlt hlt₂ hp₂
      obtain ⟨t₃₁, g₃₁, st₃₁⟩ := B₁.1 C₁.placed u₁' h38₁.st
      obtain ⟨t₃₂, g₃₂, st₃₂⟩ := B₂.1 C₂.placed u₂' h38₂.st
      exact ⟨t₃₁, t₃₂, _, _, _, S12.trans (SegP.mk' (Seg.lift C₁.auth g₃₁) (Seg.lift C₂.auth g₃₂)
        (by simp only [r38packed_acc_A, pr.base, pr.sp, pr.sp1_same])),
        ⟨by decide, exit_of C₁ st₃₁ rfl rfl rfl⟩, ⟨by decide, exit_of C₂ st₃₂ rfl rfl rfl⟩⟩
    rw [if_neg hp] at hr
    have hp0 : (refL m₁ a i s).mode ≠ 0 := hp
    have hp0₂ : (refL m₂ a i s).mode ≠ 0 := by rw [hL]; exact hp0
    by_cases hg : (refL m₁ a i s).count ≤ base + q'
    · rw [if_pos hg] at hr
      subst hr
      have hg₂ : (refL m₂ a i s).count ≤ base + q' := by rw [hL]; exact hg
      obtain ⟨B₁, r2₁, r10₁⟩ := r38gap_acc pr.ent₁ pr.adm₁ hb C₁ (T := dD m₁ a - used) (by omega) dlt (by omega) hp0
        h38₁.qW h38₁.bW hql hb64 (by omega)
      obtain ⟨B₂, r2₂, r10₂⟩ := r38gap_acc pr.ent₂ pr.adm₂ hb C₂ (T := dD m₁ a - used) (by omega) dlt hlt₂ hp0₂
        h38₂.qW h38₂.bW hql hb64 (by omega)
      obtain ⟨t₃₁, g₃₁, st₃₁⟩ := B₁.1 C₁.placed u₁' h38₁.st
      obtain ⟨t₃₂, g₃₂, st₃₂⟩ := B₂.1 C₂.placed u₂' h38₂.st
      exact ⟨t₃₁, t₃₂, _, _, _, S12.trans (SegP.mk' (Seg.lift C₁.auth g₃₁) (Seg.lift C₂.auth g₃₂)
        (by simp only [r38gap_acc_A, r38q_acc_A, pr.base, pr.sp, pr.sp1_same])),
        ⟨by decide, exit_of C₁ st₃₁ rfl r2₁ r10₁⟩, ⟨by decide, exit_of C₂ st₃₂ rfl r2₂ r10₂⟩⟩
    rw [if_neg hg] at hr
    -- the child level
    have hq₁ : q' + base < (refL m₁ a i s).count := by omega
    have hq₂ : q' + base < (refL m₂ a i s).count := by rw [hL]; exact hq₁
    obtain ⟨B₁, hR₁, r10₁, r11₁, r12₁, r13₁⟩ := r38child_acc pr.ent₁ pr.adm₁ hb C₁ (T := dD m₁ a - used) (by omega) dlt
      (by omega) hp0 h38₁.qW h38₁.bW hql hb64 (by omega)
    obtain ⟨B₂, hR₂, r10₂, r11₂, r12₂, r13₂⟩ := r38child_acc pr.ent₂ pr.adm₂ hb C₂ (T := dD m₁ a - used) (by omega) dlt
      hlt₂ hp0₂ h38₂.qW h38₂.bW hql hb64 (by omega)
    obtain ⟨v₁, g₃₁, st₃₁⟩ := B₁.1 C₁.placed u₁' h38₁.st
    obtain ⟨v₂, g₃₂, st₃₂⟩ := B₂.1 C₂.placed u₂' h38₂.st
    have hW : ∀ (e : Env), ∀ y ∈ ([] ++ [(sp1 e + 0x30, ofN (q' + base))] : List (Addr × Addr)),
        ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ y.1 = sp1 e + ofN k := by
      intro e y hy
      simp only [List.nil_append, List.mem_singleton] at hy; subst hy
      exact ⟨48, by omega, by omega, by omega, rfl⟩
    have cr₃₁ := C₁.frame pr.ent₁ pr.adm₁ hb hs₁ st₃₁ (used' := used + st') hR₁ (hW e₁) C₁.usedLe C₁.len
    have cr₃₂ := C₂.frame pr.ent₂ pr.adm₂ hb hs₂ st₃₂ (used' := used + st') hR₂ (hW e₂) C₂.usedLe C₂.len
    have hcnt₁ := (refL_lt C₁.st).2.2.2.2
    have hcnt₂ := (refL_lt C₂.st).2.2.2.2
    have AC₁ : AtC bound e₁ m₁ a P lv w i s (used + st') (acc₁ ++ nd₁) (q' + base) v₁ :=
      ⟨cr₃₁, st₃₁.pc, st₃₁.known 10 _ r10₁, st₃₁.known 11 _ r11₁, st₃₁.known 12 _ r12₁, st₃₁.known 13 _ r13₁,
        by rw [st₃₁.mem]; exact snoc_hit _ _ _ _, by omega, hp0, hq₁⟩
    have AC₂ : AtC bound e₂ m₂ a P lv w i s (used + st') (acc₂ ++ nd₁) (q' + base) v₂ :=
      ⟨cr₃₂, st₃₂.pc, st₃₂.known 10 _ r10₂, st₃₂.known 11 _ r11₂, st₃₂.known 12 _ r12₂, st₃₂.known 13 _ r13₂,
        by rw [st₃₂.mem]; exact snoc_hit _ _ _ _, by omega, hp0₂, hq₂⟩
    have S3 := SegP.mk' (Seg.lift C₁.auth g₃₁) (Seg.lift C₂.auth g₃₂)
      (by simp only [r38child_acc_A, r38q_acc_A, pr.base, pr.sp, pr.sp1_same])
    have lv3 : LvB lv v₁ v₂ := lv2.step
      (lv_keepW pr.ent₁ C₁.st (frame_keepW pr.adm₁ hb st₃₁ (hW e₁)))
      (lv_keepW pr.ent₂ C₂.st (frame_keepW pr.adm₂ hb st₃₂ (hW e₂)))
    obtain ⟨o₁, o₂, A4, n4, cs4, S4, O₁, O₂⟩ := pr.callC2 hbig hag AC₁ AC₂ lv3
    have hLv : levelAt (fun p => v₂.mem.read8 p) lv = levelAt (fun p => v₁.mem.read8 p) lv := lv3.levelAt.symm
    obtain ⟨d1, d2, -, -, -⟩ := lvF cr₃₁.st
    have hmode : (levelAt (fun p => v₁.mem.read8 p) lv).mode ≠ modePacked := by
      show u64At _ lv ≠ 0; rw [d1]; exact hp0
    have hq : q' + base < (levelAt (fun p => v₁.mem.read8 p) lv).count := by
      show q' + base < u64At _ (lv + 8); rw [d2]; exact hq₁
    have gr := gap_ref cr₃₁.st (q' + base)
    have hLO := cr₃₁.st.level
    have hgs : Ssz.Reference.childGap (descriptorAt m₂ a.type) (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base) =
        Ssz.Reference.childGap (descriptorAt m₁ a.type) (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base) :=
      Ssz.Proofs.Reference.Frame.childGap_same hag.same _ _
    by_cases hgc : Ssz.Reference.childGap (descriptorAt m₁ a.type) (refL m₁ a i s) (base + q') = true
    · rw [if_pos hgc] at hr
      subst hr
      have hgc' : Ssz.Reference.childGap (descriptorAt m₁ a.type) (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base) = true := by
        rw [← gr, Nat.add_comm]; exact hgc
      have hgc₂ : Ssz.Reference.childGap (descriptorAt m₂ a.type) (levelAt (fun p => v₂.mem.read8 p) lv) (q' + base) = true := by
        rw [hLv, hgs]; exact hgc'
      obtain ⟨t₄₁, g₄₁, x₁⟩ := child_gap_post AC₁ O₁ hgc'
      obtain ⟨t₄₂, g₄₂, x₂⟩ := child_gap_post AC₂ O₂ hgc₂
      exact ⟨t₄₁, t₄₂, _, _, _, (((S12.trans S3).trans S4).trans (SegP.mk' g₄₁ g₄₂ (by rw [pr.base]))),
        ⟨by decide, x₁⟩, ⟨by decide, x₂⟩⟩
    rw [if_neg hgc] at hr
    have hgn : Ssz.Reference.childGap (descriptorAt m₁ a.type) (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base) = false := by
      rw [← gr, Nat.add_comm]; simpa using hgc
    have hgn₂ : Ssz.Reference.childGap (descriptorAt m₂ a.type) (levelAt (fun p => v₂.mem.read8 p) lv) (q' + base) = false := by
      rw [hLv, hgs]; exact hgn
    obtain ⟨t₄₁, g₄₁, pc₄₁, hc₁, c₁⟩ := child_post pr.ent₁ pr.adm₁ (by unfold bound; omega) hbig AC₁ O₁ hgn
    obtain ⟨t₄₂, g₄₂, pc₄₂, hc₂, c₂⟩ := child_post pr.ent₂ pr.adm₂ (by unfold bound; omega)
      (by rw [pr.scr_same, pr.nScr_same]; exact hbig) AC₂ O₂ hgn₂
    have S5 := SegP.mk' g₄₁ g₄₂ (by simp only [rNext_acc_A, pr.base])
    obtain ⟨hcag, hcLO, -⟩ := Ssz.Proofs.Reference.Frame.child_agree hag hLO hmode hq hgn
    have hcs : childSlot (descriptorAt m₂ a.type) m₂ (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base) =
        childSlot (descriptorAt m₁ a.type) m₁ (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base) :=
      Ssz.Proofs.Reference.Frame.childSlot_frame hag hLO hq
    have hcl : childLevel (descriptorAt m₂ a.type) m₂ (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base) =
        childLevel (descriptorAt m₁ a.type) m₁ (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base) :=
      Ssz.Proofs.Reference.Frame.childLevel_frame hag hLO hmode hq
    rw [hLv] at c₂ hc₂
    rw [hcs] at c₂
    rw [hcl] at hc₂
    have lv4 : LvB (w + 8) t₄₁ t₄₂ := fun j hj => by
      have := Ssz.RISCV64.ssz_level_leaf.holdsLevel_bytes hc₁ hc₂ j hj
      exact this
    have hlt := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m₁ a.type i s _ (q' + base) hv cr₃₁.st.level hmode hq hgn
    have hpos := Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_pos hv c₁.st.level
    obtain ⟨r', hr'⟩ : ∃ r', r' = proofLevels (descriptorAt m₁ a.type) m₁ f
        (refL m₁ a (childSlot (descriptorAt m₁ a.type) m₁ (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base)).1
          (childSlot (descriptorAt m₁ a.type) m₁ (levelAt (fun p => v₁.mem.read8 p) lv) (q' + base)).2)
        (index m₁ a) (dD m₁ a - (used + st')) := ⟨_, rfl⟩
    rw [Nat.add_comm base q', childRef pr.ent₁ cr₃₁.st hmode hq hgn,
      show dD m₁ a - used - TD = dD m₁ a - (used + st') by omega, ← hr'] at hr
    obtain ⟨w₁, w₂, A5, n5, cs5, S6, Q₁, Q₂⟩ := IH hr' (by omega) hpos hcag
      (fun hP => h38₁.alen hP) (fun hP => h38₂.alen hP) c₁ pc₄₁ c₂ pc₄₂ lv4
    subst hr
    exact ⟨w₁, w₂, _, _, _, ((((S12.trans S3).trans S4).trans S5).trans S6), Q₁.map, Q₂.map⟩

end

end Ssz.RISCV64.ssz_build_proof
