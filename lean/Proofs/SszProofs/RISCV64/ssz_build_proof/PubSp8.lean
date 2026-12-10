import SszProofs.RISCV64.ssz_build_proof.PubSp7
import SszProofs.RISCV64.ssz_build_proof.PubCallA
import SszProofs.RISCV64.ssz_build_proof.MixL2

/-! `ssz_build_proof` public trace: the data part of a level (`Pr.dataRunP`) and the left turn at mixin 2
(`Pr.preTreeL2L`, the call of `ssz_active_fields_word`) in two runs. -/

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
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (idxBit treeLoop valueLevel proofLevels proofData proofSpine proofTree proofSpineRoot walkMixinWord)
open Ssz.Proofs.Reference.Frame (SlotAgree)
open Ssz.RISCV64.PubExtract

local notation "ofN" => BitVec.ofNat 64

extract_lists mixL2a as mixL2a_acc

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **The data part of a level** (label 35 on) against `proofData`, in two runs. -/
theorem Pr.dataRunP (hsf : SubFin) (hbig : ¬scr m₁ a < nScr m₁ a) {P f : Nat} (IH : LevelsP e₁ e₂ m₁ m₂ a P f)
    {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hag : SlotAgree m₁ m₂ a.type i s) (h₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ u₁)
    (pc₁ : u₁.pc = e₁.base + ofN 0xc78) (h₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ u₂)
    (pc₂ : u₂.pc = e₂.base + ofN 0xc78) (lvb : LvB lv u₁ u₂) (hl₁ : P = 1 → acc₁.length = used)
    (hl₂ : P = 1 → acc₂.length = used) (hlev : levelsOf (descriptorAt m₁ a.type) i ≤ f + 1) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
      OutP e₁ m₁ a P acc₁ (proofData (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) (dD m₁ a - used)) t₁ ∧
      OutP e₂ m₂ a P acc₂ (proofData (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) (dD m₁ a - used)) t₂ := by
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  rw [proofData]
  by_cases hd : (refL m₁ a i s).depth = depthSpine
  · rw [if_pos hd]
    obtain ⟨t₁, t₂, A, S, A₁, A₂, lv'⟩ := pr.spineEntry hs₁ hag h₁ pc₁ h₂ pc₂ lvb hl₁ hl₂ hd
    obtain ⟨v₁, v₂, A', n', cs', S', O₁, O₂⟩ := pr.spineRun hsf hbig IH hag hlev (dD m₁ a - used) used 0 acc₁ acc₂ t₁ t₂
      rfl h₁.usedLe A₁ A₂ lv'
    rw [Ssz.Reference.spineLo_zero, Nat.mul_zero] at O₁ O₂
    exact ⟨v₁, v₂, _, _, _, S.trans S', O₁, O₂⟩
  · rw [if_neg hd]
    obtain ⟨t₁, t₂, A, S, T₁, T₂, lv'⟩ := pr.treeEntry hs₁ hag h₁ pc₁ h₂ pc₂ lvb hl₁ hl₂ hd
    obtain ⟨v₁, v₂, A', n', cs', S', O₁, O₂⟩ := pr.treeTailG hsf hbig IH hag T₁ T₂ lv' hlev rfl
    exact ⟨v₁, v₂, _, _, _, S.trans S', O₁, O₂⟩

end

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The state at the call of `ssz_active_fields_word`. -/
theorem atA_L2 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a 1 lv w i s used acc u) (hl : acc.length = used) (hu : used < dD m a)
    (hm2 : (refL m a i s).mixin = 2) {R : Regs} {v : CPU} (st : St Tr e.base u 0xc40 [] R v)
    (hR : ∀ x y, viewK m a e lv w (used + 1) x = some y → R x = some y)
    (r10 : R 10 = some (ofN (a.scratch + 96))) (r11 : R 11 = some (ofN (u64At (fun p => u.mem.read8 p) (lv + 16))))
    (r12 : R 12 = some (ofN (nodeAt m a used))) :
    AtA b e m a lv w i s used acc 0xc40 v := by
  have cr := h.frame ent adm hb hs st (used' := used + 1) hR (fun y hy => absurd hy List.not_mem_nil)
    (by omega) (fun _ => by omega)
  have hm : v.mem = writes u.mem [] := st.mem
  exact ⟨cr, st.pc, st.known 10 _ r10, by rw [st.known 11 _ r11, hm]; rfl, st.known 12 _ r12, hm2, hl⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **A mixin-2 level, index bit 0, pass 1**: label 31 to label 35 with the active fields word written, in two runs. -/
theorem Pr.preTreeL2L (hbig : ¬scr m₁ a < nScr m₁ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : Cr bound e₁ m₁ a 1 lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xbec)
    (h₂ : Cr bound e₂ m₂ a 1 lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xbec) (lvb : LvB lv u₁ u₂)
    (hl₁ : acc₁.length = used) (hl₂ : acc₂.length = used) (hu : used < dD m₁ a)
    (hmx : (refL m₁ a i s).mixin ≠ 0) (hm2 : (refL m₁ a i s).mixin = 2) (hbit : bitM m₁ a used = 0) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧ t₁.pc = e₁.base + ofN 0xc78 ∧ t₂.pc = e₂.base + ofN 0xc78 ∧
      Cr bound e₁ m₁ a 1 lv w i s (used + 1) (acc₁ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) t₁ ∧
      Cr bound e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) t₂ ∧
      LvB lv t₁ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hmx₂ : (refL m₂ a i s).mixin ≠ 0 := by rw [hL]; exact hmx
  have hm2₂ : (refL m₂ a i s).mixin = 2 := by rw [hL]; exact hm2
  have hbit₂ : bitM m₂ a used = 0 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  obtain ⟨B₁, hR₁, r10₁, r11₁, r12₁⟩ := mixL2a_acc pr.ent₁ pr.adm₁ hb h₁ hu hmx hm2 hbit
  obtain ⟨B₂, hR₂, r10₂, r11₂, r12₂⟩ := mixL2a_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hmx₂ hm2₂ hbit₂
  obtain ⟨v₁, g₁, st₁⟩ := B₁.1 h₁.placed u₁ (h₁.start pc₁)
  obtain ⟨v₂, g₂, st₂⟩ := B₂.1 h₂.placed u₂ (h₂.start pc₂)
  have AA₁ := atA_L2 pr.ent₁ pr.adm₁ hb hs₁ h₁ hl₁ hu hm2 st₁ hR₁ r10₁ r11₁ r12₁
  have AA₂ := atA_L2 pr.ent₂ pr.adm₂ hb hs₂ h₂ hl₂ hu₂ hm2₂ st₂ hR₂ r10₂ r11₂ r12₂
  have k₁ := lv_keepW pr.ent₁ h₁.st (frame_keepW pr.adm₁ hb st₁ (fun y hy => absurd hy List.not_mem_nil))
  have k₂ := lv_keepW pr.ent₂ h₂.st (frame_keepW pr.adm₂ hb st₂ (fun y hy => absurd hy List.not_mem_nil))
  have S0 := SegP.mk' (Seg.lift h₁.auth g₁) (Seg.lift h₂.auth g₂)
    (by delta mixL2a_acc_A r31m_acc_A r31mix_acc_A; simp only [pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.nd_same, pr.nodeAt_same, hL])
  obtain ⟨o₁, o₂, A1, n1, cs1, S1, opc₁, opc₂, cr₁, cr₂, lv1, -, -⟩ :=
    pr.callA2 hbig hag AA₁ AA₂ (lvb.step k₁ k₂) at_130 (by imgB) (by decide) (by decide)
  have opc₁' : o₁.pc = e₁.base + ofN 0xc44 := by
    rw [opc₁, AA₁.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have opc₂' : o₂.pc = e₂.base + ofN 0xc44 := by
    rw [opc₂, AA₂.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have J₁ : RQ Tr e₁.base o₁ (Q bound e₁ m₁ a) 0xc44 [] (viewK m₁ a e₁ lv w (used + 1)) 0xc78 []
      (viewK m₁ a e₁ lv w (used + 1)) [.fetch (e₁.base + ofN 0xc44) 2] 1 :=
    q1 hfq (jumpR at_134 (by imgB) (by decide) (T := 0xc78) (by decide))
  have J₂ : RQ Tr e₂.base o₂ (Q bound e₂ m₂ a) 0xc44 [] (viewK m₂ a e₂ lv w (used + 1)) 0xc78 []
      (viewK m₂ a e₂ lv w (used + 1)) [.fetch (e₂.base + ofN 0xc44) 2] 1 :=
    q1 hfq (jumpR at_134 (by imgB) (by decide) (T := 0xc78) (by decide))
  obtain ⟨t₁, t₂, S2, sj₁, sj₂, c₁, c₂⟩ := pr.runP hs₁ cr₁ cr₂ opc₁' opc₂' J₁ J₂ (fun _ _ h => h) (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil) (fun y hy => absurd hy List.not_mem_nil) (by rw [pr.base])
  exact ⟨t₁, t₂, _, _, _, (S0.trans S1).trans S2, sj₁.pc, sj₂.pc, c₁, c₂,
    lv1.step (fun j _ => by rw [show t₁.mem = o₁.mem from sj₁.mem]) (fun j _ => by rw [show t₂.mem = o₂.mem from sj₂.mem])⟩

end

end Ssz.RISCV64.ssz_build_proof
