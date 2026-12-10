import SszProofs.RISCV64.ssz_build_proof.PubSp2

/-! `ssz_build_proof` public trace, the spine: the entry, the end of the pass, the refusal and the right turn
of pass 0 in two runs. -/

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

theorem entWp_frame (e : Env) : ∀ y ∈ entWp e, ∃ kk, kk + 8 ≤ 112 ∧ kk % 8 = 0 ∧ kk ≠ 56 ∧ y.1 = sp1 e + ofN kk := by
  intro y hy
  simp only [entWp, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨96, by omega, by omega, by omega, rfl⟩
  · exact ⟨88, by omega, by omega, by omega, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Label 35 at the spine depth, to the head of the spine loop. -/
theorem spEntBlk (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a P lv w i s used acc u)
    (hd : (refL m a i s).depth = depthSpine) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xc78 [] (viewK m a e lv w used) 0xd74 (entWp e)
      (r35R m a e lv w used (refL m a i s).depth) A 5 := by
  have dlt := (refL_lt h.st).1
  have R0 := r35a_acc ent adm hb h
  exact ⟨_, R0.trans (q1 hfq (brT (T := 0xd74) at_174 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_eq' dlt]; exact decide_eq_true (hd.trans (by unfold depthSpine; decide))) (by decide)))⟩

extract_lists spEntBlk as spEntBlk_acc

/-- The state at the head of the loop after the entry, from the run. -/
theorem atSp_ent (adm : Adm b e m a) (hb : 208 ≤ b) {R : Regs} {t : CPU}
    (st : St Tr e.base u 0xd74 (entWp e) R t) (cr : Cr b e m a P lv w i s used acc t)
    (hd : (refL m a i s).depth = depthSpine) (hl : P = 1 → acc.length = used) :
    AtSp b e m a P lv w i s used acc 0 t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hm : t.mem.read64 (sp1 e + 0x60) = 0 ∧ t.mem.read64 (sp1 e + 0x58) = 0 := by
    rw [st.mem]; exact spMem big u.mem [] 0 0
  exact ⟨cr, st.pc, by rw [spM_eq (Nat.zero_le _), Ssz.Reference.spineLo_zero]; exact hm.1, hm.2, hd, by omega, hl⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Label 35 at the spine depth to the head of the spine loop** in both runs. -/
theorem Pr.spineEntry (hs₁ : 144 ≤ scr m₁ a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray}
    {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s) (h₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ u₁)
    (pc₁ : u₁.pc = e₁.base + ofN 0xc78) (h₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ u₂)
    (pc₂ : u₂.pc = e₂.base + ofN 0xc78) (lvb : LvB lv u₁ u₂)
    (hl₁ : P = 1 → acc₁.length = used) (hl₂ : P = 1 → acc₂.length = used)
    (hd : (refL m₁ a i s).depth = depthSpine) :
    ∃ t₁ t₂ A, SegP e₁ e₂ u₁ t₁ u₂ t₂ A 5 [] ∧ AtSp bound e₁ m₁ a P lv w i s used acc₁ 0 t₁ ∧
      AtSp bound e₂ m₂ a P lv w i s used acc₂ 0 t₂ ∧ LvB lv t₁ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hd₂ : (refL m₂ a i s).depth = depthSpine := by rw [hL]; exact hd
  have B₁ := spEntBlk_acc pr.ent₁ pr.adm₁ hb h₁ hd
  have B₂ := spEntBlk_acc pr.ent₂ pr.adm₂ hb h₂ hd₂
  obtain ⟨t₁, g₁, -, st₁, cr₁⟩ := h₁.run pr.ent₁ pr.adm₁ hb hs₁ pc₁ B₁ (by unfold r35R viewK; wkr) (entWp_frame e₁)
  obtain ⟨t₂, g₂, -, st₂, cr₂⟩ := h₂.run pr.ent₂ pr.adm₂ hb hs₂ pc₂ B₂ (by unfold r35R viewK; wkr) (entWp_frame e₂)
  have k₁ := lv_keepW pr.ent₁ h₁.st (frame_keepW pr.adm₁ hb st₁ (entWp_frame e₁))
  have k₂ := lv_keepW pr.ent₂ h₂.st (frame_keepW pr.adm₂ hb st₂ (entWp_frame e₂))
  exact ⟨t₁, t₂, _, SegP.mk' g₁ g₂ (by delta spEntBlk_acc_A r35a_acc_A; simp only [pr.base, pr.sp, pr.sp1_same]),
    atSp_ent pr.adm₁ hb st₁ cr₁ hd hl₁, atSp_ent pr.adm₂ hb st₂ cr₂ hd₂ hl₂, lvb.step k₁ k₂⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The end of the pass in the spine loop** (`dD - used = 0`, head to label 70) in both runs. -/
theorem Pr.spEndP (hs₁ : 144 ≤ scr m₁ a) {P lv w i : Nat} {s : SlotRef} {used k : Nat} {acc₁ acc₂ : List ByteArray}
    {u₁ u₂ : CPU} (h₁ : AtSp bound e₁ m₁ a P lv w i s used acc₁ k u₁) (h₂ : AtSp bound e₂ m₂ a P lv w i s used acc₂ k u₂)
    (ht : dD m₁ a - used = 0) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧ OutP e₁ m₁ a P acc₁ (.ok []) t₁ ∧
      OutP e₂ m₂ a P acc₂ (.ok []) t₂ := by
  have ht₂ : dD m₂ a - used = 0 := by rw [pr.dD_same]; exact ht
  obtain ⟨t₁, t₂, S, st₁, st₂, c₁, c₂⟩ := pr.runP hs₁ h₁.cr h₂.cr h₁.pc h₂.pc (_root_.Ssz.RISCV64.ssz_build_proof.spEnd h₁.cr ht) (_root_.Ssz.RISCV64.ssz_build_proof.spEnd h₂.cr ht₂)
    (by unfold viewK; wkr) (by unfold viewK; wkr) (fun y hy => absurd hy List.not_mem_nil)
    (fun y hy => absurd hy List.not_mem_nil) (by rw [pr.base])
  have hu₁ : used = dD m₁ a := by have := h₁.cr.usedLe; omega
  have hu₂ : used = dD m₂ a := by rw [pr.dD_same]; exact hu₁
  refine ⟨t₁, t₂, _, _, _, S, ⟨st₁.pc, ⟨lv, w, i, s, ?_⟩, ?_⟩, ⟨st₂.pc, ⟨lv, w, i, s, ?_⟩, ?_⟩⟩
  · rw [List.append_nil, ← hu₁]; exact c₁
  · intro hP; rw [List.append_nil, h₁.alen hP]; omega
  · rw [List.append_nil, ← hu₂]; exact c₂
  · intro hP; rw [List.append_nil, h₂.alen hP]; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A spine level past the last item** (`count ≤ lo`): `PATH_PAST_SPINE` in both runs. -/
theorem Pr.spPastP {P lv w i : Nat} {s : SlotRef} {used k : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    (hag : SlotAgree m₁ m₂ a.type i s) (h₁ : AtSp bound e₁ m₁ a P lv w i s used acc₁ k u₁)
    (h₂ : AtSp bound e₂ m₂ a P lv w i s used acc₂ k u₂) (hu : used < dD m₁ a)
    (hc : (refL m₁ a i s).count ≤ spM k) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
      OutP e₁ m₁ a P acc₁ (.error Status.PATH_PAST_SPINE) t₁ ∧
      OutP e₂ m₂ a P acc₂ (.error Status.PATH_PAST_SPINE) t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hc₂ : (refL m₂ a i s).count ≤ spM k := by rw [hL]; exact hc
  obtain ⟨B₁, h2₁, h10₁⟩ := spPast_acc pr.ent₁ pr.adm₁ hb h₁ hu hc
  obtain ⟨B₂, h2₂, h10₂⟩ := spPast_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hc₂
  obtain ⟨t₁, t₂, S, x₁, x₂⟩ := pr.exitP h₁.cr h₂.cr h₁.pc h₂.pc B₁ B₂ h2₁ (c := Status.PATH_PAST_SPINE)
    (by rw [h10₁]; rfl) h2₂ (by rw [h10₂]; rfl) (by simp only [spPast_acc_A, pr.base, pr.sp1_same])
  exact ⟨t₁, t₂, _, _, _, S, ⟨by decide, x₁⟩, ⟨by decide, x₂⟩⟩

end

end Ssz.RISCV64.ssz_build_proof
