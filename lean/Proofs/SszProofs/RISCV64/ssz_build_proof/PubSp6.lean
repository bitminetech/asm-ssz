import SszProofs.RISCV64.ssz_build_proof.PubSp5

/-! `ssz_build_proof` public trace, the spine: the left turns of pass 1 (the zero node, the call of
`ssz_progressive_root`) in two runs. -/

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
open EthLib.Serialization.Ssz (lengthWord)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After the zero node of a left turn at depth 64. -/
theorem l1z_aft (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : AtSp b e m a 1 lv w i s used acc 32 u) (hu : used < dD m a) {R : Regs} {t : CPU}
    (st : St Tr e.base u 0xc8a (lenW (nodeAt m a used) 0) R t)
    (hR : ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v) :
    Cr b e m a 1 lv w i s (used + 1) (acc ++ [lengthWord 0]) t ∧
      t.mem.read64 (sp1 e + 0x60) = ofN (spM 32) ∧ t.mem.read64 (sp1 e + 0x58) = ofN (2 * 32) ∧
      ∀ j < 80, t.mem.read8 (addr (lv + j)) = u.mem.read8 (addr (lv + j)) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have C := h.cr
  have hal := h.alen rfl
  obtain ⟨-, -, hbr⟩ := C.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  have cr := Cr.nodeL ent adm hb hs 0 (by decide) C hal hu st hR
  have hm : t.mem = writes u.mem (lenW (nodeAt m a used) 0) := st.mem
  have hx : nodeAt m a used + 32 ≤ 2 ^ 64 := by unfold nodeAt at o2 ⊢; omega
  have hin := lenW_in (nodeAt m a used) 0 hx
  have keep : ∀ p, ¬Within (nodeAt m a used) 32 p → t.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [hm]
    exact writes_read8_keep fun y hy j hj he => hp (he ▸ hin y hy j hj)
  have fk : ∀ kk, kk + 8 ≤ 112 → t.mem.read64 (sp1 e + ofN kk) = u.mem.read64 (sp1 e + ofN kk) := fun kk hkk =>
    Ssz.RISCV64.Bytes.read64_eq u.mem t.mem _ (fun j hj => keep _ fun hw =>
      (adm.stackApart _ (fr_stack hb big (k := kk) hkk hj)).2.2 (callW_br ent hs o1 o2 hw).1)
  exact ⟨cr, (fk 96 (by omega)).trans h.loW, (fk 88 (by omega)).trans h.dW,
    lvKeepN ent adm C (k := used) hu (out := t) (fun p _ hp => keep p hp)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The state at the call of a left spine turn below depth 64. -/
theorem atP_L1 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : AtSp b e m a 1 lv w i s used acc k u) (hu : used < dD m a) (hk : k < 32) {t : CPU}
    (st : St Tr e.base u 0xdda (rangeW e (spM (k + 1)) (2 * (k + 1))) (viewCall m a e lv w used) t) :
    AtP b e m a lv w i s used acc (spM (k + 1)) (2 * (k + 1)) 0xdda t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have C := h.cr
  have hal := h.alen rfl
  have cr := C.frame ent adm hb hs st (used' := used + 1) (by unfold viewK viewCall; wkr) (rangeW_frame e _ _)
    (by omega) (fun _ => by omega)
  have S2 := fr_sepL (e := e) big (y := sp1 e + 0x20) (x := sp1 e + 0x28) (j := 40) (k := 32) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨cr, st.pc, st.known 10 _ (by unfold viewCall; rfl), st.known 11 _ (by unfold viewCall; rfl),
      st.known 12 _ (by unfold viewCall; rfl), st.known 13 _ (by unfold viewCall; rfl),
      st.known 14 _ (by unfold viewCall; rfl),
      by rw [st.mem]; unfold rangeW; rw [snoc_miss _ _ S2, snoc_hit],
      by rw [st.mem]; unfold rangeW; rw [snoc_hit],
      spM_lt _, h.hd, ⟨k + 1, by omega, by omega, by unfold spM; rw [if_pos (by omega)]⟩, hal⟩

theorem rangeW_L1 {k : Nat} (hk : k < 32) :
    rangeW e (spM (k + 1)) (2 * (k + 1)) =
      [] ++ [(sp1 e + 0x20, ofN (2 ^ (2 * k) + spM k))] ++ [(sp1 e + 0x28, ofN (2 * k + 2))] := by
  have e1 : spM (k + 1) = 2 ^ (2 * k) + spM k := by rw [spM_succ hk]; omega
  have e2 : 2 * (k + 1) = 2 * k + 2 := by omega
  unfold rangeW; rw [e1, e2]

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **A left turn of pass 1 at depth 64** in both runs: the zero node, then the tree. -/
theorem Pr.stepL1z (hs₁ : 144 ≤ scr m₁ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : AtSp bound e₁ m₁ a 1 lv w i s used acc₁ 32 u₁) (h₂ : AtSp bound e₂ m₂ a 1 lv w i s used acc₂ 32 u₂)
    (hu : used < dD m₁ a) (hc : spM 32 < (refL m₁ a i s).count) (hbit : bitM m₁ a used = 0) (lvb : LvB lv u₁ u₂) :
    ∃ t₁ t₂ A n, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n [] ∧
      At36 bound e₁ m₁ a 1 lv w i s (used + 1) (acc₁ ++ [Ssz.Reference.zeroNode]) (spM 32) 64
        (dD m₁ a - (used + 1)) 0 0 [] t₁ ∧
      At36 bound e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [Ssz.Reference.zeroNode]) (spM 32) 64
        (dD m₁ a - (used + 1)) 0 0 [] t₂ ∧ LvB lv t₁ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hc₂ : spM 32 < (refL m₂ a i s).count := by rw [hL]; exact hc
  have hbit₂ : bitM m₂ a used = 0 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  have dl := dD_lt m₁ a
  have B₁ := stL1zblk_acc pr.ent₁ pr.adm₁ hb hs₁ h₁ hu hc hbit
  have B₂ := stL1zblk_acc pr.ent₂ pr.adm₂ hb hs₂ h₂ hu₂ hc₂ hbit₂
  obtain ⟨v₁, g₁, st₁⟩ := B₁.1 h₁.cr.placed u₁ (h₁.cr.start h₁.pc)
  obtain ⟨v₂, g₂, st₂⟩ := B₂.1 h₂.cr.placed u₂ (h₂.cr.start h₂.pc)
  obtain ⟨cr₁, lw₁, dw₁, k₁⟩ := l1z_aft pr.ent₁ pr.adm₁ hb hs₁ h₁ hu st₁ (fun x v hx => hx)
  obtain ⟨cr₂, lw₂, dw₂, k₂⟩ := l1z_aft pr.ent₂ pr.adm₂ hb hs₂ h₂ hu₂ st₂ (fun x v hx => hx)
  have S0 := SegP.mk' (Seg.lift h₁.cr.auth g₁) (Seg.lift h₂.cr.auth g₂)
    (by delta stL1zblk_acc_A spGo_acc_A; simp only [pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.index_same, pr.nodeAt_same, hL])
  obtain ⟨t₁, t₂, A2, S2, T₁, T₂, lv2⟩ := pr.tree37 hs₁ hag cr₁ st₁.pc cr₂ st₂.pc (lvb.step k₁ k₂)
    (fun _ => by rw [List.length_append, List.length_singleton, h₁.alen rfl])
    (fun _ => by rw [List.length_append, List.length_singleton, h₂.alen rfl])
    (lo := spM 32) (d := 64) lw₁ dw₁ lw₂ dw₂ (by omega) (by rw [h₁.hd, depthSpine_eq])
    (Or.inr ⟨h₁.hd, 32, inSp (le_refl _)⟩) (spM_lt 32)
  rw [lw0] at T₁ T₂
  exact ⟨t₁, t₂, _, _, S0.trans S2, T₁, T₂, lv2⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **A left turn of pass 1 below depth 64** in both runs: the call of `ssz_progressive_root`, then the tree. -/
theorem Pr.stepL1 (hbig : ¬scr m₁ a < nScr m₁ a) {lv w i : Nat} {s : SlotRef} {used k : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : AtSp bound e₁ m₁ a 1 lv w i s used acc₁ k u₁) (h₂ : AtSp bound e₂ m₂ a 1 lv w i s used acc₂ k u₂)
    (hu : used < dD m₁ a) (hc : spM k < (refL m₁ a i s).count) (hbit : bitM m₁ a used = 0) (hk32 : k < 32)
    (lvb : LvB lv u₁ u₂) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
      At36 bound e₁ m₁ a 1 lv w i s (used + 1)
        (acc₁ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (spM (k + 1)) (2 * (k + 1))])
        (spM k) (2 * k) (dD m₁ a - (used + 1)) 0 0 [] t₁ ∧
      At36 bound e₂ m₂ a 1 lv w i s (used + 1)
        (acc₂ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (spM (k + 1)) (2 * (k + 1))])
        (spM k) (2 * k) (dD m₁ a - (used + 1)) 0 0 [] t₂ ∧ LvB lv t₁ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hc₂ : spM k < (refL m₂ a i s).count := by rw [hL]; exact hc
  have hbit₂ : bitM m₂ a used = 0 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  have dl := dD_lt m₁ a
  have B₁ := stL1blk_acc pr.ent₁ pr.adm₁ hb h₁ hu hc hbit hk32
  have B₂ := stL1blk_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hc₂ hbit₂ hk32
  obtain ⟨v₁, g₁, st₁⟩ := B₁.1 h₁.cr.placed u₁ (h₁.cr.start h₁.pc)
  obtain ⟨v₂, g₂, st₂⟩ := B₂.1 h₂.cr.placed u₂ (h₂.cr.start h₂.pc)
  have st₁' : St Tr e₁.base u₁ 0xdda (rangeW e₁ (spM (k + 1)) (2 * (k + 1))) (viewCall m₁ a e₁ lv w used) v₁ := by
    rw [rangeW_L1 hk32]; exact st₁
  have st₂' : St Tr e₂.base u₂ 0xdda (rangeW e₂ (spM (k + 1)) (2 * (k + 1))) (viewCall m₂ a e₂ lv w used) v₂ := by
    rw [rangeW_L1 hk32]; exact st₂
  have AP₁ := atP_L1 pr.ent₁ pr.adm₁ hb hs₁ h₁ hu hk32 st₁'
  have AP₂ := atP_L1 pr.ent₂ pr.adm₂ hb hs₂ h₂ hu₂ hk32 st₂'
  have k₁ := lv_keepW pr.ent₁ h₁.cr.st (frame_keepW pr.adm₁ hb st₁' (rangeW_frame e₁ _ _))
  have k₂ := lv_keepW pr.ent₂ h₂.cr.st (frame_keepW pr.adm₂ hb st₂' (rangeW_frame e₂ _ _))
  have S0 := SegP.mk' (Seg.lift h₁.cr.auth g₁) (Seg.lift h₂.cr.auth g₂)
    (by delta stL1blk_acc_A spGo_acc_A; simp only [pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.index_same, pr.nodeAt_same, hL])
  obtain ⟨o₁, o₂, A1, n1, cs1, S1, opc₁, opc₂, cr₁, cr₂, lv1, fk₁, fk₂⟩ :=
    pr.callP2 hbig hag AP₁ AP₂ (lvb.step k₁ k₂) at_2ca (by imgB) (by decide) (by decide)
  have opc₁' : o₁.pc = e₁.base + ofN 0xdde := by
    rw [opc₁, AP₁.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have opc₂' : o₂.pc = e₂.base + ofN 0xdde := by
    rw [opc₂, AP₂.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have J₁ : RQ Tr e₁.base o₁ (Q bound e₁ m₁ a) 0xdde [] (viewK m₁ a e₁ lv w (used + 1)) 0xc8a []
      (viewK m₁ a e₁ lv w (used + 1)) [.fetch (e₁.base + ofN 0xdde) 2] 1 :=
    q1 hfq (jumpR at_2ce (by imgB) (by decide) (T := 0xc8a) (by decide))
  have J₂ : RQ Tr e₂.base o₂ (Q bound e₂ m₂ a) 0xdde [] (viewK m₂ a e₂ lv w (used + 1)) 0xc8a []
      (viewK m₂ a e₂ lv w (used + 1)) [.fetch (e₂.base + ofN 0xdde) 2] 1 :=
    q1 hfq (jumpR at_2ce (by imgB) (by decide) (T := 0xc8a) (by decide))
  obtain ⟨t₁, t₂, S2, sj₁, sj₂, c₁, c₂⟩ := pr.runP hs₁ cr₁ cr₂ opc₁' opc₂' J₁ J₂ (fun _ _ h => h) (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil) (fun y hy => absurd hy List.not_mem_nil) (by rw [pr.base])
  have lv2 : LvB lv t₁ t₂ := lv1.step (fun j _ => by rw [show t₁.mem = o₁.mem from sj₁.mem])
    (fun j _ => by rw [show t₂.mem = o₂.mem from sj₂.mem])
  obtain ⟨wl₁, wd₁⟩ := r1_words pr.adm₁ hb h₁ st₁'.mem fk₁
  obtain ⟨wl₂, wd₂⟩ := r1_words pr.adm₂ hb h₂ st₂'.mem fk₂
  have hlen₁ : (acc₁ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (spM (k + 1)) (2 * (k + 1))]).length = used + 1 := by
    rw [List.length_append, List.length_singleton, h₁.alen rfl]
  have hlen₂ : (acc₂ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (spM (k + 1)) (2 * (k + 1))]).length = used + 1 := by
    rw [List.length_append, List.length_singleton, h₂.alen rfl]
  obtain ⟨v₃, v₄, A3, S3, T₁, T₂, lv3⟩ := pr.tree37 hs₁ hag c₁ sj₁.pc c₂ sj₂.pc lv2 (fun _ => hlen₁) (fun _ => hlen₂)
    (lo := spM k) (d := 2 * k)
    (by rw [show t₁.mem = o₁.mem from sj₁.mem]; exact wl₁) (by rw [show t₁.mem = o₁.mem from sj₁.mem]; exact wd₁)
    (by rw [show t₂.mem = o₂.mem from sj₂.mem]; exact wl₂) (by rw [show t₂.mem = o₂.mem from sj₂.mem]; exact wd₂)
    (by omega) (by rw [h₁.hd, depthSpine_eq]; omega) (Or.inr ⟨h₁.hd, k, inSp (by omega)⟩) (spM_lt k)
  exact ⟨v₃, v₄, _, _, _, ((S0.trans S1).trans S2).trans S3, T₁, T₂, lv3⟩

end

end Ssz.RISCV64.ssz_build_proof
