import SszProofs.RISCV64.ssz_build_proof.PubTree1

/-! `ssz_build_proof` public trace, level induction: a turn of the tree loop in pass 0 (`Pr.turn0`) and in
pass 1 (`Pr.turn1`, with the call of `ssz_subtree_root`, `Pr.callS2`) for two runs. The second run's
`At36` is stated with the first run's `q` and nodes (`qNext m₁`, `sibR m₁`). -/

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
open Ssz.Reference (idxBit treeLoop)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used used0 : Nat}
  {acc : List ByteArray} {T step q : Nat} {nodes : List ByteArray} {u : CPU}

set_option maxHeartbeats 4000000 in
/-- The state at the call in a turn of pass 1 (`AtS`) and the `Level` bytes kept. -/
theorem turn1_atS (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (hs : 144 ≤ scr m a)
    (h : At36 b e m a 1 lv w i s used0 acc T step q nodes u) (hsT : step < T) (hsD : step < (refL m a i s).depth)
    {R : Regs} {v : CPU}
    (st : St Tr e.base u 0xa16 (sibW e step (qNext m a T step q) (sibLo m a i s T step q)
      ((refL m a i s).depth - (step + 1))) R v)
    (hR : ∀ x y, viewK m a e lv w (used0 + step + 1) x = some y → R x = some y)
    (r10 : R 10 = some (ofN (a.scratch + 96))) (r11 : R 11 = some (ofN lv)) (r12 : R 12 = some (sp1 e + 0x20))
    (r13 : R 13 = some (ofN w)) (r14 : R 14 = some (ofN (nodeAt m a (used0 + step)))) :
    AtS b e m a lv w i s (used0 + step) (acc ++ nodes) (sibLo m a i s T step q)
      ((refL m a i s).depth - (step + 1)) 0xa16 v ∧
      ∀ j < 80, v.mem.read8 (addr (lv + j)) = u.mem.read8 (addr (lv + j)) := by
  have big : 192 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨sl, sa, -⟩ := sib_facts (m := m) (a := a) (i := i) (s := s) (T := T) h.qlt hsD
  have hl := h.alen rfl
  have cr := h.cr.frame ent adm hb hs st (used' := used0 + step + 1) hR (sibW_frame _ _ _ _)
    (by have := h.hT; have := dD_lt m a; omega) (fun _ => by rw [hl]; omega)
  have hm : v.mem = writes u.mem (sibW e step (qNext m a T step q) (sibLo m a i s T step q)
      ((refL m a i s).depth - (step + 1))) := st.mem
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := sib_words (step := step) big u.mem (qNext m a T step q)
    (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))
  refine ⟨⟨cr, st.pc, st.known 10 _ r10, st.known 11 _ r11, st.known 12 _ r12, st.known 13 _ r13, st.known 14 _ r14,
      by rw [hm, w5], by rw [hm, w6], sl, by omega, sa, hl⟩, ?_⟩
  exact lv_keepW ent h.cr.st (frame_keepW adm hb st (sibW_frame _ _ _ _))

/-- The state at label 36 after a turn in pass 1. -/
theorem at36_turn1 (hsT : step < T) (hsD : step < (refL m a i s).depth) (adm : Adm b e m a) (hb : 192 ≤ b)
    (h : At36 b e m a 1 lv w i s used0 acc T step q nodes u) {v t : CPU}
    (hm : v.mem = writes u.mem (sibW e step (qNext m a T step q) (sibLo m a i s T step q)
      ((refL m a i s).depth - (step + 1))))
    (fw : ∀ k, k + 8 ≤ 192 → t.mem.read64 (sp1 e + ofN k) = v.mem.read64 (sp1 e + ofN k))
    (hpc : t.pc = e.base + ofN 0x9c4)
    (cr : Cr b e m a 1 lv w i s (used0 + step + 1)
      (acc ++ nodes ++ [sibR m a i s (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))]) t) :
    At36 b e m a 1 lv w i s used0 acc T (step + 1) (qNext m a T step q)
      (nodes ++ [sibR m a i s (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))]) t := by
  have big : 192 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hl := h.alen rfl
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := sib_words (step := step) big u.mem (qNext m a T step q)
    (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))
  refine ⟨by rw [← List.append_assoc]; exact cr, hpc, ?_, ?_, ?_, ?_, h.hT, by omega, by omega, q_next_lt h.qlt,
    (tl_step hsT hsD).trans h.tl, fun _ => by rw [← List.append_assoc, List.length_append, hl]; rfl⟩
  · rw [show sp1 e + 0x50 = sp1 e + ofN 80 from rfl, fw 80 (by omega)]
    show v.mem.read64 (sp1 e + 0x50) = _
    rw [hm, w1]; exact h.tW
  · rw [show sp1 e + 0x58 = sp1 e + ofN 88 from rfl, fw 88 (by omega)]
    show v.mem.read64 (sp1 e + 0x58) = _
    rw [hm, w2]; exact h.dW
  · rw [show sp1 e + 0x40 = sp1 e + ofN 64 from rfl, fw 64 (by omega)]
    show v.mem.read64 (sp1 e + 0x40) = _
    rw [hm, w3]
  · rw [show sp1 e + 0x48 = sp1 e + ofN 72 from rfl, fw 72 (by omega)]
    show v.mem.read64 (sp1 e + 0x48) = _
    rw [hm, w4]

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A turn of the tree loop in pass 0** in both runs. -/
theorem Pr.turn0 (hs₁ : 144 ≤ scr m₁ a) {lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc₁ acc₂ : List ByteArray}
    {T step q : Nat} {nodes₁ nodes₂ : List ByteArray} {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : At36 bound e₁ m₁ a 0 lv w i s used0 acc₁ T step q nodes₁ u₁)
    (h₂ : At36 bound e₂ m₂ a 0 lv w i s used0 acc₂ T step q nodes₂ u₂) (hsT : step < T)
    (hsD : step < (refL m₁ a i s).depth) (lvb : LvB lv u₁ u₂) :
    ∃ t₁ t₂ A, SegP e₁ e₂ u₁ t₁ u₂ t₂ A 17 [] ∧
      At36 bound e₁ m₁ a 0 lv w i s used0 acc₁ T (step + 1) (qNext m₁ a T step q)
        (nodes₁ ++ [sibR m₁ a i s (sibLo m₁ a i s T step q) ((refL m₁ a i s).depth - (step + 1))]) t₁ ∧
      At36 bound e₂ m₂ a 0 lv w i s used0 acc₂ T (step + 1) (qNext m₁ a T step q)
        (nodes₂ ++ [sibR m₁ a i s (sibLo m₁ a i s T step q) ((refL m₁ a i s).depth - (step + 1))]) t₂ ∧
      LvB lv t₁ t₂ := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hsD₂ : step < (refL m₂ a i s).depth := by rw [hL]; exact hsD
  have B₁ := rTurn_acc pr.ent₁ pr.adm₁ hb h₁ hsT hsD
  have B₂ := rTurn_acc pr.ent₂ pr.adm₂ hb h₂ hsT hsD₂
  have R₁ := B₁.trans (q1 hfq (brT (T := 0x9c4) at_180 (by imgB) (by decide) rfl rfl (by decide) (by decide)))
  have R₂ := B₂.trans (q1 hfq (brT (T := 0x9c4) at_180 (by imgB) (by decide) rfl rfl (by decide) (by decide)))
  obtain ⟨t₁, g₁, st₁⟩ := R₁.1 h₁.cr.placed u₁ (h₁.cr.start h₁.pc)
  obtain ⟨t₂, g₂, st₂⟩ := R₂.1 h₂.cr.placed u₂ (h₂.cr.start h₂.pc)
  have cr₁ := h₁.cr.frame pr.ent₁ pr.adm₁ hb hs₁ st₁ (used' := used0 + step + 1) (by unfold viewK viewT; wkr)
    (turnW_frame _) (by have := h₁.hT; have := dD_lt m₁ a; omega) (fun h1 => absurd h1 (by decide))
  have cr₂ := h₂.cr.frame pr.ent₂ pr.adm₂ hb hs₂ st₂ (used' := used0 + step + 1) (by unfold viewK viewT; wkr)
    (turnW_frame _) (by have := h₂.hT; have := dD_lt m₂ a; omega) (fun h1 => absurd h1 (by decide))
  have k₁ := lv_keepW pr.ent₁ h₁.cr.st (frame_keepW pr.adm₁ hb st₁ (turnW_frame _))
  have k₂ := lv_keepW pr.ent₂ h₂.cr.st (frame_keepW pr.adm₂ hb st₂ (turnW_frame _))
  have A₁ := at36_turn0 hsT hsD pr.adm₁ hb h₁ st₁.pc st₁.mem cr₁
  have A₂ := at36_turn0 hsT hsD₂ pr.adm₂ hb h₂ st₂.pc st₂.mem cr₂
  rw [pr.sibLo_same hag, pr.qNext_same, hL, pr.sibR_same hag] at A₂
  exact ⟨t₁, t₂, _, SegP.mk' (Seg.lift h₁.cr.auth g₁) (Seg.lift h₂.cr.auth g₂)
    (by simp only [rTurn_acc_A, pr.base, pr.sp, pr.sp1_same]), A₁, A₂, lvb.step k₁ k₂⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **A turn of the tree loop in pass 1** in both runs: the call of `ssz_subtree_root`. -/
theorem Pr.turn1 (hsf : SubFin) (hbig : ¬scr m₁ a < nScr m₁ a) {lv w i : Nat} {s : SlotRef} {used0 : Nat}
    {acc₁ acc₂ : List ByteArray} {T step q : Nat} {nodes₁ nodes₂ : List ByteArray} {u₁ u₂ : CPU}
    (hag : SlotAgree m₁ m₂ a.type i s) (h₁ : At36 bound e₁ m₁ a 1 lv w i s used0 acc₁ T step q nodes₁ u₁)
    (h₂ : At36 bound e₂ m₂ a 1 lv w i s used0 acc₂ T step q nodes₂ u₂) (hsT : step < T)
    (hsD : step < (refL m₁ a i s).depth) (lvb : LvB lv u₁ u₂) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
      At36 bound e₁ m₁ a 1 lv w i s used0 acc₁ T (step + 1) (qNext m₁ a T step q)
        (nodes₁ ++ [sibR m₁ a i s (sibLo m₁ a i s T step q) ((refL m₁ a i s).depth - (step + 1))]) t₁ ∧
      At36 bound e₂ m₂ a 1 lv w i s used0 acc₂ T (step + 1) (qNext m₁ a T step q)
        (nodes₂ ++ [sibR m₁ a i s (sibLo m₁ a i s T step q) ((refL m₁ a i s).depth - (step + 1))]) t₂ ∧
      LvB lv t₁ t₂ := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hbig
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hsD₂ : step < (refL m₂ a i s).depth := by rw [hL]; exact hsD
  obtain ⟨B₁, hR₁, r10₁, r11₁, r12₁, r13₁, r14₁⟩ := rTurn1_acc pr.ent₁ pr.adm₁ hb h₁ hsT hsD
  obtain ⟨B₂, hR₂, r10₂, r11₂, r12₂, r13₂, r14₂⟩ := rTurn1_acc pr.ent₂ pr.adm₂ hb h₂ hsT hsD₂
  obtain ⟨v₁, g₁, st₁⟩ := B₁.1 h₁.cr.placed u₁ (h₁.cr.start h₁.pc)
  obtain ⟨v₂, g₂, st₂⟩ := B₂.1 h₂.cr.placed u₂ (h₂.cr.start h₂.pc)
  obtain ⟨AS₁, kp₁⟩ := turn1_atS pr.ent₁ pr.adm₁ hb hs₁ h₁ hsT hsD st₁ hR₁ r10₁ r11₁ r12₁ r13₁ r14₁
  obtain ⟨AS₂, kp₂⟩ := turn1_atS pr.ent₂ pr.adm₂ hb hs₂ h₂ hsT hsD₂ st₂ hR₂ r10₂ r11₂ r12₂ r13₂ r14₂
  rw [pr.sibLo_same hag, hL] at AS₂
  have S0 := SegP.mk' (Seg.lift h₁.cr.auth g₁) (Seg.lift h₂.cr.auth g₂)
    (by
      delta rTurn1_acc_A
      simp only [pr.base, pr.sp, pr.sp1_same])
  have lv0 : LvB lv v₁ v₂ := lvb.step kp₁ kp₂
  obtain ⟨o₁, o₂, A1, n1, cs1, S1, opc₁, opc₂, cr₁, cr₂, lv1, fk₁, fk₂⟩ := pr.callS2 hsf hbig hag AS₁ AS₂ lv0 at_1a6
    (by imgB) (by decide) (by decide)
  have opc₁' : o₁.pc = e₁.base + ofN 0xa1a := by
    rw [opc₁, AS₁.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have opc₂' : o₂.pc = e₂.base + ofN 0xa1a := by
    rw [opc₂, AS₂.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have J₁ : RQ Tr e₁.base o₁ (Q bound e₁ m₁ a) 0xa1a [] (viewK m₁ a e₁ lv w (used0 + step + 1)) 0x9c4 []
      (viewK m₁ a e₁ lv w (used0 + step + 1)) [.fetch (e₁.base + ofN 0xa1a) 2] 1 :=
    q1 hfq (jumpR at_1aa (by imgB) (by decide) (T := 0x9c4) (by decide))
  have J₂ : RQ Tr e₂.base o₂ (Q bound e₂ m₂ a) 0xa1a [] (viewK m₂ a e₂ lv w (used0 + step + 1)) 0x9c4 []
      (viewK m₂ a e₂ lv w (used0 + step + 1)) [.fetch (e₂.base + ofN 0xa1a) 2] 1 :=
    q1 hfq (jumpR at_1aa (by imgB) (by decide) (T := 0x9c4) (by decide))
  obtain ⟨t₁, t₂, S2, st₁', st₂', c₁, c₂⟩ := pr.runP hs₁ cr₁ cr₂ opc₁' opc₂' J₁ J₂ (fun _ _ h => h) (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil) (fun y hy => absurd hy List.not_mem_nil) (by rw [pr.base])
  have lv2 : LvB lv t₁ t₂ := by
    have e1 : ∀ j < 80, t₁.mem.read8 (addr (lv + j)) = o₁.mem.read8 (addr (lv + j)) := fun j _ => by
      rw [show t₁.mem = o₁.mem from st₁'.mem]
    have e2 : ∀ j < 80, t₂.mem.read8 (addr (lv + j)) = o₂.mem.read8 (addr (lv + j)) := fun j _ => by
      rw [show t₂.mem = o₂.mem from st₂'.mem]
    exact lv1.step e1 e2 |> fun h => h
  have c₂' : Cr bound e₂ m₂ a 1 lv w i s (used0 + step + 1)
      (acc₂ ++ nodes₂ ++ [sibR m₂ a i s (sibLo m₂ a i s T step q) ((refL m₂ a i s).depth - (step + 1))]) t₂ := by
    rw [pr.sibR_same hag, pr.sibLo_same hag, hL]; exact c₂
  have A₁ := at36_turn1 hsT hsD pr.adm₁ hb h₁ (v := v₁) (t := t₁) st₁.mem
    (fun k hk => by rw [show t₁.mem = o₁.mem from st₁'.mem]; exact fk₁ k hk) st₁'.pc c₁
  have A₂ := at36_turn1 hsT hsD₂ pr.adm₂ hb h₂ (v := v₂) (t := t₂) st₂.mem
    (fun k hk => by rw [show t₂.mem = o₂.mem from st₂'.mem]; exact fk₂ k hk) st₂'.pc c₂'
  rw [pr.sibLo_same hag, pr.qNext_same, hL, pr.sibR_same hag] at A₂
  exact ⟨t₁, t₂, _, _, _, ((S0.trans S1).trans S2), A₁, A₂, lv2⟩

end

end Ssz.RISCV64.ssz_build_proof
