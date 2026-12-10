import SszProofs.RISCV64.ssz_build_proof.PubCallS2
import SszProofs.RISCV64.ssz_build_proof.PubCallP
import SszProofs.RISCV64.ssz_build_proof.Level3

/-! `ssz_build_proof` public trace, level induction: the mixin level whose last index bit is 1 in pass 1
(`Pr.caseMixR1`): the block to the call, the call of `ssz_subtree_root` with the range `(0, depth)`
(`Pr.callS2`), the jump to label 70. -/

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
open Ssz.Reference (proofSpineRoot)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxHeartbeats 4000000 in
/-- The state at the call of the right turn (`AtS`) from the block's end state, and the `Level` bytes kept. -/
theorem mixR1_atS (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a 1 lv w i s used acc u) (hl : acc.length = used) (hu : used < dD m a)
    {R : Regs} {v : CPU} (st : St Tr e.base u 0xc6a (rangeW e 0 (refL m a i s).depth) R v)
    (hR : ∀ x y, viewK m a e lv w (used + 1) x = some y → R x = some y)
    (r10 : R 10 = some (ofN (a.scratch + 96))) (r11 : R 11 = some (ofN lv)) (r12 : R 12 = some (sp1 e + 0x20))
    (r13 : R 13 = some (ofN w)) (r14 : R 14 = some (ofN (nodeAt m a used))) :
    AtS b e m a lv w i s used acc 0 (refL m a i s).depth 0xc6a v ∧
      ∀ j < 80, v.mem.read8 (addr (lv + j)) = u.mem.read8 (addr (lv + j)) := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hW : ∀ y ∈ rangeW e 0 (refL m a i s).depth, ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ y.1 = sp1 e + ofN k := by
    intro y hy
    simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨32, by omega, by omega, by omega, rfl⟩
    · exact ⟨40, by omega, by omega, by omega, rfl⟩
  have cr := h.frame ent adm hb hs st (used' := used + 1) hR hW (by omega) (fun _ => by omega)
  refine ⟨⟨cr, st.pc, st.known 10 _ r10, st.known 11 _ r11, st.known 12 _ r12, st.known 13 _ r13, st.known 14 _ r14,
    by rw [st.mem]; unfold rangeW
       rw [snoc_miss _ _ (fr_sepL big (y := sp1 e + 32) (x := sp1 e + 40) (j := 40) (k := 32) rfl rfl (by decide)
         (by decide) (by decide) (by decide) (by decide)), snoc_hit],
    by rw [st.mem]; unfold rangeW; rw [snoc_hit],
    Nat.two_pow_pos 64, le_refl _, Or.inl (Nat.zero_mod _), hl⟩, ?_⟩
  exact lv_keepW ent h.st (frame_keepW adm hb st hW)


set_option maxHeartbeats 4000000 in
/-- The state at the call of the right turn (`AtS`) from the block's end state, and the `Level` bytes kept. -/
theorem mixR1p_atP (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a 1 lv w i s used acc u) (hl : acc.length = used) (hu : used < dD m a) (hd : (refL m a i s).depth = depthSpine)
    {R : Regs} {v : CPU} (st : St Tr e.base u 0xc72 (rangeW e 0 0) R v)
    (hR : ∀ x y, viewK m a e lv w (used + 1) x = some y → R x = some y)
    (r10 : R 10 = some (ofN (a.scratch + 96))) (r11 : R 11 = some (ofN lv)) (r12 : R 12 = some (sp1 e + 0x20))
    (r13 : R 13 = some (ofN w)) (r14 : R 14 = some (ofN (nodeAt m a used))) :
    AtP b e m a lv w i s used acc 0 0 0xc72 v ∧
      ∀ j < 80, v.mem.read8 (addr (lv + j)) = u.mem.read8 (addr (lv + j)) := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hW : ∀ y ∈ rangeW e 0 0, ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ y.1 = sp1 e + ofN k := by
    intro y hy
    simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨32, by omega, by omega, by omega, rfl⟩
    · exact ⟨40, by omega, by omega, by omega, rfl⟩
  have cr := h.frame ent adm hb hs st (used' := used + 1) hR hW (by omega) (fun _ => by omega)
  refine ⟨⟨cr, st.pc, st.known 10 _ r10, st.known 11 _ r11, st.known 12 _ r12, st.known 13 _ r13, st.known 14 _ r14,
    by rw [st.mem]; unfold rangeW
       rw [snoc_miss _ _ (fr_sepL big (y := sp1 e + 32) (x := sp1 e + 40) (j := 40) (k := 32) rfl rfl (by decide)
         (by decide) (by decide) (by decide) (by decide)), snoc_hit],
    by rw [st.mem]; unfold rangeW; rw [snoc_hit],
    Nat.two_pow_pos 64, hd, ⟨0, Nat.zero_le _, rfl, Ssz.Reference.spineLo_zero.symm⟩, hl⟩, ?_⟩
  exact lv_keepW ent h.st (frame_keepW adm hb st hW)

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **A mixin level, last index bit 1, pass 1**: the node is the subtree root of `(0, depth)`; label 31 to
label 70 in both runs. -/
theorem Pr.caseMixR1 (hsf : SubFin) (hbig : ¬scr m₁ a < nScr m₁ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : Cr bound e₁ m₁ a 1 lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xbec)
    (h₂ : Cr bound e₂ m₂ a 1 lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xbec) (lvb : LvB lv u₁ u₂)
    (hl₁ : acc₁.length = used) (hl₂ : acc₂.length = used) (hu : used < dD m₁ a)
    (hmx : (refL m₁ a i s).mixin ≠ 0) (hbit : bitM m₁ a used = 1) (hl1 : dD m₁ a - used - 1 = 0)
    (hd : (refL m₁ a i s).depth ≠ depthSpine) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
      OutP e₁ m₁ a 1 acc₁ (.ok [sibR m₁ a i s 0 (refL m₁ a i s).depth]) t₁ ∧
      OutP e₂ m₂ a 1 acc₂ (.ok [sibR m₁ a i s 0 (refL m₁ a i s).depth]) t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hmx₂ : (refL m₂ a i s).mixin ≠ 0 := by rw [hL]; exact hmx
  have hbit₂ : bitM m₂ a used = 1 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  have hl1₂ : dD m₂ a - used - 1 = 0 := by rw [pr.dD_same]; exact hl1
  obtain ⟨B₁, hR₁, r10₁, r11₁, r12₁, r13₁, r14₁⟩ := mixR1_acc pr.ent₁ pr.adm₁ hb h₁ hu hmx hbit hl1 hd
  obtain ⟨B₂, hR₂, r10₂, r11₂, r12₂, r13₂, r14₂⟩ := mixR1_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hmx₂ hbit₂ hl1₂ (by rw [hL]; exact hd)
  obtain ⟨v₁, g₁, st₁⟩ := B₁.1 h₁.placed u₁ (h₁.start pc₁)
  obtain ⟨v₂, g₂, st₂⟩ := B₂.1 h₂.placed u₂ (h₂.start pc₂)
  obtain ⟨AS₁, kp₁⟩ := mixR1_atS pr.ent₁ pr.adm₁ hb hs₁ h₁ hl₁ hu st₁ hR₁ r10₁ r11₁ r12₁ r13₁ r14₁
  obtain ⟨AS₂, kp₂⟩ := mixR1_atS pr.ent₂ pr.adm₂ hb hs₂ h₂ hl₂ hu₂ st₂ hR₂ r10₂ r11₂ r12₂ r13₂ r14₂
  rw [hL] at AS₂
  have S0 := SegP.mk' (Seg.lift h₁.auth g₁) (Seg.lift h₂.auth g₂)
    (by simp only [mixR1_acc_A, r31m_acc_A, r31mix_acc_A, pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.nd_same,
      pr.nodeAt_same, hL])
  have lv0 : LvB lv v₁ v₂ := lvb.step kp₁ kp₂
  obtain ⟨o₁, o₂, A1, n1, cs1, S1, opc₁, opc₂, cr₁, cr₂, lv1, -, -⟩ := pr.callS2 hsf hbig hag AS₁ AS₂ lv0 at_15a
    (by imgB) (by decide) (by decide)
  have opc₁' : o₁.pc = e₁.base + ofN 0xc6e := by
    rw [opc₁, AS₁.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have opc₂' : o₂.pc = e₂.base + ofN 0xc6e := by
    rw [opc₂, AS₂.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have J₁ : RQ Tr e₁.base o₁ (Q bound e₁ m₁ a) 0xc6e [] (viewK m₁ a e₁ lv w (used + 1)) 0xe1c []
      (viewK m₁ a e₁ lv w (used + 1)) [.fetch (e₁.base + ofN 0xc6e) 2] 1 :=
    q1 hfq (jumpR at_15e (by imgB) (by decide) (T := 0xe1c) (by decide))
  have J₂ : RQ Tr e₂.base o₂ (Q bound e₂ m₂ a) 0xc6e [] (viewK m₂ a e₂ lv w (used + 1)) 0xe1c []
      (viewK m₂ a e₂ lv w (used + 1)) [.fetch (e₂.base + ofN 0xc6e) 2] 1 :=
    q1 hfq (jumpR at_15e (by imgB) (by decide) (T := 0xe1c) (by decide))
  obtain ⟨t₁, t₂, S2, st₁', st₂', c₁, c₂⟩ := pr.runP hs₁ cr₁ cr₂ opc₁' opc₂' J₁ J₂ (fun _ _ h => h) (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil) (fun y hy => absurd hy List.not_mem_nil) (by rw [pr.base])
  have eu : used + 1 = dD m₁ a := by omega
  have eu₂ : used + 1 = dD m₂ a := by rw [pr.dD_same]; exact eu
  rw [eu] at c₁
  rw [eu₂] at c₂
  exact ⟨t₁, t₂, _, _, _, (S0.trans S1).trans S2,
    ⟨st₁'.pc, ⟨lv, w, i, s, c₁⟩, fun _ => by rw [List.length_append, List.length_singleton, hl₁]; omega⟩,
    ⟨st₂'.pc, ⟨lv, w, i, s, c₂⟩, fun _ => by rw [List.length_append, List.length_singleton, hl₂]; omega⟩⟩


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **A mixin level, last index bit 1, pass 1**: the node is the progressive root; label 31 to
label 70 in both runs. -/
theorem Pr.caseMixR1p (hbig : ¬scr m₁ a < nScr m₁ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : Cr bound e₁ m₁ a 1 lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0xbec)
    (h₂ : Cr bound e₂ m₂ a 1 lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0xbec) (lvb : LvB lv u₁ u₂)
    (hl₁ : acc₁.length = used) (hl₂ : acc₂.length = used) (hu : used < dD m₁ a)
    (hmx : (refL m₁ a i s).mixin ≠ 0) (hbit : bitM m₁ a used = 1) (hl1 : dD m₁ a - used - 1 = 0)
    (hd : (refL m₁ a i s).depth = depthSpine) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
      OutP e₁ m₁ a 1 acc₁ (.ok [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) 0 0]) t₁ ∧
      OutP e₂ m₂ a 1 acc₂ (.ok [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) 0 0]) t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hu₂ : used < dD m₂ a := by rw [pr.dD_same]; exact hu
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hmx₂ : (refL m₂ a i s).mixin ≠ 0 := by rw [hL]; exact hmx
  have hbit₂ : bitM m₂ a used = 1 := by unfold bitM at hbit ⊢; rw [pr.index_same, pr.dD_same]; exact hbit
  have hl1₂ : dD m₂ a - used - 1 = 0 := by rw [pr.dD_same]; exact hl1
  obtain ⟨B₁, hR₁, r10₁, r11₁, r12₁, r13₁, r14₁⟩ := mixR1p_acc pr.ent₁ pr.adm₁ hb h₁ hu hmx hbit hl1 hd
  obtain ⟨B₂, hR₂, r10₂, r11₂, r12₂, r13₂, r14₂⟩ := mixR1p_acc pr.ent₂ pr.adm₂ hb h₂ hu₂ hmx₂ hbit₂ hl1₂ (by rw [hL]; exact hd)
  obtain ⟨v₁, g₁, st₁⟩ := B₁.1 h₁.placed u₁ (h₁.start pc₁)
  obtain ⟨v₂, g₂, st₂⟩ := B₂.1 h₂.placed u₂ (h₂.start pc₂)
  obtain ⟨AS₁, kp₁⟩ := mixR1p_atP pr.ent₁ pr.adm₁ hb hs₁ h₁ hl₁ hu hd st₁ hR₁ r10₁ r11₁ r12₁ r13₁ r14₁
  obtain ⟨AS₂, kp₂⟩ := mixR1p_atP pr.ent₂ pr.adm₂ hb hs₂ h₂ hl₂ hu₂ (by rw [hL]; exact hd) st₂ hR₂ r10₂ r11₂ r12₂ r13₂ r14₂
  have S0 := SegP.mk' (Seg.lift h₁.auth g₁) (Seg.lift h₂.auth g₂)
    (by simp only [mixR1p_acc_A, r31m_acc_A, r31mix_acc_A, pr.base, pr.sp, pr.sp1_same, pr.dD_same, pr.nd_same,
      pr.nodeAt_same, hL])
  have lv0 : LvB lv v₁ v₂ := lvb.step kp₁ kp₂
  obtain ⟨o₁, o₂, A1, n1, cs1, S1, opc₁, opc₂, cr₁, cr₂, lv1, -, -⟩ := pr.callP2 hbig hag AS₁ AS₂ lv0 at_162
    (by imgB) (by decide) (by decide)
  have opc₁' : o₁.pc = e₁.base + ofN 0xc76 := by
    rw [opc₁, AS₁.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have opc₂' : o₂.pc = e₂.base + ofN 0xc76 := by
    rw [opc₂, AS₂.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have J₁ : RQ Tr e₁.base o₁ (Q bound e₁ m₁ a) 0xc76 [] (viewK m₁ a e₁ lv w (used + 1)) 0xe1c []
      (viewK m₁ a e₁ lv w (used + 1)) [.fetch (e₁.base + ofN 0xc76) 2] 1 :=
    q1 hfq (jumpR at_166 (by imgB) (by decide) (T := 0xe1c) (by decide))
  have J₂ : RQ Tr e₂.base o₂ (Q bound e₂ m₂ a) 0xc76 [] (viewK m₂ a e₂ lv w (used + 1)) 0xe1c []
      (viewK m₂ a e₂ lv w (used + 1)) [.fetch (e₂.base + ofN 0xc76) 2] 1 :=
    q1 hfq (jumpR at_166 (by imgB) (by decide) (T := 0xe1c) (by decide))
  obtain ⟨t₁, t₂, S2, st₁', st₂', c₁, c₂⟩ := pr.runP hs₁ cr₁ cr₂ opc₁' opc₂' J₁ J₂ (fun _ _ h => h) (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil) (fun y hy => absurd hy List.not_mem_nil) (by rw [pr.base])
  have eu : used + 1 = dD m₁ a := by omega
  have eu₂ : used + 1 = dD m₂ a := by rw [pr.dD_same]; exact eu
  rw [eu] at c₁
  rw [eu₂] at c₂
  exact ⟨t₁, t₂, _, _, _, (S0.trans S1).trans S2,
    ⟨st₁'.pc, ⟨lv, w, i, s, c₁⟩, fun _ => by rw [List.length_append, List.length_singleton, hl₁]; omega⟩,
    ⟨st₂'.pc, ⟨lv, w, i, s, c₂⟩, fun _ => by rw [List.length_append, List.length_singleton, hl₂]; omega⟩⟩

end

end Ssz.RISCV64.ssz_build_proof
