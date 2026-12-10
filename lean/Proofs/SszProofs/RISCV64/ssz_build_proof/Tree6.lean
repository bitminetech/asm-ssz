import SszProofs.RISCV64.ssz_build_proof.Tree5
import SszProofs.RISCV64.ssz_build_proof.CallZ

/-! `ssz_build_proof`: a turn of the tree loop in pass 1 (`turn1`, label 36 to label 36): the
sibling range, the call of `ssz_subtree_root` writing the node of the turn, the jump back. -/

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
open Ssz.Reference (idxBit treeLoop valueLevel)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
  {acc : List ByteArray} {base TD T step q : Nat} {nodes : List ByteArray} {u : CPU}

theorem sibW_frame (step q lo dp : Nat) :
    ∀ y ∈ sibW e step q lo dp, ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ y.1 = sp1 e + ofN k := by
  intro y hy
  simp only [sibW, List.mem_append, List.mem_singleton] at hy
  rcases hy with (hy | rfl) | rfl
  · exact turnW_frame q y hy
  · exact ⟨32, by omega, by omega, by omega, rfl⟩
  · exact ⟨40, by omega, by omega, by omega, rfl⟩

/-- The frame words after the stores of a turn in pass 1. -/
theorem sib_words (big : 208 ≤ (e.cpu.reg 2).toNat) (M : Memory) (q' lo dp : Nat) :
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x50) = M.read64 (sp1 e + 0x50) ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x58) = M.read64 (sp1 e + 0x58) ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x60) = M.read64 (sp1 e + 0x60) ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x40) = ofN q' ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x48) = ofN (step + 1) ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x20) = ofN lo ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x28) = ofN dp := by
  have S := fun (y x : Addr) (j k : Nat) (hy : y = sp1 e + ofN k) (hx : x = sp1 e + ofN j) (hj : j % 8 = 0)
    (hk : k % 8 = 0) (hjk : j ≠ k) (hj' : j + 8 ≤ 208) (hk' : k + 8 ≤ 208) =>
    fr_sepL (e := e) big hy hx hj hk hjk hj' hk'
  obtain ⟨w1, w2, wb, w3, w4, -⟩ := turn_words (step := step) big M q'
  unfold sibW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, snoc_hit _ _ _ _⟩
  · rw [snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 40) 40 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 32) 32 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), w1]
  · rw [snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 40) 40 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 32) 32 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), w2]
  · rw [snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 40) 40 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 32) 32 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), wb]
  · rw [snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 40) 40 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 32) 32 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), w3]
  · rw [snoc_miss _ _ (S (sp1 e + 72) (sp1 e + 40) 40 72 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 72) (sp1 e + 32) 32 72 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), w4]
  · rw [snoc_miss _ _ (S (sp1 e + 32) (sp1 e + 40) 40 32 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A turn of the tree loop in pass 1, no carry. -/
theorem turn1n (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : At36 b e m a 1 lv w i s used0 acc base TD T step q nodes u) (hsT : step < T) (hsD : step < TD)
    (hc : sibLo m a base TD T step q < 2 ^ 64) :
    ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 40 + sub12 ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧
      At36 b e m a 1 lv w i s used0 acc base TD T (step + 1) (qNext m a T step q)
        (nodes ++ [sibR m a i s (sibLo m a base TD T step q) (TD - (step + 1))]) t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hs := big_scr ent.1.1 hbig
  have hs' : 144 ≤ scr m a := by omega
  obtain ⟨sl, sx⟩ := sib_facts (m := m) (a := a) (T := T) h.qlt hsD h.TDle
  have sa := rs_sib (D := (refL m a i s).depth) h.rs sx (by omega)
  obtain ⟨A0, R, R0, hR, r10, r11, r12, r13, r14⟩ := rTurn1n ent adm (by omega) h hsT hsD hc
  obtain ⟨v, g0, st⟩ := R0.1 h.cr.placed u (h.cr.start h.pc)
  have hl := h.alen rfl
  have cr := h.cr.frame ent adm (by omega) hs' st (used' := used0 + step + 1) hR (sibW_frame _ _ _ _)
    (by have := h.hT; have := dD_lt m a; omega) (fun _ => by rw [hl]; omega)
  have hm : v.mem = writes u.mem (sibW e step (qNext m a T step q) (sibLo m a base TD T step q)
      (TD - (step + 1))) := st.mem
  obtain ⟨w1, w2, wb, w3, w4, w5, w6⟩ := sib_words (step := step) big u.mem (qNext m a T step q)
    (sibLo m a base TD T step q) (TD - (step + 1))
  have AS : AtS b e m a lv w i s (used0 + step) (acc ++ nodes) (sibLo m a base TD T step q)
      (TD - (step + 1)) 0xcee v :=
    ⟨cr, st.pc, st.known 10 _ r10, st.known 11 _ r11, st.known 12 _ r12, st.known 13 _ r13, st.known 14 _ r14,
      by rw [hm, w5], by rw [hm, w6], hc, by have := h.TDd; omega, sa, hl⟩
  obtain ⟨out, A1, n1, cs1, g1, q1', hn1, hc1, opc, cr1, fk⟩ := callS ent adm hb hbig AS at_1de (by imgB) (by decide)
    (by decide)
  have R2 : RQ Tr e.base out (Q b e m a) 0xcf2 [] (viewK m a e lv w (used0 + step + 1)) 0xc94 []
      (viewK m a e lv w (used0 + step + 1)) [.fetch (e.base + ofN 0xcf2) 2] 1 :=
    q1 hfq (jumpR at_1e2 (by imgB) (by decide) (T := 0xc94) (by decide))
  have opc' : out.pc = e.base + ofN 0xcf2 := by
    rw [opc, AS.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  obtain ⟨t, g2, q2', st2, cr2⟩ := cr1.run ent adm (by omega) hs' opc' R2 (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil)
  have htm : t.mem = out.mem := st2.mem
  have fw : ∀ k, k + 8 ≤ 208 → t.mem.read64 (sp1 e + ofN k) = v.mem.read64 (sp1 e + ofN k) := fun k hk => by
    rw [htm]; exact fk k hk
  refine ⟨t, A0 ++ A1 ++ _, 33 + n1 + 1, [] ++ cs1 ++ [], ((Seg.lift h.cr.auth g0).trans g1).trans g2, ?_, ?_, ?_,
    ⟨by rw [← List.append_assoc]; exact cr2, st2.pc, ?_, ?_, ?_, ?_, ?_, h.hT, by omega, by omega, h.TDle, h.TDd, h.rs, h.b64, q_next_lt h.qlt,
      (tl_step hsT hsD).trans h.tl, fun _ => by rw [← List.append_assoc, List.length_append, hl]; rfl⟩⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R0.2 x hx
    · exact q1' x hx
    · exact q2' x hx
  · omega
  · intro c hc
    simp only [List.nil_append, List.append_nil] at hc
    exact hc1 c hc
  · rw [show sp1 e + 0x50 = sp1 e + ofN 80 from rfl, fw 80 (by omega)]
    show v.mem.read64 (sp1 e + 0x50) = _
    rw [hm, w1]; exact h.tW
  · rw [show sp1 e + 0x58 = sp1 e + ofN 88 from rfl, fw 88 (by omega)]
    show v.mem.read64 (sp1 e + 0x58) = _
    rw [hm, w2]; exact h.dW
  · rw [show sp1 e + 0x60 = sp1 e + ofN 96 from rfl, fw 96 (by omega)]
    show v.mem.read64 (sp1 e + 0x60) = _
    rw [hm, wb]; exact h.bW
  · rw [show sp1 e + 0x40 = sp1 e + ofN 64 from rfl, fw 64 (by omega)]
    show v.mem.read64 (sp1 e + 0x40) = _
    rw [hm, w3]
  · rw [show sp1 e + 0x48 = sp1 e + ofN 72 from rfl, fw 72 (by omega)]
    show v.mem.read64 (sp1 e + 0x48) = _
    rw [hm, w4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A turn of the tree loop in pass 1 with a carry: the zero root of the sibling depth is copied
into the node (label 46). -/
theorem turn1c (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : At36 b e m a 1 lv w i s used0 acc base TD T step q nodes u) (hsT : step < T) (hsD : step < TD)
    (hc : ¬sibLo m a base TD T step q < 2 ^ 64) :
    ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 40 + sub12 ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧
      At36 b e m a 1 lv w i s used0 acc base TD T (step + 1) (qNext m a T step q)
        (nodes ++ [sibR m a i s (sibLo m a base TD T step q) (TD - (step + 1))]) t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hs := big_scr ent.1.1 hbig
  have hs' : 144 ≤ scr m a := by omega
  obtain ⟨A0, R, R0, hR, r6, r14⟩ := rTurn1c ent adm (by omega) hs' h hsT hsD hc
  obtain ⟨v, g0, st⟩ := R0.1 h.cr.placed u (h.cr.start h.pc)
  have hl := h.alen rfl
  have hk : used0 + step < dD m a := by have := h.hT; omega
  have cr := h.cr.frame ent adm (by omega) hs' st (used' := used0 + step + 1) hR
    (fun y hy => turnW_frame _ y hy)
    (by have := h.hT; have := dD_lt m a; omega) (fun _ => by rw [hl]; omega)
  have hm : v.mem = writes u.mem (turnW e step (qNext m a T step q)) := st.mem
  obtain ⟨w1, w2, wb, w3, w4, w5⟩ := turn_words (step := step) big u.mem (qNext m a T step q)
  have hbf := ssz_hash_tree_root.base_fit adm
  have zf : (ssz_hash_tree_root.zv e.base).toNat + 2080 ≤ 2 ^ 64 := by
    rw [ssz_hash_tree_root.zv_toNat hbf]; have := span_ge; omega
  have zA := ssz_hash_tree_root.zv_al adm
  have d64 := h.TDle
  obtain ⟨-, -, hbr⟩ := cr.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hk hbr
  have bF := (facts ent adm).bF
  have hnF : nodeAt m a (used0 + step) + 32 ≤ 2 ^ 64 := by unfold nodeAt at o2 ⊢; omega
  have hsrc : ∀ p, Within ((ssz_hash_tree_root.zv e.base).toNat + 32 * (TD - (step + 1))) 32 p →
      Machine.image e p := fun p hp => ssz_hash_tree_root.zt_image adm (by unfold Within at hp ⊢; omega)
  have hdst : ∀ p, Within (nodeAt m a (used0 + step)) 32 p → writable m a p := fun p hp =>
    (callW_br ent hs' o1 o2 hp).1
  have hap : (ssz_hash_tree_root.zv e.base).toNat + 32 * (TD - (step + 1)) + 32 ≤ nodeAt m a (used0 + step) ∨
      nodeAt m a (used0 + step) + 32 ≤ (ssz_hash_tree_root.zv e.base).toNat + 32 * (TD - (step + 1)) := by
    have := ssz_hash_tree_root.zt_apart adm (x := nodeAt m a (used0 + step)) (n := 32) (by omega) hnF hdst
    unfold Apart at this; omega
  obtain ⟨t1, A1, g1, q1', tpc, treg, tau, tmem, tkeep, troot⟩ := copyZ adm st.pc (by imgB) (by decide)
    at_1ec at_1f0 at_1f4 at_1f8 at_1fc at_200 at_204 at_208
    (st.known 6 _ r6) (st.known 14 _ r14) (by omega) hnF (by omega) o8 hap hsrc hdst cr.auth
  have hcnt : (refL m a i s).count ≤ sibLo m a base TD T step q := by
    have := (refL_lt h.cr.st).2.2.2.2; omega
  have zt := ssz_hash_tree_root.zt_holds adm (mc := fun p => v.mem.read8 p)
    (fun p hp => cr.inv.keep p (Or.inr hp))
  have hd : rootAt (fun p => t1.mem.read8 p) (nodeAt m a (used0 + step)) =
      sibR m a i s (sibLo m a base TD T step q) (TD - (step + 1)) := by
    rw [troot, sibR_zero hcnt]
    exact zt.2 (TD - (step + 1)) (by omega)
  have cr1 := Cr.nodeZ ent adm (by omega) hs' cr hl hk tmem (copyW_in v.mem _ _ hnF) treg tau _ hd
  have R2 : RQ Tr e.base t1 (Q b e m a) 0xd1c [] (viewK m a e lv w (used0 + step + 1)) 0xc94 []
      (viewK m a e lv w (used0 + step + 1)) [.fetch (e.base + ofN 0xd1c) 2] 1 :=
    q1 hfq (jumpR at_20c (by imgB) (by decide) (T := 0xc94) (by decide))
  have opc' : t1.pc = e.base + ofN 0xd1c := by rw [tpc]
  obtain ⟨t, g2, q2', st2, cr2⟩ := cr1.run ent adm (by omega) hs' opc' R2 (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil)
  have htm : t.mem = t1.mem := st2.mem
  have fw : ∀ k, k + 8 ≤ 112 → t.mem.read64 (sp1 e + ofN k) = v.mem.read64 (sp1 e + ofN k) := fun k hk' => by
    rw [htm]
    exact Ssz.RISCV64.Bytes.read64_eq v.mem t1.mem _ (fun j hj => tkeep _ (fun hw =>
      (adm.stackApart _ (fr_stack (by omega : 208 ≤ b) (by have := adm.stackRAM; omega) hk' hj)).2.2 (hdst _ hw)))
  refine ⟨t, A0 ++ A1 ++ _, 30 + 8 + 1, [] ++ [] ++ [], ((Seg.lift h.cr.auth g0).trans g1).trans g2, ?_, ?_, ?_,
    ⟨by rw [← List.append_assoc]; exact cr2, st2.pc, ?_, ?_, ?_, ?_, ?_, h.hT, by omega, by omega, h.TDle, h.TDd, h.rs, h.b64,
      q_next_lt h.qlt, (tl_step hsT hsD).trans h.tl, fun _ => by rw [← List.append_assoc, List.length_append, hl]; rfl⟩⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R0.2 x hx
    · exact q1' x hx
    · exact q2' x hx
  · omega
  · intro c hc
    simp at hc
  · rw [show sp1 e + 0x50 = sp1 e + ofN 80 from rfl, fw 80 (by omega)]
    show v.mem.read64 (sp1 e + 0x50) = _
    rw [hm, w1]; exact h.tW
  · rw [show sp1 e + 0x58 = sp1 e + ofN 88 from rfl, fw 88 (by omega)]
    show v.mem.read64 (sp1 e + 0x58) = _
    rw [hm, w2]; exact h.dW
  · rw [show sp1 e + 0x60 = sp1 e + ofN 96 from rfl, fw 96 (by omega)]
    show v.mem.read64 (sp1 e + 0x60) = _
    rw [hm, wb]; exact h.bW
  · rw [show sp1 e + 0x40 = sp1 e + ofN 64 from rfl, fw 64 (by omega)]
    show v.mem.read64 (sp1 e + 0x40) = _
    rw [hm, w3]
  · rw [show sp1 e + 0x48 = sp1 e + ofN 72 from rfl, fw 72 (by omega)]
    show v.mem.read64 (sp1 e + 0x48) = _
    rw [hm, w4]

/-- A turn of the tree loop in pass 1. -/
theorem turn1 (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : At36 b e m a 1 lv w i s used0 acc base TD T step q nodes u) (hsT : step < T) (hsD : step < TD) :
    ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 40 + sub12 ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧
      At36 b e m a 1 lv w i s used0 acc base TD T (step + 1) (qNext m a T step q)
        (nodes ++ [sibR m a i s (sibLo m a base TD T step q) (TD - (step + 1))]) t := by
  by_cases hc : sibLo m a base TD T step q < 2 ^ 64
  · exact turn1n ent adm hb hbig h hsT hsD hc
  · exact turn1c ent adm hb hbig h hsT hsD hc

end

end Ssz.RISCV64.ssz_build_proof
