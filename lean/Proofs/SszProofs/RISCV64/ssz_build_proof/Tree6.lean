import SszProofs.RISCV64.ssz_build_proof.Tree5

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
  {acc : List ByteArray} {T step q : Nat} {nodes : List ByteArray} {u : CPU}

theorem sibW_frame (step q lo dp : Nat) :
    ∀ y ∈ sibW e step q lo dp, ∃ k, k + 8 ≤ 96 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ y.1 = sp1 e + ofN k := by
  intro y hy
  simp only [sibW, List.mem_append, List.mem_singleton] at hy
  rcases hy with (hy | rfl) | rfl
  · exact turnW_frame q y hy
  · exact ⟨32, by omega, by omega, by omega, rfl⟩
  · exact ⟨40, by omega, by omega, by omega, rfl⟩

/-- The frame words after the stores of a turn in pass 1. -/
theorem sib_words (big : 192 ≤ (e.cpu.reg 2).toNat) (M : Memory) (q' lo dp : Nat) :
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x50) = M.read64 (sp1 e + 0x50) ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x58) = M.read64 (sp1 e + 0x58) ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x40) = ofN q' ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x48) = ofN (step + 1) ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x20) = ofN lo ∧
    (writes M (sibW e step q' lo dp)).read64 (sp1 e + 0x28) = ofN dp := by
  have S := fun (y x : Addr) (j k : Nat) (hy : y = sp1 e + ofN k) (hx : x = sp1 e + ofN j) (hj : j % 8 = 0)
    (hk : k % 8 = 0) (hjk : j ≠ k) (hj' : j + 8 ≤ 192) (hk' : k + 8 ≤ 192) =>
    fr_sepL (e := e) big hy hx hj hk hjk hj' hk'
  obtain ⟨w1, w2, w3, w4, -⟩ := turn_words (step := step) big M q'
  unfold sibW
  refine ⟨?_, ?_, ?_, ?_, ?_, snoc_hit _ _ _ _⟩
  · rw [snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 40) 40 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 32) 32 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), w1]
  · rw [snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 40) 40 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 32) 32 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), w2]
  · rw [snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 40) 40 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 32) 32 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), w3]
  · rw [snoc_miss _ _ (S (sp1 e + 72) (sp1 e + 40) 40 72 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 72) (sp1 e + 32) 32 72 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), w4]
  · rw [snoc_miss _ _ (S (sp1 e + 32) (sp1 e + 40) 40 32 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A turn of the tree loop in pass 1. -/
theorem turn1 (ent : entry m a) (adm : Adm b e m a) (hb : 4944 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : At36 b e m a 1 lv w i s used0 acc T step q nodes u) (hsT : step < T) (hsD : step < (refL m a i s).depth) :
    ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 32 + sub12 ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧
      At36 b e m a 1 lv w i s used0 acc T (step + 1) (qNext m a T step q)
        (nodes ++ [sibR m a i s (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))]) t := by
  have big : 192 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hs := big_scr ent.1.1 hbig
  have hs' : 144 ≤ scr m a := by omega
  obtain ⟨sl, sa, -⟩ := sib_facts (m := m) (a := a) (i := i) (s := s) (T := T) h.qlt hsD
  obtain ⟨A0, R, R0, hR, r10, r11, r12, r13, r14⟩ := rTurn1 ent adm (by omega) h hsT hsD
  obtain ⟨v, g0, st⟩ := R0.1 h.cr.placed u (h.cr.start h.pc)
  have hl := h.alen rfl
  have cr := h.cr.frame ent adm (by omega) hs' st (used' := used0 + step + 1) hR (sibW_frame _ _ _ _)
    (by have := h.hT; have := dD_lt m a; omega) (fun _ => by rw [hl]; omega)
  have hm : v.mem = writes u.mem (sibW e step (qNext m a T step q) (sibLo m a i s T step q)
      ((refL m a i s).depth - (step + 1))) := st.mem
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := sib_words (step := step) big u.mem (qNext m a T step q)
    (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))
  have AS : AtS b e m a lv w i s (used0 + step) (acc ++ nodes) (sibLo m a i s T step q)
      ((refL m a i s).depth - (step + 1)) 0xa16 v :=
    ⟨cr, st.pc, st.known 10 _ r10, st.known 11 _ r11, st.known 12 _ r12, st.known 13 _ r13, st.known 14 _ r14,
      by rw [hm, w5], by rw [hm, w6], sl, by omega, sa, hl⟩
  obtain ⟨out, A1, n1, cs1, g1, q1', hn1, hc1, opc, cr1, fk⟩ := callS ent adm hb hbig AS at_1a6 (by imgB) (by decide)
    (by decide)
  have R2 : RQ Tr e.base out (Q b e m a) 0xa1a [] (viewK m a e lv w (used0 + step + 1)) 0x9c4 []
      (viewK m a e lv w (used0 + step + 1)) [.fetch (e.base + ofN 0xa1a) 2] 1 :=
    q1 hfq (jumpR at_1aa (by imgB) (by decide) (T := 0x9c4) (by decide))
  have opc' : out.pc = e.base + ofN 0xa1a := by
    rw [opc, AS.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  obtain ⟨t, g2, q2', st2, cr2⟩ := cr1.run ent adm (by omega) hs' opc' R2 (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil)
  have htm : t.mem = out.mem := st2.mem
  have fw : ∀ k, k + 8 ≤ 192 → t.mem.read64 (sp1 e + ofN k) = v.mem.read64 (sp1 e + ofN k) := fun k hk => by
    rw [htm]; exact fk k hk
  refine ⟨t, A0 ++ A1 ++ _, 30 + n1 + 1, [] ++ cs1 ++ [], ((Seg.lift h.cr.auth g0).trans g1).trans g2, ?_, ?_, ?_,
    ⟨by rw [← List.append_assoc]; exact cr2, st2.pc, ?_, ?_, ?_, ?_, h.hT, by omega, by omega, q_next_lt h.qlt,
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
  · rw [show sp1 e + 0x40 = sp1 e + ofN 64 from rfl, fw 64 (by omega)]
    show v.mem.read64 (sp1 e + 0x40) = _
    rw [hm, w3]
  · rw [show sp1 e + 0x48 = sp1 e + ofN 72 from rfl, fw 72 (by omega)]
    show v.mem.read64 (sp1 e + 0x48) = _
    rw [hm, w4]

end

end Ssz.RISCV64.ssz_build_proof
