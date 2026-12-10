import SszProofs.RISCV64.ssz_build_proof.Tree3

/-! `ssz_build_proof`: a turn of the tree loop in pass 0 (`turn0`, label 36 to label 36), with the
treeLoop step (`tl_step`) and the frame words after a turn (`turn_words`). -/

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

/-- In pass 0 the node list of `Cr` is free. -/
theorem Cr.any0 {used : Nat} {acc acc' : List ByteArray} (h : Cr b e m a 0 lv w i s used acc u) :
    Cr b e m a 0 lv w i s used acc' u :=
  ⟨h.r2, h.r9, h.r18, h.r19, h.r20, h.r21, h.r22, h.r23, h.r24, h.r25, h.r26, h.r8, h.r27, h.inv, h.pass, h.p01,
    fun h1 => absurd h1 (by decide), h.auth, h.placed, h.chg, h.st, h.usedLe, fun h1 => absurd h1 (by decide),
    fun h1 => absurd h1 (by decide)⟩

/-- One step of `treeLoop`. -/
theorem tl_step (hsT : step < T) (hsD : step < TD) :
    treeLoop (sibR m a i s) base (index m a) T TD (step + 1) (qNext m a T step q)
        (nodes ++ [sibR m a i s (sibLo m a base TD T step q) (TD - (step + 1))]) =
      treeLoop (sibR m a i s) base (index m a) T TD step q nodes := by
  conv_rhs => rw [treeLoop]
  rw [if_pos ⟨hsT, hsD⟩]

theorem q_next_lt (hq : q < 2 ^ step) : qNext m a T step q < 2 ^ (step + 1) := by
  have : idxBit (index m a) (T - (step + 1)) ≤ 1 := by unfold idxBit; omega
  rw [Nat.pow_succ]; unfold qNext; omega

/-- The frame words after the stores of a turn. -/
theorem turn_words (big : 208 ≤ (e.cpu.reg 2).toNat) (M : Memory) (q' : Nat) :
    (writes M (turnW e step q')).read64 (sp1 e + 0x50) = M.read64 (sp1 e + 0x50) ∧
    (writes M (turnW e step q')).read64 (sp1 e + 0x58) = M.read64 (sp1 e + 0x58) ∧
    (writes M (turnW e step q')).read64 (sp1 e + 0x60) = M.read64 (sp1 e + 0x60) ∧
    (writes M (turnW e step q')).read64 (sp1 e + 0x40) = ofN q' ∧
    (writes M (turnW e step q')).read64 (sp1 e + 0x48) = ofN (step + 1) ∧
    (writes M (turnW e step q')).read64 (sp1 e + 0x38) = M.read64 (sp1 e + 0x38) := by
  have S := fun (y x : Addr) (j k : Nat) (hy : y = sp1 e + ofN k) (hx : x = sp1 e + ofN j) (hj : j % 8 = 0)
    (hk : k % 8 = 0) (hjk : j ≠ k) (hj' : j + 8 ≤ 208) (hk' : k + 8 ≤ 208) =>
    fr_sepL (e := e) big hy hx hj hk hjk hj' hk'
  unfold turnW
  refine ⟨?_, ?_, ?_, snoc_hit _ _ _ _, ?_, ?_⟩
  · rw [snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 64) 64 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 72) 72 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]; rfl
  · rw [snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 64) 64 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 72) 72 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]; rfl
  · rw [snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 64) 64 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 72) 72 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]; rfl
  · rw [snoc_miss _ _ (S (sp1 e + 72) (sp1 e + 64) 64 72 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]
  · rw [snoc_miss _ _ (S (sp1 e + 56) (sp1 e + 64) 64 56 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 56) (sp1 e + 72) 72 56 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]; rfl

theorem turnW_frame (q' : Nat) :
    ∀ y ∈ turnW e step q', ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ y.1 = sp1 e + ofN k := by
  intro y hy
  simp only [turnW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨72, by omega, by omega, by omega, rfl⟩
  · exact ⟨64, by omega, by omega, by omega, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- A turn of the tree loop in pass 0. -/
theorem turn0 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : At36 b e m a 0 lv w i s used0 acc base TD T step q nodes u) (hsT : step < T) (hsD : step < TD) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 17 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      At36 b e m a 0 lv w i s used0 acc base TD T (step + 1) (qNext m a T step q)
        (nodes ++ [sibR m a i s (sibLo m a base TD T step q) (TD - (step + 1))]) t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨A0, R0⟩ := rTurn ent adm hb h hsT hsD
  have R1 := R0.trans (q1 hfq (brT (T := 0xc94) at_1b0 (by imgB) (by decide) rfl rfl (by decide) (by decide)))
  obtain ⟨t, g, st⟩ := R1.1 h.cr.placed u (h.cr.start h.pc)
  have cr := h.cr.frame ent adm hb hs st (used' := used0 + step + 1) (by unfold viewK viewT; wkr) (turnW_frame _)
    (by have := h.hT; have := dD_lt m a; omega) (fun h1 => absurd h1 (by decide))
  have hm : t.mem = writes u.mem (turnW e step (qNext m a T step q)) := st.mem
  obtain ⟨w1, w2, wb, w3, w4, -⟩ := turn_words (step := step) big u.mem (qNext m a T step q)
  refine ⟨t, A0 ++ _, Seg.lift h.cr.auth g, R1.2, ⟨cr.any0, st.pc, ?_, ?_, ?_, ?_, ?_, h.hT, by omega, by omega, h.TDle, h.TDd, h.rs, h.b64,
    q_next_lt h.qlt, (tl_step hsT hsD).trans h.tl, fun h1 => absurd h1 (by decide)⟩⟩
  · rw [hm, w1]; exact h.tW
  · rw [hm, w2]; exact h.dW
  · rw [hm, wb]; exact h.bW
  · rw [hm, w3]
  · rw [hm, w4]

end

end Ssz.RISCV64.ssz_build_proof
