import SszProofs.RISCV64.ssz_build_proof.PubCaseR1

/-! `ssz_build_proof` public trace, level induction: `OutP.map`, the entry of the tree part (label 35,
`Pr.treeEntry`), the end of the tree loop (`Pr.treeExit`) and a turn in pass 0 (`Pr.turn0`), each for two
runs with one access list and the `Level` bytes kept equal. -/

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

/-- Nodes written before a part of the walk move into its result. -/
theorem OutP.map {e : Env} {m : Bytes} {a : Args} {P : Nat} {acc pre : List ByteArray}
    {r : Except Nat (List ByteArray)} {t : CPU} (h : OutP e m a P (acc ++ pre) r t) :
    OutP e m a P acc (r.map (pre ++ ·)) t := by
  cases r with
  | error c => exact h
  | ok nodes =>
    unfold OutP at h ⊢
    simp only [Except.map, List.append_assoc] at h ⊢
    exact h

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used used0 : Nat}
  {acc : List ByteArray} {T step q : Nat} {nodes : List ByteArray} {u : CPU}

/-- The state at label 36 after the stores of label 35. -/
theorem at36_entry (adm : Adm b e m a) (hb : 192 ≤ b) {R : Regs} {t : CPU}
    (st : St Tr e.base u 0x9c4 (entW e (dD m a - used) (refL m a i s).depth) R t)
    (cr : Cr b e m a P lv w i s used acc t) (hl : P = 1 → acc.length = used) :
    At36 b e m a P lv w i s used acc (dD m a - used) 0 0 [] t := by
  have big : 192 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hm : t.mem = writes u.mem (entW e (dD m a - used) (refL m a i s).depth) := st.mem
  have S := fun (y x : Addr) (j k : Nat) (hy : y = sp1 e + ofN k) (hx : x = sp1 e + ofN j) (hj : j % 8 = 0)
    (hk : k % 8 = 0) (hjk : j ≠ k) (hj' : j + 8 ≤ 192) (hk' : k + 8 ≤ 192) =>
    fr_sepL (e := e) big hy hx hj hk hjk hj' hk'
  refine ⟨by rw [List.append_nil]; exact cr, st.pc, ?_, ?_, ?_, ?_, rfl, Nat.zero_le _,
    Nat.zero_le _, by decide, rfl, fun hP => by rw [List.append_nil]; exact hl hP⟩
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 72) 72 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 64) 64 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 88) 88 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 72) 72 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 64) 64 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 72) 72 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]; rfl
  · rw [hm]; unfold entW
    rw [snoc_hit]; rfl

/-- The state at label 38 (first test) after the tree loop test fails. -/
theorem at38_exit (hn : ¬(step < T ∧ step < (refL m a i s).depth)) (h : At36 b e m a P lv w i s used0 acc T step q nodes u)
    {R : Regs} {t : CPU} (st : St Tr e.base u 0xa20 [] R t)
    (r5 : R 5 = some (ofN T)) (r6 : R 6 = some (ofN (refL m a i s).depth))
    (cr : Cr b e m a P lv w i s (used0 + step) (acc ++ nodes) t) : At38 b e m a P lv w i s used0 acc T step q nodes t := by
  have hm : t.mem = writes u.mem [] := st.mem
  exact ⟨cr, st.pc, st.known 5 _ r5, st.known 6 _ r6, by rw [hm]; exact h.qW, h.hT, h.sT, h.sD, h.qlt, tl_end h hn, hn,
    h.alen⟩

/-- The state at label 36 after a turn in pass 0. -/
theorem at36_turn0 (hsT : step < T) (hsD : step < (refL m a i s).depth) (adm : Adm b e m a) (hb : 192 ≤ b)
    (h : At36 b e m a 0 lv w i s used0 acc T step q nodes u) {t : CPU} (hpc : t.pc = e.base + ofN 0x9c4)
    (hm : t.mem = writes u.mem (turnW e step (qNext m a T step q)))
    (cr : Cr b e m a 0 lv w i s (used0 + step + 1) (acc ++ nodes) t) :
    At36 b e m a 0 lv w i s used0 acc T (step + 1) (qNext m a T step q)
      (nodes ++ [sibR m a i s (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))]) t := by
  have big : 192 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨w1, w2, w3, w4, -⟩ := turn_words (step := step) big u.mem (qNext m a T step q)
  refine ⟨cr.any0, hpc, ?_, ?_, ?_, ?_, h.hT, by omega, by omega, q_next_lt h.qlt, (tl_step hsT hsD).trans h.tl,
    fun h1 => absurd h1 (by decide)⟩
  · rw [hm, w1]; exact h.tW
  · rw [hm, w2]; exact h.dW
  · rw [hm, w3]
  · rw [hm, w4]

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

theorem Pr.qNext_same (T step q : Nat) : qNext m₂ a T step q = qNext m₁ a T step q := by
  unfold qNext; rw [pr.index_same]

theorem Pr.sibLo_same {i : Nat} {s : SlotRef} (hag : SlotAgree m₁ m₂ a.type i s) (T step q : Nat) :
    sibLo m₂ a i s T step q = sibLo m₁ a i s T step q := by
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  unfold sibLo; rw [pr.qNext_same, hL]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Label 35 to label 36** in both runs. -/
theorem Pr.treeEntry (hs₁ : 144 ≤ scr m₁ a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray}
    {u₁ u₂ : CPU} (h₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ u₁) (pc₁ : u₁.pc = e₁.base + ofN 0x9b4)
    (h₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ u₂) (pc₂ : u₂.pc = e₂.base + ofN 0x9b4) (lvb : LvB lv u₁ u₂)
    (hl₁ : P = 1 → acc₁.length = used) (hl₂ : P = 1 → acc₂.length = used) :
    ∃ t₁ t₂ A, SegP e₁ e₂ u₁ t₁ u₂ t₂ A 6 [] ∧
      At36 bound e₁ m₁ a P lv w i s used acc₁ (dD m₁ a - used) 0 0 [] t₁ ∧
      At36 bound e₂ m₂ a P lv w i s used acc₂ (dD m₁ a - used) 0 0 [] t₂ ∧ LvB lv t₁ t₂ := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have big₁ : 192 ≤ (e₁.cpu.reg 2).toNat := by have := pr.adm₁.stackRAM; omega
  have big₂ : 192 ≤ (e₂.cpu.reg 2).toNat := by have := pr.adm₂.stackRAM; omega
  have hW₁ : ∀ y ∈ entW e₁ (dD m₁ a - used) (refL m₁ a i s).depth, ∃ k, k + 8 ≤ 96 ∧ k % 8 = 0 ∧ k ≠ 56 ∧
      y.1 = sp1 e₁ + ofN k := by
    intro y hy
    simp only [entW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨80, by omega, by omega, by omega, rfl⟩
    · exact ⟨88, by omega, by omega, by omega, rfl⟩
    · exact ⟨64, by omega, by omega, by omega, rfl⟩
    · exact ⟨72, by omega, by omega, by omega, rfl⟩
  have hW₂ : ∀ y ∈ entW e₂ (dD m₂ a - used) (refL m₂ a i s).depth, ∃ k, k + 8 ≤ 96 ∧ k % 8 = 0 ∧ k ≠ 56 ∧
      y.1 = sp1 e₂ + ofN k := by
    intro y hy
    simp only [entW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨80, by omega, by omega, by omega, rfl⟩
    · exact ⟨88, by omega, by omega, by omega, rfl⟩
    · exact ⟨64, by omega, by omega, by omega, rfl⟩
    · exact ⟨72, by omega, by omega, by omega, rfl⟩
  obtain ⟨B₁, hR₁⟩ := r35_acc pr.ent₁ pr.adm₁ hb h₁
  obtain ⟨B₂, hR₂⟩ := r35_acc pr.ent₂ pr.adm₂ hb h₂
  obtain ⟨t₁, g₁, -, st₁, cr₁⟩ := h₁.run pr.ent₁ pr.adm₁ hb hs₁ pc₁ B₁ hR₁ hW₁
  obtain ⟨t₂, g₂, -, st₂, cr₂⟩ := h₂.run pr.ent₂ pr.adm₂ hb hs₂ pc₂ B₂ hR₂ hW₂
  have k₁ := lv_keepW pr.ent₁ h₁.st (frame_keepW pr.adm₁ hb st₁ hW₁)
  have k₂ := lv_keepW pr.ent₂ h₂.st (frame_keepW pr.adm₂ hb st₂ hW₂)
  have A₁ := at36_entry pr.adm₁ hb st₁ cr₁ hl₁
  have A₂ := at36_entry pr.adm₂ hb st₂ cr₂ hl₂
  rw [pr.dD_same] at A₂
  exact ⟨t₁, t₂, _, SegP.mk' g₁ g₂ (by simp only [r35_acc_A, pr.base, pr.sp, pr.sp1_same]), A₁, A₂, lvb.step k₁ k₂⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The end of the tree loop** (label 36 to the first test of label 38) in both runs. -/
theorem Pr.treeExit (hs₁ : 144 ≤ scr m₁ a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc₁ acc₂ : List ByteArray}
    {T step q : Nat} {nodes₁ nodes₂ : List ByteArray} {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : At36 bound e₁ m₁ a P lv w i s used0 acc₁ T step q nodes₁ u₁)
    (h₂ : At36 bound e₂ m₂ a P lv w i s used0 acc₂ T step q nodes₂ u₂)
    (hn : ¬(step < T ∧ step < (refL m₁ a i s).depth)) (lvb : LvB lv u₁ u₂) :
    ∃ t₁ t₂ A n, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n [] ∧ n ≤ 7 ∧
      At38 bound e₁ m₁ a P lv w i s used0 acc₁ T step q nodes₁ t₁ ∧
      At38 bound e₂ m₂ a P lv w i s used0 acc₂ T step q nodes₂ t₂ ∧ LvB lv t₁ t₂ := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hn₂ : ¬(step < T ∧ step < (refL m₂ a i s).depth) := by rw [hL]; exact hn
  obtain ⟨B₁, n7⟩ := r36exit_acc pr.adm₁ hb h₁ hn
  obtain ⟨B₂, -⟩ := r36exit_acc pr.adm₂ hb h₂ hn₂
  obtain ⟨t₁, g₁, -, st₁, cr₁⟩ := h₁.cr.run pr.ent₁ pr.adm₁ hb hs₁ h₁.pc B₁ (by unfold viewK; wkr)
    (fun y hy => absurd hy List.not_mem_nil)
  obtain ⟨t₂, g₂, -, st₂, cr₂⟩ := h₂.cr.run pr.ent₂ pr.adm₂ hb hs₂ h₂.pc B₂ (by unfold viewK; wkr)
    (fun y hy => absurd hy List.not_mem_nil)
  have k₁ := lv_keepW pr.ent₁ h₁.cr.st (frame_keepW pr.adm₁ hb st₁ (fun y hy => absurd hy List.not_mem_nil))
  have k₂ := lv_keepW pr.ent₂ h₂.cr.st (frame_keepW pr.adm₂ hb st₂ (fun y hy => absurd hy List.not_mem_nil))
  have A₁ := at38_exit hn h₁ st₁ rfl rfl cr₁
  have A₂ := at38_exit hn₂ h₂ st₂ rfl rfl cr₂
  exact ⟨t₁, t₂, _, _, SegP.mk' g₁ g₂ (by simp only [r36exit_acc_A, pr.base, pr.sp, pr.sp1_same]), n7, A₁, A₂, lvb.step k₁ k₂⟩

end

end Ssz.RISCV64.ssz_build_proof
