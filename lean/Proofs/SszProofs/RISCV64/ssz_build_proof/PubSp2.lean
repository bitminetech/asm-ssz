import SszProofs.RISCV64.ssz_build_proof.PubSp1
import SszProofs.RISCV64.ssz_build_proof.PubCallP
import SszProofs.RISCV64.ssz_build_proof.PubCallS2
import SszProofs.RISCV64.ssz_build_proof.PubTail

/-! `ssz_build_proof` public trace, the spine: two runs: entry, the head, the turns. -/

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

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

/-- The state at label 36 after the stores of label 37. -/
theorem at36_of37 (adm : Adm b e m a) (hb : 208 ≤ b) {R : Regs} {t : CPU}
    (st : St Tr e.base u 0xc94 (w37 e (dD m a - used)) R t)
    (cr : Cr b e m a P lv w i s used acc t) (hl : P = 1 → acc.length = used) {lo d : Nat}
    (loW : u.mem.read64 (sp1 e + 0x60) = ofN lo) (dW : u.mem.read64 (sp1 e + 0x58) = ofN d)
    (hd : d ≤ 64) (hdd : d ≤ (refL m a i s).depth)
    (rs : Ssz.Contract.L0.RangeStart (refL m a i s).depth lo d) (b64 : lo < 2 ^ 64) :
    At36 b e m a P lv w i s used acc lo d (dD m a - used) 0 0 [] t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hm : t.mem = writes u.mem (w37 e (dD m a - used)) := st.mem
  have S := fun (y x : Addr) (j k : Nat) (hy : y = sp1 e + ofN k) (hx : x = sp1 e + ofN j) (hj : j % 8 = 0)
    (hk : k % 8 = 0) (hjk : j ≠ k) (hj' : j + 8 ≤ 208) (hk' : k + 8 ≤ 208) =>
    fr_sepL (e := e) big hy hx hj hk hjk hj' hk'
  refine ⟨by rw [List.append_nil]; exact cr, st.pc, ?_, ?_, ?_, ?_, ?_, rfl, Nat.zero_le _,
    Nat.zero_le _, hd, hdd, rs, b64, by decide, rfl, fun hP => by rw [List.append_nil]; exact hl hP⟩
  · rw [hm]; unfold w37
    rw [snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 72) 72 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 64) 64 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_hit]
  · rw [hm]; unfold w37
    rw [snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 72) 72 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 64) 64 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 80) 80 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]
    exact dW
  · rw [hm]; unfold w37
    rw [snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 72) 72 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 64) 64 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 80) 80 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]
    exact loW
  · rw [hm]; unfold w37
    rw [snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 72) 72 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]; rfl
  · rw [hm]; unfold w37
    rw [snoc_hit]; rfl

theorem w37_frame (T : Nat) : ∀ y ∈ w37 e T, ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ y.1 = sp1 e + ofN k := by
  intro y hy
  simp only [w37, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨80, by omega, by omega, by omega, rfl⟩
  · exact ⟨64, by omega, by omega, by omega, rfl⟩
  · exact ⟨72, by omega, by omega, by omega, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- After an advance of the spine loop: the state at its head, with the `Level` bytes kept. -/
theorem atSp_adv (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a) {P used₀ used' : Nat}
    {acc : List ByteArray} (C : Cr b e m a P lv w i s used₀ acc u) {N : Nat} (pc : u.pc = e.base + ofN N)
    {R : Regs} {A : List Access} {n : Nat}
    (RR : RQ Tr e.base u (Q b e m a) N [] (viewK m a e lv w used₀) 0xd74
      ([] ++ [(sp1 e + 0x60, ofN (spM (k + 1)))] ++ [(sp1 e + 0x58, ofN (2 * (k + 1)))]) R A n)
    (hR : ∀ x v, viewK m a e lv w used' x = some v → R x = some v) (hU : used' ≤ dD m a)
    (hlen : P = 1 → acc.length = used') (hd : (refL m a i s).depth = depthSpine) (hk : k + 1 ≤ 33) :
    ∃ t, Seg e.base e.cpu.mem u 0 t 0 A n [] ∧ AtSp b e m a P lv w i s used' acc (k + 1) t ∧
      ∀ j < 80, t.mem.read8 (addr (lv + j)) = u.mem.read8 (addr (lv + j)) := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨t, g, st⟩ := RR.1 C.placed u (C.start pc)
  have hW : ∀ y ∈ ([] ++ [(sp1 e + 0x60, ofN (spM (k + 1)))] ++ [(sp1 e + 0x58, ofN (2 * (k + 1)))] :
      List (Addr × Addr)), ∃ kk, kk + 8 ≤ 112 ∧ kk % 8 = 0 ∧ kk ≠ 56 ∧ y.1 = sp1 e + ofN kk := by
    intro y hy
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨96, by omega, by omega, by omega, rfl⟩
    · exact ⟨88, by omega, by omega, by omega, rfl⟩
  have cr := C.frame ent adm hb hs st (used' := used') hR hW hU (fun hP => by rw [hlen hP]; omega)
  have hm := spMem big u.mem [] (ofN (spM (k + 1))) (ofN (2 * (k + 1)))
  rw [← st.mem] at hm
  exact ⟨t, Seg.lift C.auth g, ⟨cr, st.pc, hm.1, hm.2, hd, hk, hlen⟩,
    lv_keepW ent C.st (frame_keepW adm hb st hW)⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Label 37 to label 36** in both runs: the tree of depth `d` from leaf `lo`. -/
theorem Pr.tree37 (hs₁ : 144 ≤ scr m₁ a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray}
    {u₁ u₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s) (h₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ u₁)
    (pc₁ : u₁.pc = e₁.base + ofN 0xc8a) (h₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ u₂)
    (pc₂ : u₂.pc = e₂.base + ofN 0xc8a) (lvb : LvB lv u₁ u₂)
    (hl₁ : P = 1 → acc₁.length = used) (hl₂ : P = 1 → acc₂.length = used) {lo d : Nat}
    (loW₁ : u₁.mem.read64 (sp1 e₁ + 0x60) = ofN lo) (dW₁ : u₁.mem.read64 (sp1 e₁ + 0x58) = ofN d)
    (loW₂ : u₂.mem.read64 (sp1 e₂ + 0x60) = ofN lo) (dW₂ : u₂.mem.read64 (sp1 e₂ + 0x58) = ofN d)
    (hd : d ≤ 64) (hdd : d ≤ (refL m₁ a i s).depth)
    (rs : Ssz.Contract.L0.RangeStart (refL m₁ a i s).depth lo d) (b64 : lo < 2 ^ 64) :
    ∃ t₁ t₂ A, SegP e₁ e₂ u₁ t₁ u₂ t₂ A 4 [] ∧
      At36 bound e₁ m₁ a P lv w i s used acc₁ lo d (dD m₁ a - used) 0 0 [] t₁ ∧
      At36 bound e₂ m₂ a P lv w i s used acc₂ lo d (dD m₁ a - used) 0 0 [] t₂ ∧ LvB lv t₁ t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hs₂ : 144 ≤ scr m₂ a := by rw [pr.scr_same]; exact hs₁
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  obtain ⟨R₁, hR₁⟩ := r37_acc pr.ent₁ pr.adm₁ hb h₁
  obtain ⟨R₂, hR₂⟩ := r37_acc pr.ent₂ pr.adm₂ hb h₂
  obtain ⟨t₁, g₁, -, st₁, cr₁⟩ := h₁.run pr.ent₁ pr.adm₁ hb hs₁ pc₁ R₁ hR₁ (w37_frame _)
  obtain ⟨t₂, g₂, -, st₂, cr₂⟩ := h₂.run pr.ent₂ pr.adm₂ hb hs₂ pc₂ R₂ hR₂ (w37_frame _)
  have k₁ := lv_keepW pr.ent₁ h₁.st (frame_keepW pr.adm₁ hb st₁ (w37_frame _))
  have k₂ := lv_keepW pr.ent₂ h₂.st (frame_keepW pr.adm₂ hb st₂ (w37_frame _))
  have A₁ := at36_of37 pr.adm₁ hb st₁ cr₁ hl₁ loW₁ dW₁ hd hdd rs b64
  have A₂ := at36_of37 pr.adm₂ hb st₂ cr₂ hl₂ loW₂ dW₂ hd (by rw [hL]; exact hdd) (by rw [hL]; exact rs) b64
  rw [pr.dD_same] at A₂
  exact ⟨t₁, t₂, _, SegP.mk' g₁ g₂ (by simp only [r37_acc_A, pr.base, pr.sp1_same, pr.dD_same]), A₁, A₂,
    lvb.step k₁ k₂⟩

end

end Ssz.RISCV64.ssz_build_proof
