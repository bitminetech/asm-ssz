import SszProofs.X86_64.ssz_build_proof.PubTrace

/-! Label 31 (offsets 275 to 299) as an exact piece (`seg31_pt`, the proof of `Setup.seg31` with `PT`
in place of the safety facts). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem seg31_pt {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hu : At31 e m a P lv w i s used acc u) :
    ∃ v tr, Cr e m a P lv w i s used acc v ∧ v.mem = u.mem ∧
      ((used = dOf m a ∧ v.rip = pcAt e.link 713 ∧ PT e u v tr (tB.length + 1) [] []) ∨
       (used < dOf m a ∧ (refL m a i s).mixin = 0 ∧ v.rip = pcAt e.link 443 ∧
         PT e u v tr (tB.length + 3) [⟨false, nv lv + 0x30, 8⟩] []) ∨
       (used < dOf m a ∧ (refL m a i s).mixin ≠ 0 ∧ v.rip = pcAt e.link 299 ∧
         v.regs.get .rcx = nv (dOf m a - used) ∧
         PT e u v tr (tB.length + 3) [⟨false, nv lv + 0x30, 8⟩] [])) := by
  have c := hu.cr
  have dsp := h.dsp
  have text := h.inv_text hu.inv
  have il := h.index_lt
  have dl : dOf m a < 64 := by
    unfold dOf
    rcases Nat.eq_zero_or_pos (index m a) with q | q
    · rw [q]; decide
    · exact (Nat.log2_lt (by omega)).mpr il
  -- tB
  obtain ⟨tr1, p1⟩ := pt_block e 275 tB l_tB u hu.rip
    (by simp only [Straight, tB]; simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step,
      hu.live, text])
    (plain_of _ (by decide))
  have acc1 : accessList (observe u tB) = [] := by
    simp only [observe, tB, accessList, List.flatMap_cons, List.flatMap_nil]
    simp [movReg_step, ssz_level_leaf.subRR_step, hu.live, accessOf_movReg, accessOf_binRegReg]
  rw [acc1] at p1
  have f1 : runBlock tB u = {u with regs := (u.regs.set .rcx (u.regs.get .rbp)).set .rcx (u.regs.get .rbp - u.regs.get .r14), rip := u.rip + BitVec.ofNat 64 3 + BitVec.ofNat 64 3, flags := Flags.sub .q (u.regs.get .rbp) (u.regs.get .r14) u.flags} := by
    simp only [runBlock, tB, List.foldl, movReg_step u hu.live]
    rw [ssz_level_leaf.subRR_step _ (by exact hu.live)]
    simp [Regs.get_set_same]
  generalize hs1 : runBlock tB u = s1 at p1 f1
  have l1 : s1.ms = none := by rw [f1]; exact hu.live
  have m1 : s1.mem = u.mem := by rw [f1]
  have pc1 : s1.rip = pcAt e.link 281 := by rw [f1]; show u.rip + _ + _ = _; rw [hu.rip, pcOf_next, pcOf_next]
  have r1 : ∀ g, g ≠ .rcx → s1.regs.get g = u.regs.get g := fun g hg => by
    rw [f1]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have rcx1 : s1.regs.get .rcx = nv (dOf m a - used) := by
    rw [f1]; simp only [Regs.get_set_same]; rw [hu.rbp, hu.r14]
    have := hu.usedLe
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  have c1 : Cr e m a P lv w i s used acc s1 := c.same l1 (by rw [f1]; simp only [df_sub]; exact hu.df) (fun g hg => r1 g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (by rw [f1])
  have z1 : Cc.e.eval s1.flags = decide (used = dOf m a) := by
    rw [f1]; show Cc.e.eval (Flags.sub _ _ _ _) = _
    rw [ssz_get_generalized_index.e_sub, hu.rbp, hu.r14]
    have := hu.usedLe
    by_cases q : used = dOf m a
    · rw [q]; simp
    · have : nv (dOf m a) ≠ nv used := fun e' => q (by
        have := congrArg BitVec.toNat e'; rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this; omega)
      simp [this, q]
  obtain ⟨tr2, s2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_je70a (je70a_target e.link) (by decide)
    (h.Cr_at c1 pc1)
  have q2 := p2.pt ((pt_one e 281 je70a l_je70a s1 pc1 l1 (h.Cr_at c1 pc1).text rfl rfl).congr rfl rfl
    (by simp [je70a, accessOf_jcc] : accessOf je70a s1 = []) rfl)
  have c2 : Cr e m a P lv w i s used acc s2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2])
    mm2
  by_cases q1 : used = dOf m a
  · rw [z1, decide_eq_true q1, if_pos rfl] at pc2
    exact ⟨_, _, c2, by rw [mm2, m1], Or.inl ⟨q1, pc2, (p1.append q2).congr rfl rfl (by simp) (by simp)⟩⟩
  rw [z1, decide_eq_false q1, if_neg (by decide)] at pc2
  have ul : used < dOf m a := by have := hu.usedLe; omega
  -- mixT
  obtain ⟨lo, wq, we⟩ := st_fit c.st
  have r12_2 : s2.regs.get .r12 = nv lv := c2.r12
  obtain ⟨tr3, s3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.cmpM_piece l_mixT (h.Cr_at c2 pc2) (fun k hk => by
    rw [r12_2, nv_add, show (0x30 : Val).toNat = 48 from rfl, ← BitVec.ofNat_add]
    exact safe_r (Or.inr (by rw [Nat.add_assoc]; exact h.lv_w c2 (48 + k) (by omega))))
  have q3 := p3.pt ((pt_one e 287 mixT l_mixT s2 pc2 l2 (h.Cr_at c2 pc2).text rfl rfl).congr rfl rfl
    (by simp only [mixT, accessOf_cmpMem]; rw [r12_2] : accessOf mixT s2 = [⟨false, nv lv + 0x30, 8⟩]) rfl)
  have c3 : Cr e m a P lv w i s used acc s3 := c2.same l3 (by rw [fl3, df_sub]; exact c2.df)
    (fun g _ => by rw [rg3]) mm3
  have mx : s2.mem.readSize .q (s2.regs.get .r12 + 0x30) = nv (refL m a i s).mixin := by
    rw [r12_2, nv_add, show (0x30 : Val).toNat = 48 from rfl, lv_word, (lv_fields c2.st).2.2.2.1]
  have z3 : Cc.e.eval s3.flags = decide ((refL m a i s).mixin = 0) := by
    have ml : (refL m a i s).mixin < 2 ^ 64 := by
      rw [← (lv_fields c2.st).2.2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    rw [fl3, ssz_get_generalized_index.e_sub, mx]
    by_cases q : (refL m a i s).mixin = 0
    · rw [q]; simp
    · have : nv (refL m a i s).mixin ≠ 0 := fun e' => q (by
        have := congrArg BitVec.toNat e'; rw [toNat_ofNat_lt ml] at this; simpa using this)
      rw [decide_eq_false this, decide_eq_false q]
  obtain ⟨tr4, s4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_je35a (je35a_target e.link) (by decide)
    (h.Cr_at c3 pc3)
  have q4 := p4.pt ((pt_one e 293 je35a l_je35a s3 pc3 l3 (h.Cr_at c3 pc3).text rfl rfl).congr rfl rfl
    (by simp [je35a, accessOf_jcc] : accessOf je35a s3 = []) rfl)
  have q1234 := ((p1.append q2).append q3).append q4
  have c4 : Cr e m a P lv w i s used acc s4 := c3.same l4 (by rw [fl4]; exact c3.df) (fun g _ => by rw [rg4])
    mm4
  by_cases q2 : (refL m a i s).mixin = 0
  · rw [z3, decide_eq_true q2, if_pos rfl] at pc4
    exact ⟨_, _, c4, by rw [mm4, mm3, mm2, m1], Or.inr (Or.inl ⟨ul, q2, pc4, q1234.congr rfl (by omega) (by simp) (by simp)⟩)⟩
  rw [z3, decide_eq_false q2, if_neg (by decide)] at pc4
  refine ⟨_, _, c4, by rw [mm4, mm3, mm2, m1], Or.inr (Or.inr ⟨ul, q2, pc4, ?_, q1234.congr rfl (by omega) (by simp) (by simp)⟩)⟩
  rw [rg4, rg3, rg2, rcx1]

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

theorem Pr.refL_same {i : Nat} {s : SlotRef} (sa : Frame.SlotAgree m₁ m₂ a.type i s) : refL m₂ a i s = refL m₁ a i s :=
  Frame.valueLevel_frame sa

/-- **`Seg31Pair`**: label 31 of both runs ends in the same case. -/
theorem Pr.seg31 {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (hu₁ : At31 e₁ m₁ a P lv w i s used acc₁ u₁)
    (hu₂ : At31 e₂ m₂ a P lv w i s used acc₂ u₂) (lvb : LvB lv u₁ u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ Cr e₁ m₁ a P lv w i s used acc₁ v₁ ∧
      Cr e₂ m₂ a P lv w i s used acc₂ v₂ ∧ LvB lv v₁ v₂ ∧
      ((used = dOf m₁ a ∧ v₁.rip = pcAt e₁.link 713 ∧ v₂.rip = pcAt e₂.link 713) ∨
       (used < dOf m₁ a ∧ (refL m₁ a i s).mixin = 0 ∧ v₁.rip = pcAt e₁.link 443 ∧ v₂.rip = pcAt e₂.link 443) ∨
       (used < dOf m₁ a ∧ (refL m₁ a i s).mixin ≠ 0 ∧ v₁.rip = pcAt e₁.link 299 ∧ v₂.rip = pcAt e₂.link 299 ∧
         v₁.regs.get .rcx = nv (dOf m₁ a - used) ∧ v₂.regs.get .rcx = nv (dOf m₁ a - used))) := by
  have dd := pr.dOf_same
  have rl := pr.refL_same sa
  obtain ⟨v₁, x₁, c₁, mm₁, k₁⟩ := pr.h₁.seg31_pt hu₁
  obtain ⟨v₂, x₂, c₂, mm₂, k₂⟩ := pr.h₂.seg31_pt hu₂
  have lvb' := lvb.keep (LvK.of_mem mm₁) (LvK.of_mem mm₂)
  rw [dd, rl] at k₂
  rcases k₁ with ⟨u₁', r₁, X₁⟩ | ⟨u₁', m₁', r₁, X₁⟩ | ⟨u₁', m₁', r₁, rc₁, X₁⟩ <;>
    rcases k₂ with ⟨u₂', r₂, X₂⟩ | ⟨u₂', m₂', r₂, X₂⟩ | ⟨u₂', m₂', r₂, rc₂, X₂⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ X₂, c₁, c₂, lvb', Or.inl ⟨u₁', r₁, r₂⟩⟩
  all_goals first | (exfalso; omega) | skip
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ X₂, c₁, c₂, lvb', Or.inr (Or.inl ⟨u₁', m₁', r₁, r₂⟩)⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ X₂, c₁, c₂, lvb', Or.inr (Or.inr ⟨u₁', m₁', r₁, r₂, rc₁, rc₂⟩)⟩

end

end Ssz.X86_64.ssz_build_proof
