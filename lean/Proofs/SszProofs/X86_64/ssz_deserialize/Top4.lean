import SszProofs.X86_64.ssz_deserialize.Top3

/-! DE_TOP, first part as one piece (`top_piece`): `topT` and `je`, 13 instructions, from the
state at `0x8b + o` to the fixed-size branch (`0xbf + o`) or the variable-size branch
(`0x123 + o`). -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {r : Routine} {o wr v : Nat} {X : Address → Prop} {u : Cpu}

theorem top_root (hu : TIn r e m a o wr X v u) (hb : Big m a) (k : Nat) (hk : k ≤ 64) :
    (topM u).readSize .q (nv (rootAddr m a + k)) = nv (u64At m (rootAddr m a + k)) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have ap := h.apScrType
  unfold Apart at ap
  have do1 := h.desc_off (rootAddr m a + k) (by omega) (by omega)
  rw [h.topM_eq hu]
  simp (disch := omega) only [rd_over]
  exact h.root_word hu.mm k hk

theorem top_kind (hu : TIn r e m a o wr X v u) (hb : Big m a) :
    (topM u).readSize .q (nv (rootAddr m a)) = nv (rootNode m a.type).kind := by
  have := h.top_root hu hb 0 (by omega)
  rw [Nat.add_zero] at this
  rw [this, h.rootNode_eq]; rfl

theorem top_ssz (hu : TIn r e m a o wr X v u) (hb : Big m a) :
    (topM u).readSize .q (nv (rootAddr m a + 24)) = nv (rootNode m a.type).sszSize := by
  rw [h.top_root hu hb 24 (by omega), h.rootNode_eq]; rfl

theorem top_pieceMem (S : TopSite r o) (hu : TIn r e m a o wr X v u) (hb : Big m a) :
    ∃ tr w, SPiece e m a u w tr 13 ∧
      ((rootNode m a.type).sszSize ≠ 0 → TOut r e m a wr X v (0xbf + o) w) ∧
      ((rootNode m a.type).sszSize = 0 → TOut r e m a wr X v (0x123 + o) w) ∧ w.mem = topM u := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  obtain ⟨c1, c2, c3⟩ := h.hdrOk
  have rm := h.room
  have dsp := h.dsp
  have text := h.mm_text hu.mm
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  obtain ⟨tr1, p1⟩ := block_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r S.member (0x8b + o) topT S.l_top u hu.rip
    (topT_straight u hu.live e.link text (fun k hk => by
        simp only [List.mem_singleton] at hk; subst hk
        rw [hu.rbx, nv_nv]
        exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega)))
      (fun k hk => by
        have k8 : k ≤ 0x20 := by simp at hk; omega
        rw [hu.rsp, spv, nv_nv]
        exact h.textApart_stack _ (by omega) (by omega)))
    topT_plain (by
      rw [topT_access u hu.live, hu.r13, hu.rbx, hu.rsp, hu.r12, spv]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;>
        simp only [ofNat_add_lit, nv_nv]
      all_goals first
        | (left; exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
        | (right; right; simp only [Allowed, Bool.false_eq_true, if_false, if_true]
           first
             | exact h.scr_w _ (by omega) (by omega)
             | exact Or.inl (h.desc_r _ (by omega) (by omega))
             | exact Or.inl (Or.inr (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))))
      )
    (fun x hx => by rw [topT_rsp u hu.live x hx, hu.rsp]; exact dsp)
  obtain ⟨l1, rip1, mem1, df1, ev1, rsi1, rdx1, rcx1, rax1, g1⟩ := topT_facts u hu.live
  generalize hs1 : runBlock topT u = s1 at p1 l1 rip1 mem1 df1 ev1 rsi1 rdx1 rcx1 rax1 g1
  obtain ⟨v1, v2⟩ := h.top_vals hu
  obtain ⟨mm', tw'⟩ := h.topM_mm hu hb
  have rootN : u.regs.get .r12 + 0 = nv (rootAddr m a) := by rw [hu.r12]; simp
  have rootN2 : u.regs.get .r12 + 0x18 = nv (rootAddr m a + 24) := by rw [hu.r12, ofNat_add_lit]
  rw [rootN] at rcx1
  rw [rootN2] at rax1
  rw [h.top_kind hu hb] at rcx1
  rw [h.top_ssz hu hb] at rax1
  rw [v1] at rsi1
  rw [v2] at rdx1
  have tl : s1.ms = none := l1
  have t1 : TextLoaded e.link s1.mem := by rw [mem1]; exact h.mm_text mm'
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide) (by decide) (by decide) (by decide), hu.rsp]
  have pc1 : s1.rip = pcOf r e.link (0xbd + o) := by
    rw [rip1, hu.rip, pcOf_next, show 0x8b + o + 50 = 0xbd + o by omega]
  have p2 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r S.member (0xbd + o) (jcc8 .e 0x64) S.l_je s1 pc1 l1 t1
    rfl rfl (by simp [jcc8, accessOf_jcc, safeAcc_nil]) (by rw [sp1]; exact dsp)
  have sl : (rootNode m a.type).sszSize < 2 ^ 64 := by
    rw [h.rootNode_eq]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have ev : Cc.e.eval s1.flags = decide ((rootNode m a.type).sszSize = 0) := by
    rw [ev1, rax1]; exact decide_eq_decide.mpr (nv_eq_zero _ sl)
  have e1 : s1.rip + BitVec.ofNat 64 2 + 0x64 = pcOf r e.link (0x123 + o) := by
    rw [pc1]; exact pcOf_jump r e.link (0xbd + o) 2 (0x123 + o) 0x64 S.je_t
  have e2 : s1.rip + BitVec.ofNat 64 2 = pcOf r e.link (0xbf + o) := by
    rw [pc1, pcOf_next, show 0xbd + o + 2 = 0xbf + o by omega]
  have cn : canonical (s1.rip + BitVec.ofNat 64 2 + 0x64) = true := by
    rw [e1]; exact pcOf_canonical r S.member e.link h.adm.valid _ S.var_lt
  have mk (j : Nat) (st : X86.step (jcc8 .e 0x64) s1 = {s1 with rip := pcOf r e.link j}) :
      TOut r e m a wr X v j (X86.step (jcc8 .e 0x64) s1) := by
    rw [st]
    refine ⟨tl, by show s1.flags.df = false; rw [df1, hu.df], rfl, sp1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show s1.regs.get .rbx = _; rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.rbx]
    · show s1.regs.get .r12 = _; rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.r12]
    · show s1.regs.get .r13 = _; rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.r13]
    · show s1.regs.get .r14 = _; rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.r14]
    · show s1.regs.get .r15 = _; rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.r15]
    · show s1.regs.get .rbp = _; rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.rbp]
    · exact rsi1
    · exact rdx1
    · exact rcx1
    · exact rax1
    · show Mm e m a wr X s1.mem; rw [mem1]; exact mm'
    · show TWords e m a v s1.mem; rw [mem1]; exact tw'
  have keep : (X86.step (jcc8 .e 0x64) s1).mem = s1.mem := by
    by_cases hz : (rootNode m a.type).sszSize = 0
    · rw [jcc8, jcc_taken s1 l1 .e 0x64 2 (by rw [ev]; simp [hz]) cn]
    · rw [jcc8, jcc_not s1 l1 .e 0x64 2 (by rw [ev]; simp [hz])]
  refine ⟨_, _, p1.append p2, fun hne => ?_, fun hz => ?_, keep.trans mem1⟩
  · apply mk
    unfold jcc8
    rw [jcc_not s1 l1 .e 0x64 2 (by rw [ev]; simp [hne]), e2]
  · apply mk
    unfold jcc8
    rw [jcc_taken s1 l1 .e 0x64 2 (by rw [ev]; simp [hz]) cn, e1]

theorem top_piece (S : TopSite r o) (hu : TIn r e m a o wr X v u) (hb : Big m a) :
    ∃ tr w, SPiece e m a u w tr 13 ∧
      ((rootNode m a.type).sszSize ≠ 0 → TOut r e m a wr X v (0xbf + o) w) ∧
      ((rootNode m a.type).sszSize = 0 → TOut r e m a wr X v (0x123 + o) w) := by
  obtain ⟨tr, w, p, fixed, var, _⟩ := h.top_pieceMem S hu hb
  exact ⟨tr, w, p, fixed, var⟩

end Setup

end Ssz.X86_64.ssz_deserialize
