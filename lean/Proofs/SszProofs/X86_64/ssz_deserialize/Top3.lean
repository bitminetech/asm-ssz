import SszProofs.X86_64.ssz_deserialize.Top2

/-! DE_TOP, first part: the twelve loads and stores `topT` and `je` as one piece, with the
words it stores. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

theorem nv_eq_zero (x : Nat) (hx : x < 2 ^ 64) : nv x = 0 ↔ x = 0 :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rw [toNat_ofNat_lt hx] at this; simpa using this,
   fun h => by subst h; rfl⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A descriptor byte lies outside the stack range. -/
theorem desc_off (x : Nat) (lo : a.type ≤ x) (hi : x < a.type + (descriptorAt m a.type).size) :
    x < (e.cpu.regs.get .rsp).toNat - 3992 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ x := by
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  by_contra c
  have st := h.stack_frame (nv x) (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  exact (h.stack_out _ st).2 (by rw [toNat_ofNat_lt (by omega)]; omega)

/-- A scratch byte lies outside the stack range. -/
theorem scr_off (x : Nat) (lo : a.scratch ≤ x) (hi : x < a.scratch + scratchSize m a.scratch) :
    x < (e.cpu.regs.get .rsp).toNat - 3992 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ x := by
  have rm := h.room
  have sf := h.scratch_fits
  by_contra c
  have st := h.stack_frame (nv x) (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  exact (h.stack_out _ st).1 (by rw [toNat_ofNat_lt (by omega)]; omega)

variable {r : Routine} {o wr v : Nat} {X : Address → Prop} {u : Cpu}

theorem top_vals (hu : TIn r e m a o wr X v u) : topS u = nv (startOf m a) ∧ topC u = nv (countOf m a) := by
  constructor
  · unfold topS
    rw [hu.r13, ofNat_add_lit, h.hdr_word hu.mm 8 (Or.inl rfl), nv_nv, startOf, byteListOffset, Nat.add_comm]
  · unfold topC
    rw [hu.r13, ofNat_add_lit, h.hdr_word hu.mm 16 (Or.inr rfl)]; rfl

theorem topM_eq (hu : TIn r e m a o wr X v u) :
    topM u = ((((u.mem.writeSize .q (nv (a.scratch + 96 + 0x18)) (nv (startOf m a + countOf m a))).writeSize .q
      (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x20)) (nv (startOf m a))).writeSize .q
      (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0)) (nv v)).writeSize .q
      (nv ((e.cpu.regs.get .rsp).toNat - 120 + 8)) (nv v)).writeSize .q
      (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x18)) (nv (countOf m a)) := by
  obtain ⟨v1, v2⟩ := h.top_vals hu
  unfold topM
  rw [v1, v2, hu.rbx, hu.rsp, hu.r15]
  unfold SP
  simp only [ofNat_add_lit, nv_nv, BitVec.add_zero]

theorem topM_mm (hu : TIn r e m a o wr X v u) (hb : Big m a) :
    Mm e m a wr X (topM u) ∧ TWords e m a v (topM u) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have hm := hu.mm
  have eq := h.topM_eq hu
  have E : (nv (a.scratch + 96 + 0x18)).toNat = a.scratch + 120 := toNat_ofNat_lt (by omega)
  have so := h.scr_off (a.scratch + 120) (by omega) (by omega)
  refine ⟨⟨hm.xw, hm.hX, fun p ns nx => ?_, fun p lo hi => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have o := (h.stack_iff p).not.mp ns
    have ne : ¬(a.scratch + 120 ≤ p.toNat ∧ p.toNat < a.scratch + 128) := fun c =>
      nx (hm.hX p (Or.inr (by unfold Within; omega)))
    rw [eq]
    rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact hm.keep p ns nx
  · have st := h.stack_frame p (by omega) hi
    have so := (h.stack_out p st).1
    rw [eq]
    rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact hm.saved p lo hi
  · apply hm.ctx.transfer' (by omega)
    intro p cb nw
    have ns : ¬stack e p := fun st => h.writable_not_stack (h.ctx_w hb p cb) st
    have o := (h.stack_iff p).not.mp ns
    rw [eq]
    rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by unfold Within at nw; omega)]
  all_goals
    rw [eq]
    try unfold SP
    try simp only [ofNat_add_lit, nv_nv, Nat.add_zero]
    try rw [show a.scratch + 120 = a.scratch + 96 + 24 by omega]
    simp (disch := omega) only [rd_over, load_store]
    try rfl

end Setup

end Ssz.X86_64.ssz_deserialize
