import SszProofs.X86_64.ssz_deserialize_size.PreBlocks
import SszProofs.X86_64.ssz_deserialize.Top4

/-! From the size branch to the `call` of DE_TOP: the state `AtCall` (offset `j` of the
call) after the form word, `next` (fixed size) and the four argument moves. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

/-- The blocks before the two calls of a DE_TOP at offset shift `o`. -/
structure PreSite (r : Routine) (o : Nat) where
  member : r ∈ routines
  l_fixB : listed r (0xe9 + o) fixB = true
  l_varB : listed r (0x123 + o) varB = true

/-- The state at a call of DE_TOP's callee at offset `j`: the arguments are set, the form
word and (fixed size) `next` are stored. -/
structure AtCall (r : Routine) (e : Env) (m : Bytes) (a : Args) (wr : Nat) (X : Address → Prop) (v j form : Nat)
    (w : Cpu) : Prop where
  live : w.ms = none
  df : w.flags.df = false
  rip : w.rip = pcOf r e.link j
  rsp : w.regs.get .rsp = SP e
  rbx : w.regs.get .rbx = nv (a.scratch + 96)
  r12 : w.regs.get .r12 = nv (rootAddr m a)
  r13 : w.regs.get .r13 = nv a.serialized
  r14 : w.regs.get .r14 = nv a.value
  r15 : w.regs.get .r15 = nv v
  rbp : w.regs.get .rbp = nv a.scratch
  rdi : w.regs.get .rdi = nv (a.scratch + 96)
  rsi : w.regs.get .rsi = nv (rootAddr m a)
  rdx : w.regs.get .rdx = SP e
  rcx : w.regs.get .rcx = nv ((e.cpu.regs.get .rsp).toNat - 88)
  mm : Mm e m a wr X w.mem
  words : TWords e m a v w.mem
  formW : w.mem.readSize .q (SP e + 0x10) = nv form
  nextW : (rootNode m a.type).sszSize ≠ 0 → w.mem.readSize .q (SP e + 0x28) = nv (v + (rootNode m a.type).memSize)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {r : Routine} {o wr v : Nat} {X : Address → Prop}

/-- A word stored in the frame at `SP + k` (`k` 0x10 or 0x28, the form and `next` slots) keeps the walk's facts. -/
theorem stack_store (hb : Big m a) {M : Mem} (hm : Mm e m a wr X M) (hw : TWords e m a v M) (k : Nat)
    (hk : k = 0x10 ∨ k = 0x28) (x : Val) :
    Mm e m a wr X (M.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + k)) x) ∧
      TWords e m a v (M.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + k)) x) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have so := h.scr_off (a.scratch + 120) (by omega) (by omega)
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have w1 := hw.p; have w2 := hw.b; have w3 := hw.scope; have w4 := hw.pos; have w5 := hw.fin
  rw [spv] at w1 w2 w3 w4
  simp only [ofNat_add_lit] at w2 w3 w4
  refine ⟨⟨hm.xw, hm.hX, fun p ns nx => ?_, fun p lo hi => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have o := (h.stack_iff p).not.mp ns
    rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact hm.keep p ns nx
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact hm.saved p lo hi
  · apply hm.ctx.transfer (by omega)
    intro p cb
    have ns : ¬stack e p := fun st => h.writable_not_stack (h.ctx_w hb p cb) st
    have o := (h.stack_iff p).not.mp ns
    rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  · simp only [spv]
    simp (disch := omega) only [rd_over]
    exact w1
  · simp only [spv, ofNat_add_lit]
    simp (disch := omega) only [rd_over]
    exact w2
  · simp only [spv, ofNat_add_lit]
    simp (disch := omega) only [rd_over]
    exact w3
  · simp only [spv, ofNat_add_lit]
    simp (disch := omega) only [rd_over]
    exact w4
  · simp (disch := omega) only [rd_over]
    exact w5

theorem fixM_facts {w : Cpu} {j : Nat} (hb : Big m a) (hu : TOut r e m a wr X v j w) :
    Mm e m a wr X (fixM w) ∧ TWords e m a v (fixM w) ∧ (fixM w).readSize .q (SP e + 0x10) = nv 0 ∧
      (fixM w).readSize .q (SP e + 0x28) = nv (v + (rootNode m a.type).memSize) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have do1 := h.desc_off (rootAddr m a + 32) (by omega) (by omega)
  have mem1 : (fixM1 w).readSize .q (w.regs.get .r12 + 0x20) = nv (rootNode m a.type).memSize := by
    unfold fixM1
    rw [hu.r12, hu.rsp, spv, ofNat_add_lit, ofNat_add_lit]
    simp (disch := omega) only [rd_over]
    rw [h.root_word hu.mm 32 (by omega), h.rootNode_eq]; rfl
  have eq : fixM w = (w.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x10)) (nv 0)).writeSize .q
      (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x28)) (nv (v + (rootNode m a.type).memSize)) := by
    unfold fixM
    rw [mem1, hu.rsp, hu.r15, spv, nv_nv, Nat.add_comm]
    unfold fixM1
    rw [hu.rsp, spv]
    simp only [ofNat_add_lit]
    rfl
  obtain ⟨m1, t1⟩ := h.stack_store hb hu.mm hu.words 0x10 (Or.inl rfl) (nv 0)
  obtain ⟨m2, t2⟩ := h.stack_store hb m1 t1 0x28 (Or.inr rfl) (nv (v + (rootNode m a.type).memSize))
  rw [eq]
  refine ⟨m2, t2, ?_, ?_⟩
  · rw [spv]; simp only [ofNat_add_lit]
    simp (disch := omega) only [rd_over, load_store]
  · rw [spv]; simp only [ofNat_add_lit]
    simp (disch := omega) only [rd_over, load_store]

end Setup

end Ssz.X86_64.ssz_deserialize
