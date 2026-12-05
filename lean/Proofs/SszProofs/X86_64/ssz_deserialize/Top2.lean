import SszProofs.X86_64.ssz_deserialize.Top

/-! DE_TOP, first part as pieces: `xor %r15d, %r15d`, then `topT` and `je`. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

/-- A DE_TOP at offset `0x8b + o` of `r`: the listed blocks and the `je` target. -/
structure TopSite (r : Routine) (o : Nat) where
  member : r ∈ routines
  l_top : listed r (0x8b + o) topT = true
  l_je : listed r (0xbd + o) [jcc8 .e 0x64] = true
  var_lt : 0x123 + o < r.bytes.size
  je_t : BitVec.ofNat 64 (r.offset + (0xbd + o)) + BitVec.ofNat 64 2 + 0x64 = BitVec.ofNat 64 (r.offset + (0x123 + o))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem mm_text {wr : Nat} {X : Address → Prop} {M : Mem} (hM : Mm e m a wr X M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have cd : code e.link p := Or.inl hp
    rw [hM.keep p (h.code_not_stack cd) (fun x => h.adm.dataApart p (hM.xw p x) cd), h.adm.memory])

theorem hdr_word {wr : Nat} {X : Address → Prop} {M : Mem} (hM : Mm e m a wr X M) (k : Nat) (hk : k = 8 ∨ k = 16) :
    M.readSize .q (nv (a.serialized + k)) = nv (u64At m (a.serialized + k)) := by
  obtain ⟨c1, c2, c3⟩ := h.hdrOk
  apply h.u64_mm hM
  intro j hj
  have hv : (nv (a.serialized + k + j)).toNat = a.serialized + k + j := toNat_ofNat_lt (by omega)
  refine ⟨fun st => h.readable_not_stack (p := nv (a.serialized + k + j)) (Or.inr (Or.inl ?_)) st,
    fun x => h.ser_nw (p := nv (a.serialized + k + j)) ?_ (hM.xw _ x)⟩
  · unfold Within; rw [hv]; omega
  · rw [hv]; omega

theorem root_word {wr : Nat} {X : Address → Prop} {M : Mem} (hM : Mm e m a wr X M) (k : Nat) (hk : k ≤ 64) :
    M.readSize .q (nv (rootAddr m a + k)) = nv (u64At m (rootAddr m a + k)) := by
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  apply h.u64_mm hM
  intro j hj
  have hv : (nv (rootAddr m a + k + j)).toNat = rootAddr m a + k + j := toNat_ofNat_lt (by omega)
  refine ⟨fun st => h.readable_not_stack (p := nv (rootAddr m a + k + j)) (h.desc_r _ (by omega) (by omega)) st,
    fun x => h.desc_nw (p := nv (rootAddr m a + k + j)) ?_ (hM.xw _ x)⟩
  rw [hv]; omega

/-- The first instruction of the first DE_TOP: `r15 := 0`. -/
theorem zero_piece {r : Routine} (hm : r ∈ routines) (l : listed r 0x88 [zeroR15] = true) {u : Cpu}
    (hu : AtC r e m a u) (hb : Big m a) :
    ∃ tr w, SPiece e m a u w tr 1 ∧ TIn r e m a 0 0 (CtxBytes a) 0 w := by
  have mm := h.atc_mm hu hb
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r hm 0x88 zeroR15 l u hu.rip hu.live
    (h.mm_text mm) rfl rfl (by simp [zeroR15, accessOf_binRegReg, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  have st := zeroD_step u hu.live .r15 3
  generalize hw : X86.step zeroR15 u = w at p
  rw [show X86.step zeroR15 u = _ from st] at hw
  have gr (g : GPR) (hg : g ≠ .r15) : w.regs.get g = u.regs.get g := by
    rw [← hw]; show (u.regs.set .r15 0).get g = _; rw [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have l1 : w.ms = none := by rw [← hw]; exact hu.live
  have d1 : w.flags.df = false := by
    rw [← hw]; show (Flags.logic .d 0 _ u.flags).df = false
    rw [Ssz.X86_64.df_logic]; exact hu.df
  have p1 : w.rip = pcOf r e.link (0x8b + 0) := by
    rw [← hw]; show u.rip + _ = _; rw [hu.rip, pcOf_next]
  have r15 : w.regs.get .r15 = nv 0 := by
    rw [← hw]; show (u.regs.set .r15 0).get .r15 = _; rw [Regs.get_set_same]; rfl
  have mw : Mm e m a 0 (CtxBytes a) w.mem := by
    have : w.mem = u.mem := by rw [← hw]
    rw [this]; exact h.atc_mm hu hb
  exact ⟨_, w, p, ⟨l1, d1, p1, by rw [gr _ (by decide), hu.rsp], by rw [gr _ (by decide), hu.rbx],
    by rw [gr _ (by decide), hu.r12], by rw [gr _ (by decide), hu.r13], by rw [gr _ (by decide), hu.r14], r15,
    by rw [gr _ (by decide), hu.rbp], mw⟩⟩

end Setup

end Ssz.X86_64.ssz_deserialize
