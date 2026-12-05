import SszProofs.X86_64.ssz_deserialize.SizeCheck
import SszProofs.X86_64.ssz_level_leaf.Final

/-! LEAVE 72 (offsets 0x2c1 to 0x2cf) up to the `ret` at 0x2cf, and `mov $1, %eax` at 0x2bc
(`BUFFER_TOO_SMALL`). A port of `SerTop.Setup.post` with the frame 0x48. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI ld stR movR leaI)
open Ssz.X86_64.ssz_hash_tree_root (addRR imulI)
open Ssz.X86_64.ssz_hash_tree_root (movE)
open Crypto.ARM64.Imported (DataAccess)

/-- A state at the LEAVE (offset `j`). -/
structure Exit (e : Env) (j : Nat) (g : Cpu) : Prop where
  live : g.ms = none
  text : TextLoaded e.link g.mem
  df : g.flags.df = false
  rip : g.rip = pcOf dsr e.link j
  rsp : g.regs.get .rsp = SP e
  saved : Saved e g.mem

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem slot_addr (c : Nat) (hc : c ≤ 48) :
    SP e + 0x48 + BitVec.ofNat 64 c = nv ((e.cpu.regs.get .rsp).toNat - 48 + c) := by
  have room := h.room
  unfold SP
  rw [show (0x48 : Val) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem rsp_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by have := h.room; omega

/-- From the LEAVE to the `ret`: 7 instructions; RAX kept. -/
theorem post {f : Cpu} (hf : Exit e 0x2c1 f) :
    ∃ tr W, SPiece e m a f W tr 7 ∧ W.ms = none ∧ W.rip = pcOf dsr e.link 0x2cf ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = f.regs.get .rax ∧ W.mem = f.mem := by
  have room := h.room
  have dsp := h.dsp
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final f hf.live 0x48 4
  have sl (k : Nat) (hk : k ≤ 5) : slot f 0x48 k = (M1 e).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [hf.rsp, h.slot_addr (8 * k) (by omega)]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact hf.saved _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu h.rsp_ge
  have rsps := leave_rsp f hf.live 0x48 4
  rw [hf.rsp] at rsps
  have safe : SafeAcc e (Allowed e m a) (accessList (observe f (leaveCode 0x48 4))) := by
    rw [leave_access f hf.live, hf.rsp]
    intro acc hacc j hj
    left
    have st' (c : Nat) (hc : c ≤ 40) (hj : j < 8) : stack e (SP e + 0x48 + BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
      rw [h.slot_addr c (by omega), ← BitVec.ofNat_add]
      apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · have := st' 0 (by omega) hj; simpa using this
    · exact st' 8 (by omega) hj
    · exact st' 16 (by omega) hj
    · exact st' 24 (by omega) hj
    · exact st' 32 (by omega) hj
    · exact st' 40 (by omega) hj
  have dep : ∀ x ∈ observe f (leaveCode 0x48 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 4000 := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    have d (c : Nat) (hc : c ≤ 48) : (e.cpu.regs.get .rsp + 8 - (SP e + 0x48 + BitVec.ofNat 64 c)).toNat ≤ 4000 := by
      rw [h.slot_addr c hc]
      exact h.depth_le _ (48 - c) (by omega) (by rw [h.rsp_sub (48 - c) (by omega)]; exact congrArg nv (by omega))
    rcases this with c | c | c | c | c | c | c <;> rw [c]
    · exact dsp
    · have := d 0 (by omega); simpa using this
    · exact d 8 (by omega)
    · exact d 16 (by omega)
    · exact d 24 (by omega)
    · exact d 32 (by omega)
    · exact d 40 (by omega)
  obtain ⟨tr2, p2⟩ := block_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) 0x2c1
    (leaveCode 0x48 4) DeSer.l_leave_r f hf.rip (leave_straight f hf.live _ _ _ hf.text) (leave_plain _ _) safe dep
  refine ⟨_, _, p2, lw, by rw [pw, hf.rip, pcOf_next], by rw [ssz_level_leaf.leave_df f hf.live, hf.df], ?_, ?_,
    gw .rax (by simp), mw⟩
  · rw [rw', hf.rsp]; unfold SP
    rw [show (0x48 : Val) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_add,
      show (48 : Val) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega
  · intro g hg
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wbx, sl 5 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 5 = (e.cpu.regs.get .rsp).toNat - 8 by omega]; exact sbx
    · rw [wbp, sl 4 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 4 = (e.cpu.regs.get .rsp).toNat - 16 by omega]; exact sbp
    · rw [w12, sl 3 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 3 = (e.cpu.regs.get .rsp).toNat - 24 by omega]; exact s12
    · rw [w13, sl 2 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 2 = (e.cpu.regs.get .rsp).toNat - 32 by omega]; exact s13
    · rw [w14, sl 1 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 1 = (e.cpu.regs.get .rsp).toNat - 40 by omega]; exact s14
    · rw [w15, sl 0 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 0 = (e.cpu.regs.get .rsp).toNat - 48 by omega]; exact s15

theorem return_read {M : Mem} (sv : Saved e M) :
    M.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  have room := h.room
  have r : e.cpu.regs.get .rsp = BitVec.ofNat 64 (e.cpu.regs.get .rsp).toNat := by simp
  rw [r]
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  have v : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat + j)).toNat = (e.cpu.regs.get .rsp).toNat + j :=
    toNat_ofNat_lt (by omega)
  rw [sv _ (by omega) (by omega), M1, pushMem_outside _ _ _ h.rsp_ge _ (by omega)]

/-- `mov $1, %eax` at 0x2bc, from a state with the registers of the zero fill state. -/
theorem err1Mem {X : Address → Prop} {sz : Nat} {rd : Val} {u : Cpu} (hu : ZS e m a X sz 0x2bc rd u) :
    ∃ tr g, SPiece e m a u g tr 1 ∧ Exit e 0x2c1 g ∧ g.regs.get .rax = 1 ∧ g.mem = u.mem := by
  have room := h.room
  have dsp := h.dsp
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) 0x2bc movE l_err1
    u hu.rip hu.live (h.mm_text hu.mm) rfl rfl (by simp [movE, accessOf_movImmD, safeAcc_nil]) (by rw [hu.rsp]; exact dsp)
  have st : X86.step movE u = {u with regs := u.regs.set .rax ((1 : Val) &&& Size.d.mask &&& Size.d.mask), rip := u.rip + BitVec.ofNat 64 5} :=
    movImmD_step u hu.live 1 5
  rw [st] at p
  have one : ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = 1 := by decide
  generalize hg : ({u with regs := u.regs.set .rax ((1 : Val) &&& Size.d.mask &&& Size.d.mask), rip := u.rip + BitVec.ofNat 64 5} : Cpu) = g at p
  have gl : g.ms = none := by rw [← hg]; exact hu.live
  have gm : g.mem = u.mem := by rw [← hg]
  have gd : g.flags.df = false := by rw [← hg]; exact hu.df
  have gp : g.rip = pcOf dsr e.link 0x2c1 := by rw [← hg]; show u.rip + _ = _; rw [hu.rip, pcOf_next]
  have gs : g.regs.get .rsp = SP e := by
    rw [← hg]; show (u.regs.set .rax _).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp
  have ga : g.regs.get .rax = 1 := by rw [← hg]; show (u.regs.set .rax _).get .rax = _; rw [Regs.get_set_same, one]
  refine ⟨_, g, p, ⟨gl, by rw [gm]; exact h.mm_text hu.mm, gd, gp, gs, by rw [gm]; exact hu.mm.saved⟩, ga, gm⟩

theorem err1 {X : Address → Prop} {sz : Nat} {rd : Val} {u : Cpu}
    (hu : ZS e m a X sz 0x2bc rd u) :
    ∃ tr g, SPiece e m a u g tr 1 ∧ Exit e 0x2c1 g ∧ g.regs.get .rax = 1 := by
  obtain ⟨tr, g, run, out, ax, _⟩ := h.err1Mem hu
  exact ⟨tr, g, run, out, ax⟩

end Setup

end Ssz.X86_64.ssz_deserialize
