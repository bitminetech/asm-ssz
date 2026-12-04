import SszProofs.X86_64.ssz_encode_value.CallRun2
import SszProofs.X86_64.ssz_child_level.Final

/-! Label 90 (offset 0x36e): `xor %eax, %eax` and LEAVE, up to the `ret` at offset 894. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem l_leave : listed ev 961 (leaveCode 0x58 4) = true := by decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem slot_addr' (c : Nat) (hc : c ≤ 48) : SP e + 0x58 + BitVec.ofNat 64 c = nv (R e - 48 + c) := by
  have r := h.rR
  unfold SP
  rw [show (0x58 : Val) = BitVec.ofNat 64 88 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem l_pref : pathListed [(952, i952), (957, i957)] = true := by decide +kernel

/-- LEAVE and the `ret`'s address: from the state at label 299 (`add $0x58, %rsp` and six pops) to the `ret`. -/
theorem leave_exit {Z : Cpu} (lZ : Z.ms = none) (pZ : Z.rip = pcAt e.link 961) (rZ : Z.regs.get .rsp = SP e)
    (dZ : Z.flags.df = false) (ok : MemOK e m a Z.mem) :
    ∃ tr W, Piece e m a Z W tr 7 ∧ W.ms = none ∧ W.rip = pcAt e.link 975 ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = Z.regs.get .rax ∧ W.mem = Z.mem ∧ W.flags.df = false := by
  have r := h.rR
  have hR : R e = (e.cpu.regs.get .rsp).toNat := rfl
  have dsp := h.depth_sp
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final Z lZ 0x58 4
  have sl (k : Nat) (hk : k ≤ 5) : slot Z 0x58 k = (M1 e).readSize .q (nv (R e - 48 + 8 * k)) := by
    unfold slot
    rw [rZ, h.slot_addr' (8 * k) (by omega)]
    apply load_congr
    intro j hj
    rw [nv_add, nv_toNat (show j < 2 ^ 64 by omega)]
    exact ok.saved _ (by rw [nv_toNat (by omega)]; omega) (by rw [nv_toNat (by omega)]; omega)
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu
    (by unfold R at r; omega)
  have rsps := leave_rsp Z lZ 0x58 4
  rw [rZ] at rsps
  have st' (c : Nat) (hc : c ≤ 40) (j : Nat) (hj : j < 8) :
      stack e (SP e + 0x58 + BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
    rw [h.slot_addr' c (by omega), nv_add, nv_toNat (show j < 2 ^ 64 by omega),
      show R e - 48 + c + j = R e - 136 + (88 + c + j) by omega]
    exact h.frame_stack _ (by omega)
  have safe : SafeAcc e m a (accessList (observe Z (leaveCode 0x58 4))) := by
    rw [leave_access Z lZ, rZ]
    intro acc hacc j hj
    left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · have := st' 0 (by omega) j hj; simpa using this
    · exact st' 8 (by omega) j hj
    · exact st' 16 (by omega) j hj
    · exact st' 24 (by omega) j hj
    · exact st' 32 (by omega) j hj
    · exact st' 40 (by omega) j hj
  have dep : ∀ x ∈ observe Z (leaveCode 0x58 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    have d (c : Nat) (hc : c ≤ 48) : (e.cpu.regs.get .rsp + 8 - (SP e + 0x58 + BitVec.ofNat 64 c)).toNat ≤ e.bound := by
      rw [h.slot_addr' c hc, show R e - 48 + c = R e - (48 - c) by omega]
      exact h.depth_sub _ (by omega)
    rcases this with c | c | c | c | c | c | c <;> rw [c]
    · rw [← rZ]; exact (by rw [rZ]; exact dsp)
    · have := d 0 (by omega); simpa using this
    · exact d 8 (by omega)
    · exact d 16 (by omega)
    · exact d 24 (by omega)
    · exact d 32 (by omega)
    · exact d 40 (by omega)
  obtain ⟨tr2, p2⟩ := block_piece 961 (leaveCode 0x58 4) l_leave Z pZ
    (leave_straight Z lZ _ _ _ (by exact h.text_of ok)) (leave_plain _ _) safe dep
  have fl2 : (runBlock (leaveCode 0x58 4) Z).flags.df = false := by
    simp only [runBlock, leaveCode, List.foldl]
    simp only [pop_step, addRsp_step, lZ]
    simp [Ssz.X86_64.df_add, dZ]
  refine ⟨_, _, p2, lw, by rw [pw, pZ, pc_next], ?_, ?_, by rw [gw .rax (by simp)], mw, fl2⟩
  · rw [rw', rZ]; unfold SP
    rw [show (0x58 : Val) = BitVec.ofNat 64 88 from rfl, ← BitVec.ofNat_add,
      show (48 : Val) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add, h.rspR]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · intro g hg
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wbx, sl 5 (by omega), show R e - 48 + 8 * 5 = (e.cpu.regs.get .rsp).toNat - 8 by omega]; exact sbx
    · rw [wbp, sl 4 (by omega), show R e - 48 + 8 * 4 = (e.cpu.regs.get .rsp).toNat - 16 by omega]; exact sbp
    · rw [w12, sl 3 (by omega), show R e - 48 + 8 * 3 = (e.cpu.regs.get .rsp).toNat - 24 by omega]; exact s12
    · rw [w13, sl 2 (by omega), show R e - 48 + 8 * 2 = (e.cpu.regs.get .rsp).toNat - 32 by omega]; exact s13
    · rw [w14, sl 1 (by omega), show R e - 48 + 8 * 1 = (e.cpu.regs.get .rsp).toNat - 40 by omega]; exact s14
    · rw [w15, sl 0 (by omega), show R e - 48 + 8 * 0 = (e.cpu.regs.get .rsp).toNat - 48 by omega]; exact s15

/-- The status and LEAVE: from label 90 to the `ret`. -/
theorem post {f : Cpu} (hb : Base e m a f) (pc : f.rip = pcAt e.link 943) :
    ∃ tr W, Piece e m a f W tr 9 ∧ W.ms = none ∧ W.rip = pcAt e.link 975 ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = 0 ∧ W.mem = f.mem ∧ W.flags.df = false := by
  have dsp := h.depth_sp
  have p1 := one_piece (m := m) (a := a) 943 i943 i943_l f pc hb.live (h.text_of hb.mem) rfl rfl
    (by simp [accessOf_binRegReg, safeAcc_nil]) (by rw [hb.rsp]; exact dsp)
  have st := Ssz.X86_64.zeroD_step f hb.live .rax 2
  set Z := X86.step i943 f with hZ
  have lZ : Z.ms = none := by rw [st]; exact hb.live
  have pZ : Z.rip = pcAt e.link 945 := by rw [st]; show f.rip + _ = _; rw [pc, pc_next]
  have rZ : Z.regs.get .rsp = SP e := by rw [st]; show (f.regs.set .rax 0).get .rsp = _; simp [hb.rsp]
  have aZ : Z.regs.get .rax = 0 := by rw [st]; show (f.regs.set .rax 0).get .rax = _; simp
  have mZ : Z.mem = f.mem := by rw [st]
  have dZ : Z.flags.df = false := by rw [st]; simp [Ssz.X86_64.df_logic, hb.df]
  have p2 := jmp_piece (m := m) (a := a) (e := e) 945 0xe#64 2 i945_l 961 (by decide)
    (by rw [ev_offset]; decide) Z pZ lZ (by rw [mZ]; exact h.text_of hb.mem) (by rw [rZ]; exact dsp) h.adm.valid
  obtain ⟨tr3, W, p3, lW, pW, rW, sW, aW, mW, dW⟩ := h.leave_exit (Z := {Z with rip := pcAt e.link 961})
    lZ rfl rZ dZ (by rw [show ({Z with rip := pcAt e.link 961} : Cpu).mem = f.mem from mZ]; exact hb.mem)
  refine ⟨_, W, (p1.append p2).append p3, lW, pW, rW, sW, by rw [aW]; exact aZ, by rw [mW]; exact mZ, dW⟩

/-- A refusal: restore `cursor.out` from local 72, then LEAVE, up to the `ret`. -/
theorem post_ref {f : Cpu} (hb : Base e m a f) (pc : f.rip = pcAt e.link 952) :
    ∃ tr W, Piece e m a f W tr 9 ∧ W.ms = none ∧ W.rip = pcAt e.link 975 ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = f.regs.get .rax ∧
      W.mem = f.mem.writeSize .q (nv a.cursor) (nv (out m a)) ∧ W.flags.df = false := by
  have dsp := h.depth_sp
  have r := h.rR
  have L72 := h.local_read f.mem 72 (by decide)
  rw [hb.saved] at L72
  have text := h.text_of hb.mem
  have pA : PathOk e m a [(952, i952), (957, i957)] f := by
    ev_path [hb.live, pc, hb.rsp, dsp, SP, text, L72, hb.r13]
    exact ⟨h.safe_frame false 72 8 (by decide), h.cursor_safe_w, h.text_of (h.memOK_cursor hb.mem _)⟩
  obtain ⟨trA, qA⟩ := path_piece _ f l_pref pA
  set ua := runPath [(952, i952), (957, i957)] f with hua
  have fa : ua.rip = pcAt e.link 961 ∧ ua.ms = none ∧ ua.flags.df = false ∧
      ua.mem = f.mem.writeSize .q (nv a.cursor) (nv (out m a)) ∧ ua.regs.get .rsp = SP e ∧
      ua.regs.get .rax = f.regs.get .rax := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, pc, hb.rsp, SP, L72, hb.r13, hb.df]
  obtain ⟨tr3, W, p3, lW, pW, rW, sW, aW, mW, dW⟩ := h.leave_exit (Z := ua) fa.2.1 fa.1 fa.2.2.2.2.1 fa.2.2.1
    (by rw [fa.2.2.2.1]; exact h.memOK_cursor hb.mem _)
  refine ⟨_, W, qA.append p3, lW, pW, rW, sW, by rw [aW]; exact fa.2.2.2.2.2, by rw [mW]; exact fa.2.2.2.1, dW⟩

/-- The return address in a memory with ENTER's bytes. -/
theorem return_read {M : Mem} (ok : MemOK e m a M) :
    M.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  have r := h.rR
  have hR : R e = (e.cpu.regs.get .rsp).toNat := rfl
  rw [h.rspR]
  apply load_congr
  intro j hj
  rw [nv_add, nv_toNat (show j < 2 ^ 64 by omega)]
  rw [ok.saved _ (by rw [nv_toNat (by omega)]; omega) (by rw [nv_toNat (by omega)]; omega), M1,
    pushMem_outside _ _ _ (by omega) _ (by rw [nv_toNat (by omega)]; omega)]

end Setup

end Ssz.X86_64.ssz_encode_value
