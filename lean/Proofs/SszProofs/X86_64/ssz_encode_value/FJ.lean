import SszProofs.X86_64.ssz_encode_value.FI

/-! Label 46 (pass 2) for a variable field, offsets 509 to 567: the offset stored into the
field's hole in write mode. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)


def pChk2 : List (Nat × Instr) := [(561, i561), (565, i565), (570, i570), (573, i573), (576, i576)]
theorem l_pChk2 : pathListed pChk2 = true := by decide +kernel
theorem l_580 : listed ev 580 [i580] = true := i580_l

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- Offsets 561 to 580 and the refusal: the offset `o` of a variable field must be below 2^32. -/
theorem f2_chk {u : Cpu} (hb : Base e m a u) (rip : u.rip = pcAt e.link 561) {o : Nat}
    (hcur : u64At u.mem.read a.cursor = out m a + o) (ho : out m a + o < 2 ^ 64)
    (hst : u64At u.mem.read (R e - 136 + 64) = out m a) :
    ∃ tr t n, Piece e m a u t tr n ∧
      (o < 2 ^ 32 ∧ n = 6 ∧ Base e m a t ∧ t.rip = pcAt e.link 586 ∧ t.mem = u.mem ∧
        t.regs.get .rax = nv o ∧ t.regs.get .rdx = nv (out m a) ∧
        (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → t.regs.get g = u.regs.get g) ∨
       2 ^ 32 ≤ o ∧ n = 7 ∧ Refused e m a t 31) := by
  have dsp := h.depth_sub 136 (by decide)
  have CR : u.mem.readSize .q (nv a.cursor) = nv (out m a + o) := by rw [h.cursor_read, hcur]
  have I64 : u.mem.readSize .q (nv (R e - 136 + 64)) = nv (out m a) := by rw [h.local_read _ 64 (by decide), hst]
  have hsub := sub_out (out m a) o ho
  have ol : o < 2 ^ 64 := by omega
  have pA : PathOk e m a pChk2 u := by
    simp only [pChk2]
    ev_path [hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, h.text_of hb.mem]
    exact ⟨h.cursor_safe_r, h.safe_frame false 64 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pChk2 pA
  set ua := runPath pChk2 u with hua
  have fa : ua.rip = pcAt e.link 580 ∧ Cc.ne.eval ua.flags = decide (2 ^ 32 ≤ o) ∧ ua.mem = u.mem ∧
      ua.flags.df = false ∧ ua.ms = none ∧ ua.regs.get .rax = nv o ∧ ua.regs.get .rdx = nv (out m a) ∧
      (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → ua.regs.get g = u.regs.get g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, ne_shr]
      exact ne32 o ol
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, hb.df, df_sub, df_shift]
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · intro g n1 n2 n3
      ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol,
        Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
  have ne : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → ua.regs.get g = u.regs.get g := fa.2.2.2.2.2.2.2
  have hba : Base e m a ua := ⟨fa.2.2.2.2.1, fa.2.2.2.1, by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.rbx,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.r12,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem,
    by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 580 .ne 0x169 6 l_580 947 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.1] at pj
  by_cases hc : 2 ^ 32 ≤ o
  · rw [decide_eq_true hc, if_pos rfl] at pj
    obtain ⟨trR, g, qR, Rf⟩ := h.ref_range (hba.rip _) rfl
    exact ⟨_, g, 7, (qA.append pj).append qR, Or.inr ⟨hc, rfl, Rf⟩⟩
  · rw [decide_eq_false hc] at pj
    simp only [Bool.false_eq_true, if_false] at pj
    exact ⟨_, _, 6, qA.append pj, Or.inl ⟨by omega, rfl, hba.rip _, rfl, fa.2.2.1, fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1, ne⟩⟩


set_option maxHeartbeats 4000000 in
theorem f2_patch {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) {u : Cpu}
    (L : LoopF2 e m a u v k) (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = true) :
    ∃ tr t n, Piece e m a u t tr n ∧
      ((MidF e m a t v k ∧ (varBefore (cw m a) v (FS m a) k .empty).size < 2 ^ 32) ∨
        (Refused e m a t 31 ∧ 2 ^ 32 ≤ (varBefore (cw m a) v (FS m a) k .empty).size)) ∧ n ≤ 20 := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have room := h.outRoom
  have cf := h.cursorFits
  have hj := h.fk_lt hbd hk
  obtain ⟨tr0, u1, q0, hb1', rip1', mem1, rcx1, regs1⟩ := h.f2_test hbd L hk
  rw [if_pos hv] at rip1'
  obtain ⟨_, _, voff⟩ := h.field_vals (v := v) hk
  set o := varBefore (cw m a) v (FS m a) k .empty with ho
  have hole := Ssz.Proofs.Reference.CallSite.EncodeChild.pass1_hole_entry h.entry hbd hk hv
  have pl := h.pass_le_var (v := v) k
  have olen : o.size ≤ encodedLength m a := h.var_le_w0 hbd k
  have hole' : ((FS m a)[k]'hk).sszOffset + 4 ≤ (encFixedPass (cw m a) v (FS m a) ByteArray.empty).size := hole
  have pl' : (encFixedPass (cw m a) v (FS m a) ByteArray.empty).size ≤ o.size := pl
  have hat := Nat.le_trans hole' pl'
  have hcur : u64At u1.mem.read a.cursor = out m a + o.size := by rw [mem1]; exact L.out.1
  have hst : u64At u1.mem.read (R e - 136 + 64) = out m a := by rw [mem1]; exact L.start
  have ho64 : out m a + o.size < 2 ^ 64 := by omega
  obtain ⟨trK, u2, nK, qK, cs⟩ := h.f2_chk hb1' rip1' hcur ho64 hst
  rcases cs with ⟨hlt, n6, hb1, rip1, mem2, rax2, rdx2, rg2⟩ | ⟨hge, n7, Rf⟩
  swap
  · exact ⟨_, _, _, q0.append qK, Or.inr ⟨Rf, hge⟩, by omega⟩
  have W := h.ctx_load hb1.mem 16 (by decide)
  have pB : PathOk e m a pH0 u2 := by
    simp only [pH0]
    ev_path [hb1.live, rip1, hb1.rbx, hb1.rsp, dsp, SP, W, h.text_of hb1.mem]
    exact h.ctx_safe 16 (by decide)
  obtain ⟨trB, qB⟩ := path_piece _ u2 l_pH0 pB
  set ub := runPath pH0 u2 with hub
  have fb : ub.rip = pcAt e.link 591 ∧ Cc.e.eval ub.flags = decide (nv (ctxWrite m a.ctx) = 0#64) ∧
      ub.mem = u2.mem ∧ ub.regs = u2.regs ∧ ub.flags.df = false ∧ ub.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pH0, hub, hb1.live, rip1, hb1.rbx, W, ssz_get_generalized_index.e_sub, df_sub, hb1.df]
    rfl
  have hbb : Base e m a ub := ⟨fb.2.2.2.2.2, fb.2.2.2.2.1, by rw [fb.2.2.2.1]; exact hb1.rsp,
    by rw [fb.2.2.2.1]; exact hb1.rbx, by rw [fb.2.2.2.1]; exact hb1.r12, by rw [fb.2.2.2.1]; exact hb1.r13,
    by rw [fb.2.2.1]; exact hb1.mem, by rw [fb.2.2.1]; exact hb1.kind,
      by rw [fb.2.2.1]; exact hb1.saved⟩
  have pj := h.jcc_base hbb 591 .e 0x7 2 l_591 600 (by decide) (by rw [ev_offset]; decide) fb.1
  have rg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ub.regs.get g = u.regs.get g := fun g n1 n2 n3 n4 => by
    rw [fb.2.2.2.1, rg2 g n1 n3 n4, regs1 g n1 n2]
  have mb : ub.mem = u.mem := by rw [fb.2.2.1, mem2, mem1]
  have rcxb : ub.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) := by
    rw [fb.2.2.2.1, rg2 .rcx (by decide) (by decide) (by decide)]; exact rcx1
  have raxv : ub.regs.get .rax = nv o.size := by rw [fb.2.2.2.1]; exact rax2
  have rdxv : ub.regs.get .rdx = nv (out m a) := by rw [fb.2.2.2.1]; exact rdx2
  have hb := L.base
  have hpre := var_pre_eq (cw m a) v (FS m a) k hk
  by_cases hw : writes m a = true
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = false := by
      simp only [decide_eq_false_iff_not]
      intro c0
      exact (h.writes_iff.mp hw) ((nv_eq_iff (u64_lt _ _) (by decide)).mp c0)
    rw [fb.2.1, hz] at pj
    simp only [Bool.false_eq_true, if_false] at pj
    set uc := {ub with rip := pcAt e.link (591 + 2)} with huc
    have F16 := h.fieldJ_load hbb.mem hj 16 (by decide)
    have offl := u64_lt m ((D m a).fieldAddr ((nd m a).element + k) + 16)
    have hat' := hat
    rw [voff] at hat'
    have h1 : (nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)) * Scale.s1.toVal).toNat =
        u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) := by
      rw [BitVec.toNat_mul, nv_toNat offl, show (Scale.s1.toVal).toNat = 1 from rfl, Nat.mul_one, Nat.mod_eq_of_lt offl]
    have h1' : (nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)) * 1 : Val).toNat =
        u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) := h1
    have wr : ∀ j < 4, writable m a (nv (out m a + u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) + j)) := fun j hj => by
      rw [Nat.add_assoc]; exact h.out_writable hw _ (by omega)
    have pC : PathOk e m a pH1 uc := by
      simp only [pH1]
      ev_path [huc, hbb.live, hbb.rsp, dsp, SP, rcxb, F16, h1, raxv, rdxv, stIdx1_step', acc_stIdx1,
        h.text_of hbb.mem]
      exact ⟨h.fieldJ_safe hj 16 (by decide), h.safe_write _ 4 (by omega) wr⟩
    obtain ⟨trC, qC⟩ := path_piece _ uc l_pH1 pC
    set ud := runPath pH1 uc with hud
    set M' := u.mem.writeSize .d (nv (out m a + u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)))
      (nv o.size &&& Size.d.mask) with hM'
    have F16u : u.mem.readSize .q (nv ((D m a).fieldAddr ((nd m a).element + k) + 16)) =
        nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)) := by rw [← mb]; exact F16
    have fd : ud.rip = pcAt e.link 600 ∧ ud.mem = M' ∧ ud.flags.df = false ∧ ud.ms = none ∧
        (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → ud.regs.get g = ub.regs.get g) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ev_path [pH1, hud, huc, hbb.live, stIdx1_step']
      · ev_path [pH1, hud, huc, hbb.live, rcxb, raxv, rdxv, mb, F16u, h1, h1', stIdx1_step']
        exact hM'.symm
      · ev_path [pH1, hud, huc, hbb.live, fb.2.2.2.2.1, df_sub, stIdx1_step']
      · ev_path [pH1, hud, huc, hbb.live, stIdx1_step']
      intro g n1 n2 n3
      ev_path [pH1, hud, huc, hbb.live, stIdx1_step', Regs.get_set_ne _ _ _ _ (Ne.symm n1),
        Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
    have ok' : MemOK e m a M' := h.memOK_dword hb.mem _ (by omega) wr _
    have rd : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ud.regs.get g = u.regs.get g :=
      fun g n0 n1 n2 n3 => by rw [fd.2.2.2.2 g n0 n2 n3, rg g n0 n1 n2 n3]
    have lo : ∀ d, d + 8 ≤ 144 → u64At ud.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) :=
      fun d hd => by rw [fd.2.1, hM', h.local_dword _ _ (by omega) wr d hd]
    refine ⟨_, _, _, (((q0.append qK).append qB).append pj).append qC, Or.inl ⟨⟨⟨fd.2.2.2.1, fd.2.2.1,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rsp,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rbx,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r12,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r13,
      by rw [fd.2.1]; exact ok', by rw [lo 32 (by decide)]; exact hb.kind,
      by rw [lo 72 (by decide)]; exact hb.saved⟩, fd.1,
      by rw [fd.2.2.2.2 _ (by decide) (by decide) (by decide)]; exact rcxb,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact L.r14,
      by rw [lo 40 (by decide)]; exact L.cnt, by rw [lo 56 (by decide)]; exact L.idx,
      by rw [lo 64 (by decide)]; exact L.start, ?_, hk⟩, hlt⟩, ?_⟩
    · rw [fd.2.1, hpre, voff]
      exact outH_mono (h.outH_patch hw L.out hat' olen o.size (by omega))
        (fun i hi => holes2_var _ k hk i (by rw [voff]; exact hi))
    · simp only [List.length_cons, List.length_nil, pH0, pH1]; omega
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = true := by
      have c0 : ctxWrite m a.ctx = 0 := by
        by_contra c1; exact hw (h.writes_iff.mpr c1)
      rw [c0]; rfl
    rw [fb.2.1, hz] at pj
    simp only [if_true] at pj
    have psz : (varPre (cw m a) v (FS m a) k .empty).size = o.size := by
      rw [hpre]; exact Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size_eq _ _ _ hat
    refine ⟨_, _, _, ((q0.append qK).append qB).append pj, Or.inl ⟨⟨hbb.rip _, rfl,
      by show ub.regs.get .rcx = _; exact rcxb,
      by show ub.regs.get .rbp = _; rw [rg _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
      by show ub.regs.get .r14 = _; rw [rg _ (by decide) (by decide) (by decide) (by decide)]; exact L.r14,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.cnt, by show u64At ub.mem.read _ = _; rw [mb]; exact L.idx,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.start, ?_, hk⟩, hlt⟩, by simp only [List.length_cons, List.length_nil, pH0]; omega⟩
    show OutH m a ub.mem _ _
    rw [mb]
    exact outH_nowrite (Bool.eq_false_iff.mpr hw) L.out psz

end Setup

end Ssz.X86_64.ssz_encode_value
