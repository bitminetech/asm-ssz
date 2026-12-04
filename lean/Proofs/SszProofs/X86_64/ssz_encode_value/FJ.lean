import SszProofs.X86_64.ssz_encode_value.FI

/-! Label 46 (pass 2) for a variable field, offsets 509 to 567: the offset stored into the
field's hole in write mode. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 2000000 in
theorem f2_patch {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) {u : Cpu}
    (L : LoopF2 e m a u v k) (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = true) :
    ∃ tr t n, Piece e m a u t tr n ∧ MidF e m a t v k ∧ n ≤ 14 := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have room := h.outRoom
  have cf := h.cursorFits
  have hj := h.fk_lt hbd hk
  obtain ⟨tr0, u1, q0, hb1, rip1, mem1, rcx1, regs1⟩ := h.f2_test hbd L hk
  rw [if_pos hv] at rip1
  obtain ⟨_, _, voff⟩ := h.field_vals (v := v) hk
  set o := varBefore (cw m a) v (FS m a) k .empty with ho
  have hole := Ssz.Proofs.Reference.CallSite.EncodeChild.pass1_hole_entry h.entry hbd hk hv
  have pl := h.pass_le_var (v := v) k
  have olen : o.size ≤ encodedLength m a := h.var_le_w0 hbd k
  have hole' : ((FS m a)[k]'hk).sszOffset + 4 ≤ (encFixedPass (cw m a) v (FS m a) ByteArray.empty).size := hole
  have pl' : (encFixedPass (cw m a) v (FS m a) ByteArray.empty).size ≤ o.size := pl
  have hat := Nat.le_trans hole' pl'
  have W := h.ctx_load hb1.mem 16 (by decide)
  have pB : PathOk e m a pH0 u1 := by
    simp only [pH0]
    ev_path [hb1.live, rip1, hb1.rbx, hb1.rsp, dsp, SP, W, h.text_of hb1.mem]
    exact h.ctx_safe 16 (by decide)
  obtain ⟨trB, qB⟩ := path_piece _ u1 l_pH0 pB
  set ub := runPath pH0 u1 with hub
  have fb : ub.rip = pcAt e.link 591 ∧ Cc.e.eval ub.flags = decide (nv (ctxWrite m a.ctx) = 0#64) ∧
      ub.mem = u1.mem ∧ ub.regs = u1.regs ∧ ub.flags.df = false ∧ ub.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pH0, hub, hb1.live, rip1, hb1.rbx, W, ssz_get_generalized_index.e_sub, df_sub, hb1.df]
    rfl
  have hbb : Base e m a ub := ⟨fb.2.2.2.2.2, fb.2.2.2.2.1, by rw [fb.2.2.2.1]; exact hb1.rsp,
    by rw [fb.2.2.2.1]; exact hb1.rbx, by rw [fb.2.2.2.1]; exact hb1.r12, by rw [fb.2.2.2.1]; exact hb1.r13,
    by rw [fb.2.2.1]; exact hb1.mem, by rw [fb.2.2.1]; exact hb1.kind, by rw [fb.2.2.1]; exact hb1.saved⟩
  have pj := h.jcc_base hbb 591 .e 0x7 2 l_591 600 (by decide) (by rw [ev_offset]; decide) fb.1
  have rg : ∀ g, g ≠ .rax → g ≠ .rcx → ub.regs.get g = u.regs.get g := fun g n1 n2 => by
    rw [fb.2.2.2.1, regs1 g n1 n2]
  have mb : ub.mem = u.mem := by rw [fb.2.2.1, mem1]
  have rcxb : ub.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) := by rw [fb.2.2.2.1]; exact rcx1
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
    have CR : ub.mem.readSize .q (nv a.cursor) = nv (out m a + o.size) := by
      rw [mb, h.cursor_read, L.out.1]
    have I64 : ub.mem.readSize .q (nv (R e - 136 + 64)) = nv (out m a) := by
      rw [h.local_read _ 64 (by decide), mb, L.start]
    have F16 := h.fieldJ_load hbb.mem hj 16 (by decide)
    have offl := u64_lt m ((D m a).fieldAddr ((nd m a).element + k) + 16)
    have hat' := hat
    rw [voff] at hat'
    have h1 : (nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)) * Scale.s1.toVal).toNat =
        u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) := by
      rw [BitVec.toNat_mul, nv_toNat offl, show (Scale.s1.toVal).toNat = 1 from rfl, Nat.mul_one, Nat.mod_eq_of_lt offl]
    have h1' : (nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)) * 1 : Val).toNat =
        u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) := h1
    have hsub := sub_out (out m a) o.size (by omega)
    have wr : ∀ j < 4, writable m a (nv (out m a + u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) + j)) := fun j hj => by
      rw [Nat.add_assoc]; exact h.out_writable hw _ (by omega)
    have pC : PathOk e m a pH1 uc := by
      simp only [pH1]
      ev_path [huc, hbb.live, hbb.r13, hbb.rsp, dsp, SP, CR, I64, rcxb, F16, h1, hsub, stIdx1_step', acc_stIdx1,
        h.text_of hbb.mem]
      exact ⟨h.cursor_safe_r, h.safe_frame false 64 8 (by decide), h.fieldJ_safe hj 16 (by decide),
        h.safe_write _ 4 (by omega) wr⟩
    obtain ⟨trC, qC⟩ := path_piece _ uc l_pH1 pC
    set ud := runPath pH1 uc with hud
    set M' := u.mem.writeSize .d (nv (out m a + u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)))
      (nv o.size &&& Size.d.mask) with hM'
    have CRu : u.mem.readSize .q (nv a.cursor) = nv (out m a + o.size) := by
      rw [h.cursor_read, L.out.1]
    have I64u : u.mem.readSize .q (nv (R e - 136 + 64)) = nv (out m a) := by
      rw [h.local_read _ 64 (by decide), L.start]
    have F16u : u.mem.readSize .q (nv ((D m a).fieldAddr ((nd m a).element + k) + 16)) =
        nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)) := by rw [← mb]; exact F16
    have fd : ud.rip = pcAt e.link 600 ∧ ud.mem = M' ∧ ud.flags.df = false ∧ ud.ms = none ∧
        (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → ud.regs.get g = ub.regs.get g) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ev_path [pH1, hud, huc, hbb.live, stIdx1_step']
      · ev_path [pH1, hud, huc, hbb.live, hbb.r13, hbb.rsp, SP, rcxb, hsub, mb, CRu, I64u, F16u, h1, h1',
          stIdx1_step']
        exact hM'.symm
      · ev_path [pH1, hud, huc, hbb.live, fb.2.2.2.2.1, df_sub, stIdx1_step']
      · ev_path [pH1, hud, huc, hbb.live, stIdx1_step']
      intro g n1 n2 n3
      ev_path [pH1, hud, huc, hbb.live, stIdx1_step', Regs.get_set_ne _ _ _ _ (Ne.symm n1),
        Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
    have ok' : MemOK e m a M' := h.memOK_dword hb.mem _ (by omega) wr _
    have rd : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ud.regs.get g = u.regs.get g :=
      fun g n0 n1 n2 n3 => by rw [fd.2.2.2.2 g n0 n2 n3, rg g n0 n1]
    have lo : ∀ d, d + 8 ≤ 144 → u64At ud.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) :=
      fun d hd => by rw [fd.2.1, hM', h.local_dword _ _ (by omega) wr d hd]
    refine ⟨_, _, _, ((q0.append qB).append pj).append qC, ⟨⟨fd.2.2.2.1, fd.2.2.1,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rsp,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rbx,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r12,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r13,
      by rw [fd.2.1]; exact ok', by rw [lo 32 (by decide)]; exact hb.kind, by rw [lo 72 (by decide)]; exact hb.saved⟩, fd.1,
      by rw [fd.2.2.2.2 _ (by decide) (by decide) (by decide)]; exact rcxb,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact L.r14,
      by rw [lo 40 (by decide)]; exact L.cnt, by rw [lo 56 (by decide)]; exact L.idx,
      by rw [lo 64 (by decide)]; exact L.start, ?_, hk⟩, ?_⟩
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
    refine ⟨_, _, _, (q0.append qB).append pj, ⟨hbb.rip _, rfl,
      by show ub.regs.get .rcx = _; exact rcxb,
      by show ub.regs.get .rbp = _; rw [rg _ (by decide) (by decide)]; exact L.rbp,
      by show ub.regs.get .r14 = _; rw [rg _ (by decide) (by decide)]; exact L.r14,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.cnt, by show u64At ub.mem.read _ = _; rw [mb]; exact L.idx,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.start, ?_, hk⟩, by simp only [List.length_cons, List.length_nil, pH0]; omega⟩
    show OutH m a ub.mem _ _
    rw [mb]
    exact outH_nowrite (Bool.eq_false_iff.mpr hw) L.out psz

end Setup

end Ssz.X86_64.ssz_encode_value
