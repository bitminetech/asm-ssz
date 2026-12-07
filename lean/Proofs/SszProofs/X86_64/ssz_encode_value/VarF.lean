import SszProofs.X86_64.ssz_encode_value.VarE

/-! Label 71, offsets 796 to 815: the write mode test and the offset store into hole `k`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem nest_pre_eq {ee c A k : Nat} :
    nestPre m (cw m a) ee c A k .empty = patchOffset (nestBefore m (cw m a) ee c A k .empty) (4 * k)
      (nestBefore m (cw m a) ee c A k .empty).size := by
  unfold nestPre; simp only [ByteArray.size_empty, Nat.zero_add, Nat.sub_zero]

set_option maxHeartbeats 8000000 in
/-- Offsets 784 to 815: from the loop head with `k < c` to offset 818, the offset of
element `k` in its hole in write mode. -/
theorem var_mid {ee c A k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u : Cpu} (L : LoopV e m a u ee c A k) (hk : k < c) :
    ∃ tr t n, Piece e m a u t tr n ∧
      ((MidV e m a t 878 ee c A k ∧ (nestBefore m (cw m a) ee c A k .empty).size < 2 ^ 32) ∨
        (Refused e m a t 31 ∧ 2 ^ 32 ≤ (nestBefore m (cw m a) ee c A k .empty).size)) ∧ n ≤ 12 := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have room := h.outRoom
  have cf := h.cursorFits
  obtain ⟨tr0, u1, q0, hb1', rip1', mem1, regs1⟩ := h.var_test L hk
  set o := nestBefore m (cw m a) ee c A k .empty with ho
  have pc0 : PCall m a ee (nestSlot m A k) (nestPre m (cw m a) ee c A k .empty) := .elemVar hbd hs hk
  obtain ⟨cb0, ok0, _, _, hroom0, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
  have psz := h.nest_pre_size (ee := ee) (A := A) hk
  have olen : o.size ≤ encodedLength m a := by
    rw [ho]; omega
  have o4 : 4 * c ≤ o.size := h.nest_size_le
  have hcur : u64At u1.mem.read a.cursor = out m a + o.size := by rw [mem1]; exact L.out.1
  have hst : u64At u1.mem.read (R e - 136 + 64) = out m a := by rw [mem1]; exact L.start
  have ho64 : out m a + o.size < 2 ^ 64 := by omega
  obtain ⟨trK, u2, nK, qK, cs⟩ := h.var_chk hb1' rip1' hcur ho64 hst
  rcases cs with ⟨hlt, n6, hb1, rip1, mem2, rcx2, rdx2, rg2⟩ | ⟨hge, n7, Rf⟩
  swap
  · exact ⟨_, _, _, q0.append qK, Or.inr ⟨Rf, hge⟩, by omega⟩
  have W := h.ctx_load hb1.mem 16 (by decide)
  have pB : PathOk e m a pV2 u2 := by
    simp only [pV2]
    ev_path [hb1.live, rip1, hb1.rbx, hb1.rsp, dsp, SP, W, h.text_of hb1.mem]
    exact h.ctx_safe 16 (by decide)
  obtain ⟨trB, qB⟩ := path_piece _ u2 l_pV2 pB
  set ub := runPath pV2 u2 with hub
  have fb : ub.rip = pcAt e.link 873 ∧ Cc.e.eval ub.flags = decide (nv (ctxWrite m a.ctx) = 0#64) ∧
      ub.mem = u2.mem ∧ ub.regs = u2.regs ∧ ub.flags.df = false ∧ ub.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pV2, hub, hb1.live, rip1, hb1.rbx, W, ssz_get_generalized_index.e_sub, df_sub, hb1.df]
    rfl
  have hbb : Base e m a ub := ⟨fb.2.2.2.2.2, fb.2.2.2.2.1, by rw [fb.2.2.2.1]; exact hb1.rsp,
    by rw [fb.2.2.2.1]; exact hb1.rbx, by rw [fb.2.2.2.1]; exact hb1.r12, by rw [fb.2.2.2.1]; exact hb1.r13,
    by rw [fb.2.2.1]; exact hb1.mem, by rw [fb.2.2.1]; exact hb1.kind,
      by rw [fb.2.2.1]; exact hb1.saved⟩
  have pj := h.jcc_base hbb 873 .e 0x3 2 l_873 878 (by decide) (by rw [ev_offset]; decide) fb.1
  have rg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ub.regs.get g = u.regs.get g := fun g hg h2 h3 h4 => by
    rw [fb.2.2.2.1, rg2 g h2 h3 h4, regs1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have mb : ub.mem = u.mem := by rw [fb.2.2.1, mem2, mem1]
  by_cases hw : writes m a = true
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = false := by
      simp only [decide_eq_false_iff_not]
      intro c0
      exact (h.writes_iff.mp hw) ((nv_eq_iff (u64_lt _ _) (by decide)).mp c0)
    rw [fb.2.1, hz] at pj
    simp only [Bool.false_eq_true, if_false] at pj
    set uc := {ub with rip := pcAt e.link (873 + 2)} with huc
    have CR : ub.mem.readSize .q (nv a.cursor) = nv (out m a + o.size) := by
      rw [mb, h.cursor_read, L.out.1]
    have I64 : ub.mem.readSize .q (nv (R e - 136 + 64)) = nv (out m a) := by
      rw [h.local_read _ 64 (by decide), mb, L.start]
    have CRu : u.mem.readSize .q (nv a.cursor) = nv (out m a + o.size) := by
      rw [h.cursor_read, L.out.1]
    have I64u : u.mem.readSize .q (nv (R e - 136 + 64)) = nv (out m a) := by
      rw [h.local_read _ 64 (by decide), L.start]
    have rax : ub.regs.get .rax = nv k := by
      rw [fb.2.2.2.1, rg2 .rax (by decide) (by decide) (by decide), regs1, Regs.get_set_same]
    have rcxv : ub.regs.get .rcx = nv o.size := by rw [fb.2.2.2.1]; exact rcx2
    have rdxv : ub.regs.get .rdx = nv (out m a) := by rw [fb.2.2.2.1]; exact rdx2
    have hk4 : (nv k * 4 : Val).toNat = 4 * k := by
      rw [BitVec.toNat_mul, nv_toNat (by omega)]; simp; omega
    have hsub := sub_out (out m a) o.size (by omega)
    have wr : ∀ j < 4, writable m a (nv (out m a + 4 * k + j)) := fun j hj => by
      rw [Nat.add_assoc]; exact h.out_writable hw _ (by omega)
    have pC : PathOk e m a pV3 uc := by
      simp only [pV3]
      ev_path [huc, hbb.live, hbb.rsp, SP, dsp, rcxv, rdxv, rax, hk4, Scale.toVal, h.text_of hbb.mem]
      exact h.safe_write _ 4 (by omega) wr
    obtain ⟨trC, qC⟩ := path_piece _ uc l_pV3 pC
    set ud := runPath pV3 uc with hud
    set M' := u.mem.writeSize .d (nv (out m a + 4 * k)) (nv o.size &&& Size.d.mask) with hM'
    have fd : ud.rip = pcAt e.link 878 ∧ ud.mem = M' ∧ ud.flags.df = false ∧ ud.ms = none ∧
        (∀ g, g ≠ .rcx → g ≠ .rdx → ud.regs.get g = ub.regs.get g) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ev_path [pV3, hud, huc, hbb.live, stIdx4_step']
      · ev_path [pV3, hud, huc, hbb.live, rcxv, rdxv, rax, hk4, mb, stIdx4_step']
        exact hM'.symm
      · ev_path [pV3, hud, huc, hbb.live, fb.2.2.2.2.1, df_sub, stIdx4_step']
      · ev_path [pV3, hud, huc, hbb.live, stIdx4_step']
      intro g n1 n2
      ev_path [pV3, hud, huc, hbb.live, stIdx4_step', Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]
    have ok' : MemOK e m a M' := h.memOK_dword L.base.mem _ (by omega) wr _
    have rd : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ud.regs.get g = u.regs.get g := fun g n0 n1 n2 n3 => by
      rw [fd.2.2.2.2 g n1 n2, rg g n0 n1 n2 n3]
    have lo : ∀ d, d + 8 ≤ 144 → u64At ud.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) :=
      fun d hd => by rw [fd.2.1, hM', h.local_dword _ _ (by omega) wr d hd]
    have hb := L.base
    refine ⟨_, _, _, (((q0.append qK).append qB).append pj).append qC, Or.inl ⟨⟨⟨fd.2.2.2.1, fd.2.2.1,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rsp,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rbx,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r12,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r13,
      by rw [fd.2.1]; exact ok', by rw [lo 32 (by decide)]; exact hb.kind,
      by rw [lo 72 (by decide)]; exact hb.saved⟩, fd.1,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
      by rw [lo 40 (by decide)]; exact L.cnt, by rw [lo 48 (by decide)]; exact L.ptr,
      by rw [lo 56 (by decide)]; exact L.idx, by rw [lo 64 (by decide)]; exact L.start, ?_, hk⟩, hlt⟩, ?_⟩
    · rw [fd.2.1, h.nest_pre_eq]
      have o4' := h.nest_size_le (ee := ee) (c := c) (A := A) (k := k)
      exact outH_mono (h.outH_patch hw L.out (at_ := 4 * k) (by omega) olen o.size (by omega)) (holes_next k c)
    · simp only [List.length_cons, List.length_nil, pV2, pV3]; omega
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = true := by
      have c0 : ctxWrite m a.ctx = 0 := by
        by_contra c1; exact hw (h.writes_iff.mpr c1)
      rw [c0]; rfl
    rw [fb.2.1, hz] at pj
    simp only [if_true] at pj
    have hb := L.base
    refine ⟨_, _, _, ((q0.append qK).append qB).append pj, Or.inl ⟨⟨hbb.rip _, rfl,
      by show ub.regs.get .rbp = _; rw [rg _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.cnt, by show u64At ub.mem.read _ = _; rw [mb]; exact L.ptr,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.idx, by show u64At ub.mem.read _ = _; rw [mb]; exact L.start,
      ?_, hk⟩, hlt⟩, by simp only [List.length_cons, List.length_nil, pV2]; omega⟩
    show OutH m a ub.mem _ _
    rw [mb]
    exact outH_nowrite (Bool.eq_false_iff.mpr hw) L.out (by rw [h.nest_pre_size hk])

end Setup

end Ssz.X86_64.ssz_encode_value
