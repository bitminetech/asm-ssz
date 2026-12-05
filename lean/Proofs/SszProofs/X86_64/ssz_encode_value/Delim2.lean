import SszProofs.X86_64.ssz_encode_value.Delim

/-! The `BitList` delimiter, case `count mod 8 = 0` (offsets 0x121 to 0x137): `cursor.out`
moves past one more byte, and in write mode that byte is 1. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem l_295 : listed ev 295 [i295] = true := by decide +kernel
theorem l_310 : listed ev 310 [i310] = true := by decide +kernel
theorem l_319 : listed ev 319 [i319] = true := by decide +kernel
theorem l_pZ : pathListed [(297, i297), (301, i301), (305, i305)] = true := by decide +kernel
theorem l_p316 : pathListed [(316, i316)] = true := by decide +kernel


/-- Delimiter instructions for a byte-aligned bit-list length. -/
def delimZeroCode (write : Bool) : List Instr :=
  [i295, i297, i301, i305, i310] ++ if write then [i316, i319] else []

/-- Cursor update, mode read, then the optional new delimiter byte. -/
def delimZeroAccess (a : Args) (endOut : Nat) (write : Bool) : List DataAccess :=
  [⟨true, nv a.cursor, 8⟩, ⟨false, nv (a.ctx + 16), 8⟩] ++ if write then [⟨true, nv endOut, 1⟩] else []

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem delim_zero_observed {u : Cpu} {o : ByteArray} {c : Nat} (hW : W0 m a = markDelimiter o c) (hc : c % 8 = 0)
    (Dl : AtDelim e m a u o c) : ∃ tr t n, Piece e m a u t tr n ∧
      tr.map Prod.snd = delimZeroCode (writes m a) ∧
      accessList (observe u (tr.map Prod.snd)) = delimZeroAccess a (out m a + o.size) (writes m a) ∧ Done e m a t (W0 m a) ∧ n ≤ 7 := by
  have hb := Dl.base
  have dsp := h.depth_sub 136 (by decide)
  have room := h.outRoom
  have cf := h.cursorFits
  have hP : W0 m a = o.push 1 := by rw [hW]; unfold markDelimiter; rw [if_pos hc]
  have sz : (W0 m a).size = o.size + 1 := by rw [hP, ba_push_size]
  have le := h.len_eq
  have pj := h.jcc_base hb 295 .ne 0x1b 2 l_295 324 (by decide) (by rw [ev_offset]; decide) Dl.rip
  rw [Dl.fl, hc] at pj
  simp only [show (nv 0 == 0) = true from rfl, Bool.not_true, Bool.false_eq_true, if_false] at pj
  set u1 := {u with rip := pcAt e.link (295 + 2)} with hu1
  have M1ok := h.memOK_cursor hb.mem (nv (out m a + o.size + 1))
  have W16 := h.ctx_load M1ok 16 (by decide)
  have pA : PathOk e m a [(297, i297), (301, i301), (305, i305)] u1 := by
    ev_path [hu1, hb.live, hb.rsp, hb.r13, hb.rbx, dsp, SP, h.text_of hb.mem, Dl.rdi, h.text_of M1ok]
    exact ⟨h.cursor_safe_w, h.ctx_safe 16 (by decide)⟩
  obtain ⟨trA, qA, codeA⟩ := path_piece_instrs _ u1 l_pZ pA
  set ua := runPath [(297, i297), (301, i301), (305, i305)] u1 with hua
  set M1 := u.mem.writeSize .q (nv a.cursor) (nv (out m a + o.size + 1)) with hM1
  rw [hM1] at W16
  have fa : ua.rip = pcAt e.link 310 ∧ ua.ms = none ∧ ua.flags.df = false ∧ ua.mem = M1 ∧
      ua.regs.get .rsp = u.regs.get .rsp ∧ ua.regs.get .rbx = u.regs.get .rbx ∧
      ua.regs.get .r12 = u.regs.get .r12 ∧ ua.regs.get .r13 = u.regs.get .r13 ∧
      ua.regs.get .rdi = nv (out m a + o.size) ∧
      Cc.e.eval ua.flags = decide (nv (ctxWrite m a.ctx) = 0#64) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hu1, hb.live, hb.df, df_sub, hb.rbx, hb.r13, Dl.rdi, W16, ssz_get_generalized_index.e_sub]
    all_goals rfl
  have kindM1 : u64At M1.read (R e - 136 + 32) = (nd m a).kind := by
    rw [hM1, h.local_cursor _ 32 (by decide), hb.kind]
  have savedM1 : u64At M1.read (R e - 136 + 72) = out m a := by
    rw [hM1, h.local_cursor _ 72 (by decide), hb.saved]
  have hba : Base e m a ua := ⟨fa.2.1, fa.2.2.1, by rw [fa.2.2.2.2.1]; exact hb.rsp,
    by rw [fa.2.2.2.2.2.1]; exact hb.rbx, by rw [fa.2.2.2.2.2.2.1]; exact hb.r12,
    by rw [fa.2.2.2.2.2.2.2.1]; exact hb.r13, by rw [fa.2.2.2.1]; exact M1ok, by rw [fa.2.2.2.1]; exact kindM1, by rw [fa.2.2.2.1]; exact savedM1⟩
  have pj2 := h.jcc_base hba 310 .e 0x273 6 l_310 943 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.2.2.2.2.2.2.2.2] at pj2
  have cur1 : u64At M1.read a.cursor = out m a + (o.push 1).size := by
    rw [hM1, h.u64_cursor_store, nv_toNat (by omega), ba_push_size]; omega
  have accessA : accessList (observe u1 (trA.map Prod.snd)) =
      [⟨true, nv a.cursor, 8⟩, ⟨false, nv (a.ctx + 16), 8⟩] := by
    rw [codeA]
    ev_path [observe, accessList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      hu1, hb.live, hb.r13, hb.rbx, Dl.rdi]
    rfl
  have first : accessList (observe u (([(u.rip, (⟨.jcc .ne 27, 2⟩ : Instr))] ++ trA).map Prod.snd)) =
      [⟨true, nv a.cursor, 8⟩, ⟨false, nv (a.ctx + 16), 8⟩] := by
    rw [pj.access_append (right := trA), accessA]
    rfl
  have beforeAccess : accessList (observe u ((([(u.rip, (⟨.jcc .ne 27, 2⟩ : Instr))] ++ trA) ++ [(ua.rip, (⟨.jcc .e 627, 6⟩ : Instr))]).map Prod.snd)) =
      [⟨true, nv a.cursor, 8⟩, ⟨false, nv (a.ctx + 16), 8⟩] := by
    rw [(pj.append qA).access_append, first]
    rfl
  by_cases hw : writes m a = true
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = false := by
      simp only [decide_eq_false_iff_not]
      intro c0; exact (h.writes_iff.mp hw) ((nv_eq_iff (u64_lt _ _) (by decide)).mp c0)
    rw [hz] at pj2
    simp only [Bool.false_eq_true, if_false] at pj2
    set ub := {ua with rip := pcAt e.link (310 + 6)} with hub
    have wr := h.out_writable hw o.size (by omega)
    have pB : PathOk e m a [(316, i316)] ub := by
      ev_path [hub, fa.2.1, fa.2.2.2.2.1, hb.rsp, dsp, SP, h.text_of hba.mem, fa.2.2.2.2.2.2.2.2.1]
      exact h.safe_write _ 1 (by omega) (fun j hj => by
        rw [show j = 0 by omega, Nat.add_zero]; exact wr)
    obtain ⟨trB, qB, codeB⟩ := path_piece_instrs _ ub l_p316 pB
    set uc := runPath [(316, i316)] ub with huc
    set M2 := M1.writeSize .b (nv (out m a + o.size)) (1#64 &&& Size.b.mask) with hM2
    have fc : uc.rip = pcAt e.link 319 ∧ uc.ms = none ∧ uc.flags.df = false ∧ uc.mem = M2 ∧
        uc.regs = ua.regs := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        ev_path [huc, hub, fa.2.1, fa.2.2.1, fa.2.2.2.1, fa.2.2.2.2.2.2.2.2.1]
      all_goals rfl
    have r0 := h.rR
    have fr := h.writable_not_frame wr
    rw [nv_toNat (by omega)] at fr
    have hbc : Base e m a uc := ⟨fc.2.1, fc.2.2.1, by rw [fc.2.2.2.2]; exact hba.rsp,
      by rw [fc.2.2.2.2]; exact hba.rbx, by rw [fc.2.2.2.2]; exact hba.r12, by rw [fc.2.2.2.2]; exact hba.r13,
      by rw [fc.2.2.2.1]; exact h.memOK_byte M1ok _ (by omega) wr _,
      by rw [fc.2.2.2.1, hM2, u64_byte _ _ _ (by omega) (by omega) (by omega)]; exact kindM1,
      by rw [fc.2.2.2.1, hM2, u64_byte _ _ _ (by omega) (by omega) (by omega)]; exact savedM1⟩
    have pE := h.jmp_base hbc 319 0x26b 5 l_319 943 (by decide) (by rw [ev_offset]; decide) fc.1
    have before := (pj.append qA).append pj2
    refine ⟨_, _, _, before.append (qB.append pE), ?_, ?_, ⟨hbc.rip _, rfl, ?_⟩, by simp⟩
    · simp only [List.map_append, codeA, codeB, delimZeroCode, hw, if_true]
      all_goals rfl
    · erw [before.access_append, beforeAccess, qB.access_append, codeB]
      simp only [delimZeroAccess, hw, if_true]
      ev_path [observe, accessList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        hub, fa.2.2.2.2.2.2.2.2.1, accessOf_jmp]
    · rw [hP]
      show Out m a uc.mem _
      rw [fc.2.2.2.1, hM2]
      exact h.out_byte hw (h.out_store o (by omega) Dl.out.2 _ hw) (by rw [ba_push_size]; omega) o.size (by rw [ba_push_size]; omega) _
        (Or.inr ⟨by rw [ba_push_size], rfl⟩) (fun i hi hi' _ => ba_push_lt o 1 i hi' hi)
        (by rw [ba_push_eq]; rfl) cur1
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = true := by
      simp only [decide_eq_true_eq]
      have : ctxWrite m a.ctx = 0 := by by_contra c0; exact hw (h.writes_iff.mpr c0)
      rw [this]
    rw [hz, if_pos rfl] at pj2
    refine ⟨_, _, _, ((pj.append qA).append pj2), ?_, ?_, ⟨hba.rip _, rfl, ?_⟩, by simp⟩
    · simp only [List.map_append, codeA, delimZeroCode, if_neg hw]
      all_goals rfl
    · simpa only [delimZeroAccess, if_neg hw, List.append_nil] using beforeAccess
    · rw [hP]
      exact ⟨by show u64At ua.mem.read _ = _; rw [fa.2.2.2.1]; exact cur1, fun c0 => absurd c0 hw⟩

theorem delim_zero {u : Cpu} {o : ByteArray} {c : Nat} (hW : W0 m a = markDelimiter o c) (hc : c % 8 = 0)
    (Dl : AtDelim e m a u o c) : ∃ tr t n, Piece e m a u t tr n ∧ Done e m a t (W0 m a) ∧ n ≤ 7 := by
  obtain ⟨tr, t, n, run, _, _, done, bound⟩ := h.delim_zero_observed hW hc Dl
  exact ⟨tr, t, n, run, done, bound⟩

end Setup

end Ssz.X86_64.ssz_encode_value
