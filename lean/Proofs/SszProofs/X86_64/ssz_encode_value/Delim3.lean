import SszProofs.X86_64.ssz_encode_value.Delim2

/-! The `BitList` delimiter, case `count mod 8 ≠ 0` (offsets 0x13c to 0x151): in write mode
bit `count mod 8` of the last byte is set; then the whole `BitList` path. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody InSpan PartAt partBody)
open Crypto.ARM64.Imported (DataAccess)

theorem l_329 : listed ev 329 [i329] = true := by decide +kernel
theorem l_345 : listed ev 345 [i345] = true := by decide +kernel
theorem l_p324 : pathListed [(324, i324)] = true := by decide +kernel
theorem l_p335 : pathListed [(335, i335)] = true := by decide +kernel
theorem l_p340 : pathListed [(340, i340)] = true := by decide +kernel
theorem l_p342 : pathListed [(342, i342)] = true := by decide +kernel

theorem orb' (x : Val) (k : Nat) (hk : k < 8) :
    BitVec.setWidth 8 (((x ||| nv (2 ^ k) &&& Size.b.mask) &&& Size.b.mask) >>> (8 * 0)) =
      (BitVec.setWidth 8 (x >>> (8 * 0)) ||| (UInt8.ofNat 1 <<< UInt8.ofNat k).toBitVec) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hm : (Size.b.mask : Val) = 255#64 := rfl
  simp only [hm, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
  interval_cases k <;> interval_cases i <;> simp (config := {decide := true}) [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
  all_goals first | (cases BitVec.getLsbD x 0 <;> decide) | (cases BitVec.getLsbD x 1 <;> decide) |
    (cases BitVec.getLsbD x 2 <;> decide) | (cases BitVec.getLsbD x 3 <;> decide) |
    (cases BitVec.getLsbD x 4 <;> decide) | (cases BitVec.getLsbD x 5 <;> decide) |
    (cases BitVec.getLsbD x 6 <;> decide) | (cases BitVec.getLsbD x 7 <;> decide)

theorem nv_m1 (x : Nat) (hx : 1 ≤ x) (hx' : x < 2 ^ 64) : nv (x + 18446744073709551615) = nv (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem byte_read (M : Mem) (P : Val) : BitVec.setWidth 8 (M.readSize .b P >>> (8 * 0)) = M.read P := by
  simp only [Mem.readSize, Size.bytes]
  have := readN_byte M P 1 0 (by omega) (by omega)
  simpa using this

/-- Delimiter instructions for a partial final byte. -/
def delimBitCode (write : Bool) : List Instr :=
  [i295, i324, i329] ++ if write then [i335, i340, i342, i345] else []

/-- Mode read and the optional read and write of the final byte. -/
def delimBitAccess (a : Args) (endOut : Nat) (write : Bool) : List DataAccess :=
  [⟨false, nv (a.ctx + 16), 8⟩] ++ if write then
    [⟨false, nv (endOut + 18446744073709551615), 1⟩, ⟨true, nv (endOut + 18446744073709551615), 1⟩] else []

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem delim_bit_observed {u : Cpu} {o : ByteArray} {c : Nat} (hW : W0 m a = markDelimiter o c) (hc : c % 8 ≠ 0)
    (hos : 1 ≤ o.size) (Dl : AtDelim e m a u o c) :
    ∃ tr t n, Piece e m a u t tr n ∧
      tr.map Prod.snd = delimBitCode (writes m a) ∧
      accessList (observe u (tr.map Prod.snd)) = delimBitAccess a (out m a + o.size) (writes m a) ∧ Done e m a t (W0 m a) ∧ n ≤ 7 := by
  have hb := Dl.base
  have dsp := h.depth_sub 136 (by decide)
  have room := h.outRoom
  have cf := h.cursorFits
  have hS : W0 m a = o.set! (o.size - 1) (o[o.size - 1]! ||| ((1 : UInt8) <<< UInt8.ofNat (c % 8))) := by
    rw [hW]; unfold markDelimiter; rw [if_neg hc]
  have sz : (W0 m a).size = o.size := by rw [hS, ba_set_size]
  have le := h.len_eq
  have k8 : c % 8 < 8 := Nat.mod_lt _ (by decide)
  have pj := h.jcc_base hb 295 .ne 0x1b 2 l_295 324 (by decide) (by rw [ev_offset]; decide) Dl.rip
  have bz : (nv (c % 8) == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h0; exact hc ((nv_eq_iff (by omega) (by decide)).mp h0)
  rw [Dl.fl, bz] at pj
  simp only [Bool.not_false, if_pos] at pj
  set u1 := {u with rip := pcAt e.link 324} with hu1
  have W16 := h.ctx_load hb.mem 16 (by decide)
  have pA : PathOk e m a [(324, i324)] u1 := by
    ev_path [hu1, hb.live, hb.rsp, hb.rbx, dsp, SP, h.text_of hb.mem]
    exact h.ctx_safe 16 (by decide)
  obtain ⟨trA, qA, codeA⟩ := path_piece_instrs _ u1 l_p324 pA
  set ua := runPath [(324, i324)] u1 with hua
  have fa : ua.rip = pcAt e.link 329 ∧ ua.ms = none ∧ ua.flags.df = false ∧ ua.mem = u.mem ∧ ua.regs = u.regs ∧
      Cc.e.eval ua.flags = decide (nv (ctxWrite m a.ctx) = 0#64) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hu1, hb.live, hb.df, df_sub, hb.rbx, W16, ssz_get_generalized_index.e_sub]
    all_goals rfl
  have hba := base_same hb fa.2.1 fa.2.2.1 fa.2.2.2.2.1 fa.2.2.2.1
  have pj2 := h.jcc_base hba 329 .e 0x260 6 l_329 943 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.2.2.2.2] at pj2
  have cur0 : u64At u.mem.read a.cursor = out m a + (W0 m a).size := by rw [Dl.out.1, sz]
  have accessA : accessList (observe u1 (trA.map Prod.snd)) = [⟨false, nv (a.ctx + 16), 8⟩] := by
    rw [codeA]
    ev_path [observe, accessList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, hu1, hb.rbx]
  have first : accessList (observe u (([(u.rip, (⟨.jcc .ne 27, 2⟩ : Instr))] ++ trA).map Prod.snd)) = [⟨false, nv (a.ctx + 16), 8⟩] := by
    rw [pj.access_append (right := trA), accessA]
    rfl
  have beforeAccess : accessList (observe u ((([(u.rip, (⟨.jcc .ne 27, 2⟩ : Instr))] ++ trA) ++ [(ua.rip, (⟨.jcc .e 608, 6⟩ : Instr))]).map Prod.snd)) =
      [⟨false, nv (a.ctx + 16), 8⟩] := by
    rw [(pj.append qA).access_append, first]
    rfl
  by_cases hw : writes m a = true
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = false := by
      simp only [decide_eq_false_iff_not]
      intro c0; exact (h.writes_iff.mp hw) ((nv_eq_iff (u64_lt _ _) (by decide)).mp c0)
    rw [hz] at pj2
    simp only [Bool.false_eq_true, if_false] at pj2
    set ub := {ua with rip := pcAt e.link (329 + 6)} with hub
    have pB : PathOk e m a [(335, i335)] ub := by
      ev_path [hub, fa.2.1, fa.2.2.2.2.1, hb.rsp, dsp, SP, h.text_of hba.mem]
    obtain ⟨trB, qB, codeB⟩ := path_piece_instrs _ ub l_p335 pB
    set uc := runPath [(335, i335)] ub with huc
    have fc : uc.rip = pcAt e.link 340 ∧ uc.ms = none ∧ uc.flags = ua.flags ∧ uc.mem = u.mem ∧
        uc.regs = u.regs.set .rax (1#64 &&& Size.d.mask &&& Size.d.mask) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ev_path [huc, hub, fa.2.1, fa.2.2.2.1, fa.2.2.2.2.1]
    have pC : PathOk e m a [(340, i340)] uc := by
      ev_path [fc.1, fc.2.1, fc.2.2.2.1, fc.2.2.2.2, hb.rsp, dsp, SP, h.text_of hb.mem]
    obtain ⟨trC, qC, codeC⟩ := path_piece_instrs _ uc l_p340 pC
    set ud := runPath [(340, i340)] uc with hud
    have rd := shlD_regs uc fc.2.1
    have rr := shlD_rest uc fc.2.1
    have ed : ud = X86.step i340 uc := rfl
    have rax_d : ud.regs.get .rax = nv (2 ^ (c % 8)) := by
      rw [ed, rd, Regs.get_set_same]
      simp only [shlV, fc.2.2.2.2, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ GPR.rcx by decide), Dl.rcx,
        clc _ k8]
      exact shv _ k8
    have hos' : 1 ≤ out m a + o.size := by omega
    have wr := h.out_writable hw (o.size - 1) (by omega)
    have r0 := h.rR
    have fr := h.writable_not_frame wr
    rw [nv_toNat (by omega)] at fr
    have fdl : ud.rip = pcAt e.link 342 ∧ ud.ms = none ∧ ud.mem = u.mem ∧ ud.flags.df = false ∧
        ud.regs.get .rdi = nv (out m a + o.size) ∧ ud.regs.get .rsp = u.regs.get .rsp ∧
        ud.regs.get .rbx = u.regs.get .rbx ∧ ud.regs.get .r12 = u.regs.get .r12 ∧ ud.regs.get .r13 = u.regs.get .r13 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ed, rr.1, fc.1, pc_next]
      · rw [ed]; exact rr.2.2.1
      · rw [ed, rr.2.1, fc.2.2.2.1]
      · rw [ed, rr.2.2.2, fc.2.2.1, fa.2.2.1]
      all_goals rw [ed, rd]; simp [fc.2.2.2.2, Dl.rdi]
    have mP : nv (out m a + o.size + 18446744073709551615) = nv (out m a + (o.size - 1)) := by
      rw [show out m a + (o.size - 1) = out m a + o.size - 1 by omega]
      exact nv_m1 _ hos' (by omega)
    have pD : PathOk e m a [(342, i342)] ud := by
      ev_path [fdl.1, fdl.2.1, fdl.2.2.1, fdl.2.2.2.2.1, fdl.2.2.2.2.2.1, hb.rsp, dsp, SP, h.text_of hb.mem, Acc.orMRb]
      rw [mP]
      exact safeAcc_append (h.safe_rw _ 1 (by omega) (fun j hj => by rw [show j = 0 by omega, Nat.add_zero]; exact wr))
        (h.safe_write _ 1 (by omega) (fun j hj => by rw [show j = 0 by omega, Nat.add_zero]; exact wr))
    obtain ⟨trD, qD, codeD⟩ := path_piece_instrs _ ud l_p342 pD
    set ue := runPath [(342, i342)] ud with hue
    set V := (u.mem.readSize .b (nv (out m a + (o.size - 1))) ||| nv (2 ^ (c % 8)) &&& Size.b.mask) &&& Size.b.mask
      with hV
    have fe : ue.rip = pcAt e.link 345 ∧ ue.ms = none ∧ ue.flags.df = false ∧
        ue.mem = u.mem.writeSize .b (nv (out m a + (o.size - 1))) V ∧
        ue.regs.get .rsp = u.regs.get .rsp ∧ ue.regs.get .rbx = u.regs.get .rbx ∧
        ue.regs.get .r12 = u.regs.get .r12 ∧ ue.regs.get .r13 = u.regs.get .r13 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        ev_path [hue, fdl.1, fdl.2.1, fdl.2.2.1, fdl.2.2.2.1, fdl.2.2.2.2.1, fdl.2.2.2.2.2.1, fdl.2.2.2.2.2.2.1,
          fdl.2.2.2.2.2.2.2.1, fdl.2.2.2.2.2.2.2.2, df_logic, mP, rax_d]
      all_goals rfl
    have hbe : Base e m a ue := ⟨fe.2.1, fe.2.2.1, by rw [fe.2.2.2.2.1]; exact hb.rsp,
      by rw [fe.2.2.2.2.2.1]; exact hb.rbx, by rw [fe.2.2.2.2.2.2.1]; exact hb.r12,
      by rw [fe.2.2.2.2.2.2.2]; exact hb.r13,
      by rw [fe.2.2.2.1]; exact h.memOK_byte hb.mem _ (by omega) wr _,
      by rw [fe.2.2.2.1, u64_byte _ _ _ (by omega) (by omega) (by omega)]; exact hb.kind,
      by rw [fe.2.2.2.1, u64_byte _ _ _ (by omega) (by omega) (by omega)]; exact hb.saved⟩
    have pE := h.jmp_base hbe 345 0x251 5 l_345 943 (by decide) (by rw [ev_offset]; decide) fe.1
    have before := (pj.append qA).append pj2
    have shift := qB.append qC
    have noMemory : accessList (observe ub ((trB ++ trC).map Prod.snd)) = [] := by
      rw [List.map_append, codeB, codeC]; rfl
    refine ⟨_, _, _, before.append (shift.append (qD.append pE)), ?_, ?_, ⟨hbe.rip _, rfl, ?_⟩, by simp⟩
    · simp only [List.map_append, codeA, codeB, codeC, codeD, delimBitCode, hw, if_true]
      all_goals rfl
    · rw [before.access_append, beforeAccess, shift.access_append, noMemory, qD.access_append, codeD]
      simp only [delimBitAccess, hw, if_true, List.nil_append]
      ev_path [observe, accessList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        fdl.2.2.2.2.1, Acc.orMRb, accessOf_jmp]
      rfl
    show Out m a ue.mem _
    rw [fe.2.2.2.1, hS]
    have hlt : o.size - 1 < o.size := by omega
    have rd0 := Dl.out.2 hw ⟨o.size - 1, hlt⟩
    unfold byteAt at rd0
    have g : o[o.size - 1]! = o[o.size - 1]'hlt := getElem!_pos o _ hlt
    refine h.out_byte hw (Dl.out.2 hw) (by rw [ba_set_size]; omega) (o.size - 1) (by rw [ba_set_size]; exact hlt) V
      (Or.inl (ba_set_size _ _ _).symm) (fun i hi hi' ne => by
        rw [ba_set_get _ _ _ _ hlt hi', if_neg (Ne.symm ne)]) ?_ (by rw [ba_set_size]; exact Dl.out.1)
    rw [hV, orb' _ _ k8, byte_read, ba_set_get _ _ _ _ hlt hlt, if_pos rfl, g]
    have rr0 : u.mem.read (nv (out m a + (o.size - 1))) = (o[o.size - 1]'hlt).toBitVec := by
      have := congrArg UInt8.toBitVec rd0
      exact this
    rw [rr0]
    rfl
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = true := by
      simp only [decide_eq_true_eq]
      have : ctxWrite m a.ctx = 0 := by by_contra c0; exact hw (h.writes_iff.mpr c0)
      rw [this]
    rw [hz, if_pos rfl] at pj2
    refine ⟨_, _, _, ((pj.append qA).append pj2), ?_, ?_, ⟨hba.rip _, rfl, ?_⟩, by simp⟩
    · simp only [List.map_append, codeA, delimBitCode, if_neg hw]
      all_goals rfl
    · simpa only [delimBitAccess, if_neg hw, List.append_nil] using beforeAccess
    · exact ⟨by show u64At ua.mem.read _ = _; rw [fa.2.2.2.1]; exact cur0, fun c0 => absurd c0 hw⟩

theorem delim_bit {u : Cpu} {o : ByteArray} {c : Nat} (hW : W0 m a = markDelimiter o c) (hc : c % 8 ≠ 0)
    (hos : 1 ≤ o.size) (Dl : AtDelim e m a u o c) :
    ∃ tr t n, Piece e m a u t tr n ∧ Done e m a t (W0 m a) ∧ n ≤ 7 := by
  obtain ⟨tr, t, n, run, _, _, done, bound⟩ := h.delim_bit_observed hW hc hos Dl
  exact ⟨tr, t, n, run, done, bound⟩

end Setup

end Ssz.X86_64.ssz_encode_value
