import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsBodyCall

/-! The variable child return preserves the field-body invariant or finishes decoding. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

theorem field_body_error_suffix {e : Env} {m : Bytes} {a : Args} {u : Cpu}
    (h : Setup e m a) (C : Core e m a u) (pc : u.rip = pcOf dv e.link 1327) (nz : u.regs.get .rax ≠ 0) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 2131 ∧ v.regs = u.regs ∧
      v.mem = u.mem ∧ t.map Prod.snd = [i1327, i1330] := by
  obtain ⟨t, w, P, C', ip, R, M, flag⟩ := h.pf_testC C i1327_l pc
  have taken : Cc.ne.eval w.flags = true := by rw [flag, Bool.not_eq_true']; exact decide_eq_false nz
  obtain ⟨q, v, Q, C'', M', R', ip'⟩ :=
    h.pa_jcc_taken C' i1330_l ip 2131 (by decide) (by rw [offset_eq]; rfl) taken
  have I := PF.mapped_piece P C pc i1327_l
  have J := PF.mapped_piece Q C' ip i1330_l
  exact ⟨_, _, P.append Q, C'', ip', R'.trans R, M'.trans M, by simp [List.map_append, I, J]⟩

inductive FieldBodyReturn (e : Env) (m : Bytes) (a : Args) (z : Cpu) (v : Nat) (p s r : DState)
    (f0 : TypeField) (rest : List TypeField) (q : Nat) (saved : Val) : Prop where
  | done : q + 1 = (f0 :: rest).length → Core e m a z → z.rip = pcOf dv e.link 1994 → CurAt e m a z r →
      FieldBodyReturn e m a z v p s r f0 rest q saved
  | next {V : Nat → Val} {j : Nat} : q + 1 ≠ (f0 :: rest).length → saved = nv (fa m a j) →
      P491 e m a z V v p s f0 rest j (q + 1) r → FieldBodyReturn e m a z v p s r f0 rest q saved

def fieldBodyReturnCode (last : Prop) [Decidable last] : List Instr :=
  [i1327, i1330, i1336, i1341, i1346, i1349] ++ (if last then [i1355] else [])

set_option maxHeartbeats 7000000 in
theorem field_body_ok_suffix {e : Env} {m : Bytes} {a : Args} {u w call ret : Cpu}
    {V W : Nat → Val} {v i bq stop : Nat} {stf st1 st' r : DState} {f0 f : TypeField} {rest : List TypeField}
    (h : Setup e m a) (P : P491 e m a u V v stf st1 f0 rest i bq st')
    (C : FieldsChildReady e m a call w W v stf st1 st' f0 f rest i bq stop)
    (AC : AfterCall e m a call ret 1322 f.node ⟨v + f.memOffset, v, formPlace⟩
      (stop - u32At m (stf.pos + f.sszOffset)) st')
    (hkid : kid m a f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - u32At m (stf.pos + f.sszOffset)) st' = .ok r)
    (hrax : ret.regs.get .rax = 0) (curf : CurAt e m a ret r) :
    ∃ t z n, DPiece e m a ret z t n ∧ FieldBodyReturn e m a z v stf st1 r f0 rest bq (w.regs.get .r8) ∧
      t.map Prod.snd = fieldBodyReturnCode (bq + 1 = (f0 :: rest).length) ∧
      accessList (observe ret (t.map Prod.snd)) = [⟨false, SP e + 0x50#64, 8⟩, ⟨true, SP e + 0x48#64, 8⟩] := by
  have f14 : ret.regs.get .r14 = nv v := (AC.regs .r14 (by simp [calleeSaved])).trans C.base
  have fbp : ret.regs.get .rbp = nv (scope m a) := (AC.regs .rbp (by simp [calleeSaved])).trans C.scope
  have Fa := h.pf_after C.fs AC curf
  obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op Fa (j := 1327) i1327_l AC.rip rfl rfl
    (PF.safe_nil (accessOf_binRegReg ret 3 .test .q .rax .rax)) (testRR_step ret AC.core.fr.live .rax 3) (fun _ _ => rfl)
  have hold5 : Cc.ne.eval s5.flags = false := by
    rw [fl5, ssz_get_generalized_index.ne_logic, hrax]; rfl
  obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_jf F5 (j := 1330) i1330_l rp5 hold5
  obtain ⟨tr7, s7, p7, F7, rp7, x7, o7, fl7, mm7⟩ := h.pf_ldL F6 (j := 1336) (len := 5) (d := 0x50) (by decide)
    (dst := .rax) (by decide) i1336_l rp6
  obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_stR h.regionOffStack F7 (j := 1341) (len := 5) (d := 0x48) (by decide)
    i1341_l rp7
  obtain ⟨tr9, s9, p9, F9, rp9, rg9, fl9, mm9⟩ := h.pf_op F8 (j := 1346) i1346_l rp8 rfl rfl
    (PF.safe_nil (accessOf_binRegReg s8 3 .test .q .rax .rax)) (testRR_step s8 F8.core.fr.live .rax 3)
    (fun _ _ => rfl)
  have hr8 : s8.regs.get .rax = w.regs.get .r8 := by
    rw [rg8, x7, C.nextLocal]
  have hne9 : Cc.ne.eval s9.flags = !decide (w.regs.get .r8 = 0) := by
    rw [fl9, ssz_get_generalized_index.ne_logic, hr8]
  have bs' : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take (bq + 1)) st1 = .ok r := by
    rw [C.prefixWalk, hkid]
  have rr : ∀ g, g ≠ .rax → s9.regs.get g = ret.regs.get g := fun g hg => by
    rw [rg9, rg8, o7 g hg, rg6, rg5]
  have I5 := PF.mapped_piece p5 Fa.core AC.rip i1327_l
  have A5 : accessList (observe ret (tr5.map Prod.snd)) = [] := by simp [I5, observe, accessList, accessOf_binRegReg]
  have I6 := PF.mapped_piece p6 F5.core rp5 i1330_l
  have A6 : accessList (observe s5 (tr6.map Prod.snd)) = [] := by simp [I6, observe, accessList, accessOf_jcc]
  have I7 := PF.mapped_piece p7 F6.core rp6 i1336_l
  have A7 : accessList (observe s6 (tr7.map Prod.snd)) = [⟨false, SP e + 0x50#64, 8⟩] := by simp [I7, observe, accessList, accessOf_load, F6.core.fr.rsp]
  have I8 := PF.mapped_piece p8 F7.core rp7 i1341_l
  have A8 : accessList (observe s7 (tr8.map Prod.snd)) = [⟨true, SP e + 0x48#64, 8⟩] := by simp [I8, observe, accessList, accessOf_store, F7.core.fr.rsp]
  have I9 := PF.mapped_piece p9 F8.core rp8 i1346_l
  have A9 : accessList (observe s8 (tr9.map Prod.snd)) = [] := by simp [I9, observe, accessList, accessOf_binRegReg]
  have Q6 := p5.append p6
  have O6 := piece_access_append p5 p6 A5 A6
  have Q7 := Q6.append p7
  have O7 := piece_access_append Q6 p7 O6 A7
  have Q8 := Q7.append p8
  have O8 := piece_access_append Q7 p8 O7 A8
  have Q9 := Q8.append p9
  have O9 := piece_access_append Q8 p9 O8 A9

  by_cases hl : bq + 1 = (f0 :: rest).length
  · have hz0 : w.regs.get .r8 = 0 := C.last.mpr hl
    have hold9 : Cc.ne.eval s9.flags = false := by rw [hne9, hz0]; rfl
    obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_jf F9 (j := 1349) i1349_l rp9 hold9
    obtain ⟨tr11, s11, p11, F11, rp11, rg11, fl11, mm11⟩ := h.pf_jm F10 (j := 1355) (T := 1994) i1355_l (by decide)
      (by rw [offset_eq]; rfl) rp10
    have I10 := PF.mapped_piece p10 F9.core rp9 i1349_l
    have I11 := PF.mapped_piece p11 F10.core rp10 i1355_l
    have A10 : accessList (observe s9 (tr10.map Prod.snd)) = [] := by simp [I10, observe, accessList, accessOf_jcc]
    have A11 : accessList (observe s10 (tr11.map Prod.snd)) = [] := by simp [I11, observe, accessList, accessOf_jmp]
    refine ⟨_, _, _, (Q9.append p10).append p11, .done hl F11.core rp11 F11.cur, ?_, ?_⟩
    · simp only [Q9, Q8, Q7, Q6, fieldBodyReturnCode, if_pos hl, List.map_append, I5, I6, I7, I8, I9, I10, I11,
        List.cons_append, List.nil_append]
    · simpa only [List.cons_append, List.nil_append, List.append_nil] using
        piece_access_append (Q9.append p10) p11 (piece_access_append Q9 p10 O9 A10) A11
  · have hnz : ¬w.regs.get .r8 = 0 := fun h0 => hl (C.last.mp h0)
    have hold9 : Cc.ne.eval s9.flags = true := by rw [hne9, decide_eq_false hnz]; rfl
    obtain ⟨j, hj, hij, hvj, hfj, r8j⟩ := C.next hl
    obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_jt F9 (j := 1349) (T := 1200) i1349_l (by decide)
      (by rw [offset_eq]; rfl) rp9 hold9
    have I10 := PF.mapped_piece p10 F9.core rp9 i1349_l
    have A10 : accessList (observe s9 (tr10.map Prod.snd)) = [] := by simp [I10, observe, accessList, accessOf_jcc]
    refine ⟨_, _, _, Q9.append p10, .next hl r8j ⟨F10, rp10, P.hF, P.pass, P.hfl, P.hfirst, P.hchk,
      posF_next P.hP hj hij hvj hfj, bs', P.hoff, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [rg10, rr .r14 (by decide), f14]
    · rw [rg10, rr .rbp (by decide), fbp]
    · simp only [upd_same]; rw [x7, C.nextLocal]; exact r8j
    · simp [upd, C.posLocal]
    · simp [upd, C.endLocal]
    · simp only [Q9, Q8, Q7, Q6, fieldBodyReturnCode, if_neg hl, List.map_append, I5, I6, I7, I8, I9, I10,
        List.cons_append, List.nil_append, List.append_nil]
    · simpa only [List.cons_append, List.nil_append, List.append_nil] using piece_access_append Q9 p10 O9 A10

end Ssz.X86_64.ssz_decode_value.DecodePub
