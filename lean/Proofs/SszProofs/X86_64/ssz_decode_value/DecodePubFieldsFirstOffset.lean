import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsDecision
import SszProofs.X86_64.ssz_decode_value.PathF12

/-! The first variable field checks that its encoded offset equals the fixed span. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

inductive FieldsFirstGate (e : Env) (m : Bytes) (a : Args) (u : Cpu)
    (v : Nat) (p s : DState) (i : Nat) (f : TypeField) : Prop where
  | bad {V : Nat → Val} : u32At m (p.pos + f.sszOffset) ≠ s.pos - p.pos → FSt e m a u V s →
      u.rip = pcOf dv e.link 2098 → walk m a = .error Ssz.Status.FIRST_OFFSET →
      FieldsFirstGate e m a u v p s i f
  | good {V : Nat → Val} : u32At m (p.pos + f.sszOffset) = s.pos - p.pos →
      P47 e m a u V v p s f (((fsl m a).drop (i + 1)).filter fieldVariable) i i 0 →
      FieldsFirstGate e m a u v p s i f

def fields_first_gate_code (m : Bytes) (p s : DState) (f : TypeField) : List Instr :=
  [i1072, i1076, i1081, i1083, i1086] ++ (if u32At m (p.pos + f.sszOffset) = s.pos - p.pos then [i1092] else [])

def fields_first_gate_access (e : Env) (m : Bytes) (a : Args) (p s : DState) (i : Nat) (f : TypeField) :
    List Crypto.ARM64.Imported.DataAccess :=
  [⟨false, nv (fa m a i) + 0x10#64, 8⟩, ⟨false, SP e + 0x58#64, 8⟩, ⟨false, nv (p.pos + f.sszOffset) + 0#64, 4⟩] ++
    (if u32At m (p.pos + f.sszOffset) = s.pos - p.pos then [⟨true, SP e + 0x48#64, 8⟩] else [])

set_option maxHeartbeats 4500000 in
theorem fields_first_gate_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {V : Nat → Val}
    {v : Nat} {stf st1 : DState} {i0 : Nat} {f : TypeField}
    (h : Setup e m a) (hk : (nd m a).kind = kindContainer)
    (P : P46 e m a u V v stf st1 i0) (hf : (fsl m a)[i0]'P.hi = f) :
    ∃ t z n, DPiece e m a u z t n ∧ FieldsFirstGate e m a z v stf st1 i0 f ∧
      t.map Prod.snd = fields_first_gate_code m stf st1 f ∧ accessList (observe u (t.map Prod.snd)) =
        fields_first_gate_access e m a stf st1 i0 f := by
  have he := h.entry
  have hi0 := P.hi
  have hi2 : i0 < (nd m a).length := by rw [← PF.fsl_len]; exact hi0
  have hread : st1.pos - stf.pos < 2 ^ 64 := by have := PF.end_le he; have := P.pe; omega
  have hsog : (fsl m a)[i0] = fieldAt m (fa m a i0) := PF.fsl_get hi0
  have hoff := PF.offFit he hk P.hF P.pos P.pe
  have hfl0 := PF.filter_first hi0 P.hv P.hb
  have hP00 := posF_first (fs := fsl m a) hfl0 hi0 P.hv P.hb
  have hoffi0 := hoff i0 hi0 P.hv
  rw [hf] at hsog hfl0 hP00 hoffi0
  have hso : f.sszOffset = u64At m (fa m a i0 + 16) := by rw [hsog]; rfl
  -- 1072: rdx := [rcx + 0x10]
  have w1 := h.pf_recWord P.fs.cur hk hi2 16 (by omega)
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op P.fs (j := 1072) i1072_l P.rip rfl rfl
    (h.pf_safe_of (accessOf_load u 4 .rdx .rcx 0x10#64)
      (fun k hk => Or.inr (by rw [P.rcx, PF.nv_addl]; exact w1.2 k hk)))
    (movLoad_step u P.fs.core.fr.live .rdx .rcx 0x10#64 4) (rk (R := u.regs) (by decide))
  have x1 : s1.regs.get .rdx = nv f.sszOffset := by
    rw [rg1, Regs.get_set_same, P.rcx, PF.nv_addl, w1.1, hso]
  -- 1076: rdx += [SP + 0x58]
  have ha2 := h.pf_addr F1.core 0x58
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := 1076) i1076_l rp1 rfl rfl
    (h.pf_safe_of (accessOf_addRMd s1 5 .rdx .rsp 0x58#64)
      (fun k hk => by rw [ha2]; exact h.pf_safeLoc F1.core 0x58 (by omega) false k hk))
    (addRMd_step s1 F1.core.fr.live .rdx .rsp 0x58#64 5) (rk (R := s1.regs) (by decide))
  have x2 : s2.regs.get .rdx = nv (stf.pos + f.sszOffset) := by
    rw [rg2, Regs.get_set_same, x1, ha2, F1.loc 0x58 (by decide), P.l58, ← BitVec.ofNat_add, Nat.add_comm]
  -- 1081: edx := [rdx]
  have w3 := h.pf_enc32 F2.cur hoffi0
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 1081) i1081_l rp2 rfl rfl
    (h.pf_safe_of (accessOf_loadD s2 2 .rdx .rdx 0x0#64)
      (fun k hk => Or.inr (by rw [x2, BitVec.add_zero]; exact w3.2 k hk)))
    (movLoadD_step s2 F2.core.fr.live .rdx .rdx 0x0#64 2) (rk (R := s2.regs) (by decide))
  have x3 : s3.regs.get .rdx = nv (u32At m (stf.pos + f.sszOffset)) := by
    rw [rg3, Regs.get_set_same, x2, BitVec.add_zero, w3.1]
    exact PF.and_mask32 _ (PF.u32_lt _ _)
  have y3 : s3.regs.get .rax = nv (st1.pos - stf.pos) := by
    rw [rg3, rk_other (by decide), rg2, rk_other (by decide), rg1, rk_other (by decide)]; exact P.rax
  -- 1083: cmp rdx, rax
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 1083) i1083_l rp3 rfl rfl
    (PF.safe_nil (accessOf_binRegReg s3 3 .cmp .q .rdx .rax)) (cmpRegReg_step s3 F3.core.fr.live .rdx .rax 3)
    (fun _ _ => rfl)
  have hdd : decide (nv (u32At m (stf.pos + f.sszOffset)) = nv (st1.pos - stf.pos)) =
      decide (u32At m (stf.pos + f.sszOffset) = st1.pos - stf.pos) :=
    decide_eq_decide.mpr (nv_eq_lit (by have := PF.u32_lt m (stf.pos + f.sszOffset); omega) hread)
  have hne : Cc.ne.eval s4.flags = !decide (u32At m (stf.pos + f.sszOffset) = st1.pos - stf.pos) := by
    rw [fl4, ssz_value_level.ne_sub, x3, y3, hdd]
  have I1 := PF.mapped_piece p1 P.fs.core P.rip i1072_l
  have I2 := PF.mapped_piece p2 F1.core rp1 i1076_l
  have I3 := PF.mapped_piece p3 F2.core rp2 i1081_l
  have I4 := PF.mapped_piece p4 F3.core rp3 i1083_l
  have A1 : accessList (observe u (tr1.map Prod.snd)) = [⟨false, nv (fa m a i0) + 0x10#64, 8⟩] := by
    simp [I1, observe, accessList, accessOf_load, P.rcx]
  have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [⟨false, SP e + 0x58#64, 8⟩] := by
    simp [I2, observe, accessList, accessOf_addRMd, F1.core.fr.rsp]
  have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [⟨false, nv (stf.pos + f.sszOffset) + 0#64, 4⟩] := by
    simp [I3, observe, accessList, accessOf_loadD, x2]
  have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [] := by
    simp [I4, observe, accessList, accessOf_binRegReg]
  have Q2 := p1.append p2
  have Q3 := Q2.append p3
  have Q4 := Q3.append p4
  have O4 := piece_access_append Q3 p4 (piece_access_append Q2 p3 (piece_access_append p1 p2 A1 A2) A3) A4
  by_cases hfo : u32At m (stf.pos + f.sszOffset) = st1.pos - stf.pos
  · have hold : Cc.ne.eval s4.flags = false := by rw [hne, decide_eq_true hfo]; rfl
    obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_jf F4 (j := 1086) i1086_l rp4 hold
    obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_stR h.regionOffStack F5 (j := 1092)
      (len := 5) (d := 0x48) (by decide) i1092_l rp5
    have rr : ∀ g, g ≠ .rdx → s6.regs.get g = u.regs.get g := fun g hg => by
      rw [rg6, rg5, rg4, rg3, rk_other hg, rg2, rk_other hg, rg1, rk_other hg]
    have rcx6 : s5.regs.get .rcx = nv (fa m a i0) := by
      rw [rg5, rg4, rg3, rk_other (by decide), rg2, rk_other (by decide), rg1, rk_other (by decide)]
      exact P.rcx
    have next : P47 e m a s6 (upd V 0x48 (s5.regs.get .rcx)) v stf st1 f (((fsl m a).drop (i0 + 1)).filter fieldVariable) i0 i0 0 := by
      refine ⟨F6, rp6, P.hF, P.pass, hfl0, hfo, hP00, hP00, fun j hj => absurd hj (by omega), hoff, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rr .r14 (by decide)]; exact P.r14
      · rw [rr .rbp (by decide)]; exact P.rbp
      · simp only [upd_same]; exact rcx6
      · simp [upd, P.l58]
      · simp [upd, P.l60]
      · simp [upd, P.l68]
    have I5 := PF.mapped_piece p5 F4.core rp4 i1086_l
    have I6 := PF.mapped_piece p6 F5.core rp5 i1092_l
    have A5 : accessList (observe s4 (tr5.map Prod.snd)) = [] := by simp [I5, observe, accessList, accessOf_jcc]
    have A6 : accessList (observe s5 (tr6.map Prod.snd)) = [⟨true, SP e + 0x48#64, 8⟩] := by
      simp [I6, observe, accessList, accessOf_store, F5.core.fr.rsp]
    refine ⟨_, _, _, (Q4.append p5).append p6, .good hfo next, ?_, ?_⟩
    · simp only [Q4, Q3, Q2, fields_first_gate_code, if_pos hfo, List.map_append, I1, I2, I3, I4, I5, I6,
        List.cons_append, List.nil_append]
    · simpa only [fields_first_gate_access, if_pos hfo, List.append_nil, List.cons_append, List.nil_append] using
        piece_access_append (Q4.append p5) p6 (piece_access_append Q4 p5 O4 A5) A6
  · have hold : Cc.ne.eval s4.flags = true := by rw [hne, decide_eq_false hfo]; rfl
    obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_jt F4 (j := 1086) (T := 2098) i1086_l (by decide)
      (by rw [offset_eq]; rfl) rp4 hold
    have hfd := PF.fields_first (m := m) (a := a) (n := nd m a) (scope := scope m a) P.pass hfl0 hfo
    have hwk : walk m a = .error Ssz.Status.FIRST_OFFSET := by rw [walk_fields P.hF, hfd]; rfl
    have I5 := PF.mapped_piece p5 F4.core rp4 i1086_l
    have A5 : accessList (observe s4 (tr5.map Prod.snd)) = [] := by simp [I5, observe, accessList, accessOf_jcc]
    refine ⟨_, _, _, Q4.append p5, .bad hfo F5 rp5 hwk, ?_, ?_⟩
    · simp only [Q4, Q3, Q2, fields_first_gate_code, if_neg hfo, List.map_append, I1, I2, I3, I4, I5,
        List.cons_append, List.nil_append, List.append_nil]
    · simpa only [fields_first_gate_access, if_neg hfo, List.append_nil, List.cons_append, List.nil_append] using
        piece_access_append Q4 p5 O4 A5

end Ssz.X86_64.ssz_decode_value.DecodePub
