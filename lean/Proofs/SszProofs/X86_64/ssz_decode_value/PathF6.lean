import SszProofs.X86_64.ssz_decode_value.PathF5

/-! Group (f) on x86-64: one variable field of pass 1 (offsets 919 to 1034).

- `Setup.pf_f41_first`: 921 `cmpq $0, 0x60(%rsp)`, 927 `jne 934`, 929 `mov %rcx, 0x60(%rsp)`: the
  first variable field's record is noted in the local 0x60.
- `Setup.pf_iter_var`: from 895 with `k` fields done to 895 with `k + 1` fields done (16 steps at
  most), or the `TRUNCATED` refusal at 946. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt fields_err)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000

theorem PF.end_le {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a) : endAddr m a ≤ 2 ^ 56 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h16, _⟩ := he; exact h16

theorem PF.fvar_iff (f : TypeField) : fieldVariable f = true ↔ f.flags % 2 = 1 := by
  unfold fieldVariable; simp

theorem PF.nv_zero {x : Nat} (hx : x < 2 ^ 64) : (nv x = 0#64) ↔ x = 0 := by
  have := nv_eq_lit (x := x) (k := 0) hx (by decide)
  exact this

/-- Assembled output of the first-pass variable field block. -/
inductive VariableFieldStep (e : Env) (m : Bytes) (a : Args) (u : Cpu) (v : Nat)
    (stf st : DState) (k : Nat) : Prop where
  | short {V : Nat → Val} : endAddr m a < st.pos + 4 → FSt e m a u V st → u.rip = pcOf dv e.link 2035 →
      walk m a = .error Ssz.Status.TRUNCATED → VariableFieldStep e m a u v stf st k
  | next {V : Nat → Val} : ¬endAddr m a < st.pos + 4 → P41 e m a u V v stf (k + 1) {st with pos := st.pos + 4} →
      VariableFieldStep e m a u v stf st k

def variableFieldCode (m : Bytes) (a : Args) (st : DState) (k : Nat) : List Instr :=
  [i895, i900, i905, i911, i919, i921, i927] ++
    (if fv m a k = 0 then [i929] else []) ++ [i934, i938, i942, i946] ++
    (if endAddr m a < st.pos + 4 then [] else [i952, i956, i1028, i1034])

def variableFieldAccess (e : Env) (m : Bytes) (a : Args) (st : DState) (k : Nat) : List DataAccess :=
  [⟨false, SP e + 0x48#64, 8⟩, ⟨false, SP e + 0x68#64, 8⟩,
    ⟨false, nv (fa m a k) + 0x18#64, 8⟩, ⟨false, SP e + 0x60#64, 8⟩] ++
    (if fv m a k = 0 then [⟨true, SP e + 0x60#64, 8⟩] else []) ++
    [⟨false, nv a.cursor + 0#64, 8⟩, ⟨false, nv a.ctx + 0x18#64, 8⟩] ++
    (if endAddr m a < st.pos + 4 then [] else
      [⟨true, nv a.cursor + 0#64, 8⟩, ⟨false, SP e + 0x48#64, 8⟩, ⟨true, SP e + 0x48#64, 8⟩])

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- 921 to 934: the record of the first variable field goes to the local 0x60. -/
theorem pf_f41_first_observed (rs : RegionOffStack e m a) {s : Cpu} {V : Nat → Val} {st : DState} {k : Nat}
    (hs : FSt e m a s V st) (pc : s.rip = pcOf dv e.link 921) (rcx : s.regs.get .rcx = nv (fa m a k))
    (l60 : V 0x60 = nv (fv m a k)) (hfv : fv m a k < 2 ^ 64) (hkl : k < (fsl m a).length)
    (hvar : fieldVariable (fsl m a)[k] = true) :
    ∃ c tr s' V₂, c ≤ 3 ∧ DPiece e m a s s' tr c ∧ FSt e m a s' V₂ st ∧ s'.rip = pcOf dv e.link 934 ∧
      s'.regs = s.regs ∧ V₂ 0x48 = V 0x48 ∧ V₂ 0x58 = V 0x58 ∧ V₂ 0x68 = V 0x68 ∧
      V₂ 0x60 = nv (fv m a (k + 1)) ∧
      tr.map Prod.snd = [i921, i927] ++ (if fv m a k = 0 then [i929] else []) ∧
      accessList (observe s (tr.map Prod.snd)) =
        [⟨false, SP e + 0x60#64, 8⟩] ++ (if fv m a k = 0 then [⟨true, SP e + 0x60#64, 8⟩] else []) := by
  have ha := h.pf_addr hs.core 0x60
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op hs (j := 921) i921_l pc rfl rfl
    (h.pf_safe_of (Ssz.X86_64.ssz_decode_value.accessOf_cmpMI .rsp 0x60#64 0x0#64 6 s)
      (fun k hk => by rw [ha]; exact h.pf_safeLoc hs.core 0x60 (by omega) false k hk))
    (ssz_get_generalized_index.cmpMI_step s hs.core.fr.live .rsp 0x60#64 0x0#64 6) (fun _ _ => rfl)
  have I1 := PF.mapped_piece p1 hs.core pc i921_l
  have A1 : accessList (observe s (tr1.map Prod.snd)) = [⟨false, SP e + 0x60#64, 8⟩] := by
    simp [I1, observe, accessList, Ssz.X86_64.ssz_decode_value.accessOf_cmpMI, hs.core.fr.rsp]
  have hne : Cc.ne.eval s1.flags = !decide (fv m a k = 0) := by
    rw [fl1, ssz_value_level.ne_sub, ha, hs.loc 0x60 (by decide), l60]
    congr 1
    exact decide_eq_decide.mpr (PF.nv_zero hfv)
  have hfs := fv_succ (m := m) (a := a) hkl
  by_cases hz : fv m a k = 0
  · have hold : Cc.ne.eval s1.flags = false := by rw [hne]; simp [hz]
    obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_jf F1 (j := 927) i927_l rp1 hold
    obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_stR rs F2 (j := 929) (len := 5) (d := 0x60) (by decide)
      i929_l rp2
    have hf1 : fv m a (k + 1) = fa m a k := by rw [hfs, if_pos ⟨hz, hvar⟩]
    have I2 := PF.mapped_piece p2 F1.core rp1 i927_l
    have I3 := PF.mapped_piece p3 F2.core rp2 i929_l
    have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [] := by simp [I2, observe, accessList, accessOf_jcc]
    have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [⟨true, SP e + 0x60#64, 8⟩] := by
      simp [I3, observe, accessList, accessOf_store, F2.core.fr.rsp]
    have access := piece_access_append (p1.append p2) p3 (piece_access_append p1 p2 A1 A2) A3
    refine ⟨3, _, s3, _, by omega, ((p1.append p2).append p3), F3, rp3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rg3, rg2, rg1]
    · simp [upd]
    · simp [upd]
    · simp [upd]
    · simp [upd, hf1, rg2, rg1, rcx]
    · change ((tr1 ++ tr2) ++ tr3).map Prod.snd = _
      simp only [List.map_append, I1, I2, I3, if_pos hz, List.cons_append, List.nil_append]
    · simpa only [if_pos hz, List.append_nil] using access
  · have hold : Cc.ne.eval s1.flags = true := by rw [hne]; simp [hz]
    obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_jt F1 (j := 927) (T := 934) i927_l (by decide)
      (by rw [offset_eq]; rfl) rp1 hold
    have I2 := PF.mapped_piece p2 F1.core rp1 i927_l
    have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [] := by simp [I2, observe, accessList, accessOf_jcc]
    refine ⟨2, _, s2, V, by omega, (p1.append p2), F2, rp2, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [rg2, rg1]
    · rw [hfs, if_neg (fun hh => hz hh.1)]; exact l60
    · change (tr1 ++ tr2).map Prod.snd = _
      simp only [List.map_append, I1, I2, if_neg hz, List.cons_append, List.nil_append]
    · simpa only [if_neg hz] using piece_access_append p1 p2 A1 A2

theorem pf_f41_first (rs : RegionOffStack e m a) {s : Cpu} {V : Nat → Val} {st : DState} {k : Nat}
    (hs : FSt e m a s V st) (pc : s.rip = pcOf dv e.link 921) (rcx : s.regs.get .rcx = nv (fa m a k))
    (l60 : V 0x60 = nv (fv m a k)) (hfv : fv m a k < 2 ^ 64) (hkl : k < (fsl m a).length)
    (hvar : fieldVariable (fsl m a)[k] = true) :
    ∃ c tr s' V₂, c ≤ 3 ∧ DPiece e m a s s' tr c ∧ FSt e m a s' V₂ st ∧ s'.rip = pcOf dv e.link 934 ∧
      s'.regs = s.regs ∧ V₂ 0x48 = V 0x48 ∧ V₂ 0x58 = V 0x58 ∧ V₂ 0x68 = V 0x68 ∧
      V₂ 0x60 = nv (fv m a (k + 1)) := by
  obtain ⟨c, tr, u, U, hcount, P, F, ip, regs, a48, a58, a68, a60, _, _⟩ :=
    h.pf_f41_first_observed rs hs pc rcx l60 hfv hkl hvar
  exact ⟨c, tr, u, U, hcount, P, F, ip, regs, a48, a58, a68, a60⟩

set_option maxHeartbeats 8000000 in
/-- A variable field of pass 1. -/
theorem pf_iter_var_observed (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val}
    {v : Nat} {stf st : DState} {k : Nat} (P : P41 e m a u V v stf k st) (hkl : k < (fsl m a).length)
    (hv : fieldVariable (fsl m a)[k] = true) :
    ∃ tr s n, n ≤ 16 ∧ DPiece e m a u s tr n ∧ VariableFieldStep e m a s v stf st k ∧
      tr.map Prod.snd = variableFieldCode m a st k ∧
      accessList (observe u (tr.map Prod.snd)) = variableFieldAccess e m a st k := by
  have he := h.entry
  have hkl2 : k < (nd m a).length := by rw [← PF.fsl_len]; exact hkl
  obtain ⟨fe1, fe2, fe3, fe4⟩ := PF.fend he hk
  have hend := PF.end_le he
  have hEnd : u64At m (a.ctx + 0x18) = endAddr m a := rfl
  have hpe := P.pe
  have hfvl := PF.fv_lt he hk (k := k) (by omega)
  have hfa : fa m a k < 2 ^ 64 := by have := PF.fa_lt_end he hk hkl2; omega
  have fwk : fw (D m a) (fsl m a)[k] = 4 := by
    have hz := (PF.ffacts he hk hkl).2.1
    rw [hv] at hz
    have hz' : (nodeRec (D m a) (fsl m a)[k].node).sszSize = 0 := of_decide_eq_true hz.symm
    rw [PF.fw_eq, if_pos hz']
  -- 895 to 911
  obtain ⟨tr1, s1, p1, F1, rp1, x1, o1, fl1, I1, A1⟩ := h.pf_f41_head_observed hk P hkl
  have hold : Cc.e.eval s1.flags = false := by
    rw [fl1]
    have h1 := (PF.fvar_iff _).mp hv
    rw [decide_eq_false_iff_not]; omega
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_jf F1 (j := 919) i919_l rp1 hold
  -- 921 to 934
  obtain ⟨c3, tr3, s3, V3, hc3, p3, F3, rp3, rg3, a48, a58, a68, a60, I3, A3⟩ := h.pf_f41_first_observed rs F2 rp2
    (by rw [rg2]; exact x1) P.l60 hfvl hkl hv
  have x3 : s3.regs.get .rcx = nv (fa m a k) := by rw [rg3, rg2, x1]
  have o3 : ∀ g, g ≠ .rax → g ≠ .rcx → s3.regs.get g = u.regs.get g := fun g _ hg' => by
    rw [rg3, rg2, o1 g hg']
  -- 934: rax := [r13]
  have w4 := h.pf_r13Word F3.core F3.cur
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 934) i934_l rp3 rfl rfl
    (h.pf_safe_of (accessOf_load s3 4 .rax .r13 0x0#64) (fun k hk => Or.inr (w4.2.1 k hk)))
    (movLoad_step s3 F3.core.fr.live .rax .r13 0x0#64 4) (rk (R := s3.regs) (by decide))
  have x4 : s4.regs.get .rax = nv st.pos := by rw [rg4, Regs.get_set_same, w4.1]
  have o4 : ∀ g, g ≠ .rax → g ≠ .rcx → s4.regs.get g = u.regs.get g := fun g hg hg' => by
    rw [rg4, rk_other hg, o3 g hg hg']
  -- 938: add $4, rax
  obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op F4 (j := 938) i938_l rp4 rfl rfl
    (PF.safe_nil (accessOf_binRegImm s4 4 .add .q .rax 4#64))
    (addRI_step s4 F4.core.fr.live .rax 4#64 4) (rk (R := s4.regs) (by decide))
  have x5 : s5.regs.get .rax = nv (st.pos + 4) := by rw [rg5, Regs.get_set_same, x4, PF.nv_addl]
  have o5 : ∀ g, g ≠ .rax → g ≠ .rcx → s5.regs.get g = u.regs.get g := fun g hg hg' => by
    rw [rg5, rk_other hg, o4 g hg hg']
  -- 942: cmp rax, [rbx + 0x18]
  have w6 := h.pf_rbxWord F5.core F5.cur 0x18 (Or.inr (Or.inr rfl))
  obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_op F5 (j := 942) i942_l rp5 rfl rfl
    (h.pf_safe_of (accessOf_binRM s5 4 .cmp .rax .rbx 0x18#64) (fun k hk => Or.inr (w6.2 k hk)))
    (MerkleSteps.cmpRM_step s5 F5.core.fr.live .rax .rbx 0x18#64 4) (fun _ _ => rfl)
  have I2 := PF.mapped_piece p2 F1.core rp1 i919_l
  have I4 := PF.mapped_piece p4 F3.core rp3 i934_l
  have I5 := PF.mapped_piece p5 F4.core rp4 i938_l
  have I6 := PF.mapped_piece p6 F5.core rp5 i942_l
  have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [] := by simp [I2, observe, accessList, accessOf_jcc]
  have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [⟨false, nv a.cursor + 0#64, 8⟩] := by
    simp [I4, observe, accessList, accessOf_load, F3.core.fr.r13]
  have A5 : accessList (observe s4 (tr5.map Prod.snd)) = [] := by simp [I5, observe, accessList, accessOf_binRegImm]
  have A6 : accessList (observe s5 (tr6.map Prod.snd)) = [⟨false, nv a.ctx + 0x18#64, 8⟩] := by
    simp [I6, observe, accessList, accessOf_binRM, F5.core.rbx]
  have p12 := p1.append p2
  have o12 := piece_access_append p1 p2 A1 A2
  have p123 := p12.append p3
  have o123 := piece_access_append p12 p3 o12 A3
  have p1234 := p123.append p4
  have o1234 := piece_access_append p123 p4 o123 A4
  have p12345 := p1234.append p5
  have o12345 := piece_access_append p1234 p5 o1234 A5
  have front := p12345.append p6
  have obs := piece_access_append p12345 p6 o12345 A6
  by_cases hov : endAddr m a < st.pos + 4
  · -- 946: ja 202, the refusal TRUNCATED
    have hold7 : Cc.a.eval s6.flags = true := by
      rw [fl6, ssz_value_level.a_sub, x5, w6.1, hEnd, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
      simp [hov]
    obtain ⟨tr7, s7, p7, F7, rp7, rg7, fl7, mm7⟩ := h.pf_jt F6 (j := 946) (T := 2035) i946_l (by decide)
      (by rw [offset_eq]; rfl) rp6 hold7
    have hpass' : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take (k + 1)) stf =
        .error Ssz.Status.TRUNCATED := by
      rw [pass_succ hkl P.pass, if_pos hv, if_pos hov]
    have hwk : walk m a = .error Ssz.Status.TRUNCATED := by
      rw [walk_fields P.hF, fields_err _ _ _ _ _ (pass_err hpass')]; rfl
    have I7 := PF.mapped_piece p7 F6.core rp6 i946_l
    have A7 : accessList (observe s6 (tr7.map Prod.snd)) = [] := by simp [I7, observe, accessList, accessOf_jcc]
    refine ⟨_, _, _, by omega, front.append p7, VariableFieldStep.short hov F7 rp7 hwk, ?_, ?_⟩
    · change ((((((tr1 ++ tr2) ++ tr3) ++ tr4) ++ tr5) ++ tr6) ++ tr7).map Prod.snd = _
      simp only [variableFieldCode, if_pos hov, List.map_append, I1, I2, I3, I4, I5, I6, I7,
        List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
    · simpa only [variableFieldAccess, if_pos hov, List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
        using piece_access_append front p7 obs A7
  · -- 946 not taken
    have hold7 : Cc.a.eval s6.flags = false := by
      rw [fl6, ssz_value_level.a_sub, x5, w6.1, hEnd, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
      simp [hov]
    obtain ⟨tr7, s7, p7, F7, rp7, rg7, fl7, mm7⟩ := h.pf_jf F6 (j := 946) i946_l rp6 hold7
    -- 952: [r13] := rax
    obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8⟩ := h.pf_stCur rs F7 (j := 952) (len := 4) i952_l rp7
      (x := st.pos + 4) (by omega) (by rw [rg7, rg6, x5])
    -- 956: jmp 1028
    obtain ⟨tr9, s9, p9, F9, rp9, rg9, fl9, mm9⟩ := h.pf_jm F8 (j := 956) (T := 1028) i956_l (by decide)
      (by rw [offset_eq]; rfl) rp8
    -- 1028: addq $0x20, 0x48(%rsp)
    obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_addL rs F9 (j := 1028) (len := 6) (d := 0x48)
      (by decide) (w := 0x20#64) i1028_l rp9
    -- 1034: jmp 895
    obtain ⟨tr11, s11, p11, F11, rp11, rg11, fl11, mm11⟩ := h.pf_jm F10 (j := 1034) (T := 895) i1034_l (by decide)
      (by rw [offset_eq]; rfl) rp10
    have hpass2 : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take (k + 1)) stf =
        .ok {st with pos := st.pos + 4} := by
      rw [pass_succ hkl P.pass, if_pos hv, if_neg hov]
    have I7 := PF.mapped_piece p7 F6.core rp6 i946_l
    have I8 := PF.mapped_piece p8 F7.core rp7 i952_l
    have I9 := PF.mapped_piece p9 F8.core rp8 i956_l
    have I10 := PF.mapped_piece p10 F9.core rp9 i1028_l
    have I11 := PF.mapped_piece p11 F10.core rp10 i1034_l
    have A7 : accessList (observe s6 (tr7.map Prod.snd)) = [] := by simp [I7, observe, accessList, accessOf_jcc]
    have A8 : accessList (observe s7 (tr8.map Prod.snd)) = [⟨true, nv a.cursor + 0#64, 8⟩] := by
      simp [I8, observe, accessList, accessOf_store, F7.core.fr.r13]
    have A9 : accessList (observe s8 (tr9.map Prod.snd)) = [] := by simp [I9, observe, accessList, accessOf_jmp]
    have A10 : accessList (observe s9 (tr10.map Prod.snd)) = [⟨false, SP e + 0x48#64, 8⟩, ⟨true, SP e + 0x48#64, 8⟩] := by
      simp [I10, observe, accessList, accessOf_addMI, F9.core.fr.rsp]
    have A11 : accessList (observe s10 (tr11.map Prod.snd)) = [] := by simp [I11, observe, accessList, accessOf_jmp]
    have front7 := front.append p7
    have obs7 := piece_access_append front p7 obs A7
    have front8 := front7.append p8
    have obs8 := piece_access_append front7 p8 obs7 A8
    have front9 := front8.append p9
    have obs9 := piece_access_append front8 p9 obs8 A9
    have front10 := front9.append p10
    have obs10 := piece_access_append front9 p10 obs9 A10
    have rr : ∀ g, g ≠ .rax → g ≠ .rcx → s11.regs.get g = u.regs.get g := fun g hg hg' => by
      rw [rg11, rg10, rg9, rg8, rg7, rg6, o5 g hg hg']
    refine ⟨_, _, _, by omega, front10.append p11,
      VariableFieldStep.next hov ⟨F11, rp11, P.hF, by omega, hpass2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · show st.pos + 4 = _
      rw [sum_succ _ hkl, fwk, ← Nat.add_assoc, ← P.pos]
    · show st.pos + 4 ≤ endAddr m a
      omega
    · rw [rr .r14 (by decide) (by decide)]; exact P.r14
    · rw [rr .rbp (by decide) (by decide)]; exact P.rbp
    · simp only [upd_same]
      rw [a48, P.l48, PF.nv_addl, PF.fa_succ]
    · simp [upd, a58, P.l58]
    · simp [upd, a60]
    · simp [upd, a68, P.l68]
    · change ((((((((((tr1 ++ tr2) ++ tr3) ++ tr4) ++ tr5) ++ tr6) ++ tr7) ++ tr8) ++ tr9) ++ tr10) ++ tr11).map Prod.snd = _
      simp only [variableFieldCode, if_neg hov, List.map_append, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11,
        List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
    · simpa only [variableFieldAccess, if_neg hov, List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
        using piece_access_append front10 p11 obs10 A11

set_option maxHeartbeats 8000000 in
theorem pf_iter_var (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val}
    {v : Nat} {stf st : DState} {k : Nat} (P : P41 e m a u V v stf k st) (hkl : k < (fsl m a).length)
    (hv : fieldVariable (fsl m a)[k] = true) {n : Nat} (hr : Reach e m a u n) (hn : n + 64 ≤ stepBound m a)
    (go : ∀ u' V' n' st', P41 e m a u' V' v stf (k + 1) st' → Reach e m a u' n' → n' ≤ n + 16 →
      Fin stepBound e m a) : Fin stepBound e m a := by
  obtain ⟨tr, s, n', bound, Q, result, _, _⟩ := h.pf_iter_var_observed rs hk P hkl hv
  have later := hr.append Q
  cases result with
  | short _ F ip hwk => exact h.pf_ref F later (by omega) i2035_l i2040_l (by rw [offset_eq]; rfl) ip (by decide) (by decide) hwk
  | next _ L => exact go s _ _ _ L later (by omega)

end Setup

end Ssz.X86_64.ssz_decode_value
