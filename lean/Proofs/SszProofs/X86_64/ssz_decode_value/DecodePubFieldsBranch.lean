import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsExit

/-! The completed first pass either checks the fixed span or starts the variable fields. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

inductive FieldsFirstBranch (e : Env) (m : Bytes) (a : Args) (u : Cpu) (v : Nat) (p s : DState) : Prop where
  | fixedOk : fv m a (nd m a).length = 0 → scope m a = s.pos - p.pos →
      Core e m a u → u.rip = pcOf dv e.link 1994 → CurAt e m a u s → FieldsFirstBranch e m a u v p s
  | fixedScope : fv m a (nd m a).length = 0 → scope m a ≠ s.pos - p.pos →
      Core e m a u → u.rip = pcOf dv e.link 2028 → CurAt e m a u s →
      walk m a = .error Ssz.Status.SCOPE → FieldsFirstBranch e m a u v p s
  | vars {V : Nat → Val} {i : Nat} : fv m a (nd m a).length ≠ 0 →
      P46 e m a u V v p s i → FieldsFirstBranch e m a u v p s

def fieldsFirstBranchCode (m : Bytes) (a : Args) (p s : DState) : List Instr :=
  if fv m a (nd m a).length = 0 then
    [i1056, i1058, i1061] ++ (if scope m a = s.pos - p.pos then [i1067] else [])
  else [i1056]

set_option maxHeartbeats 5000000 in
theorem fields_first_branch_run {e : Env} {m : Bytes} {a : Args} {u w : Cpu}
    {V : Nat → Val} {v : Nat} {stf st1 : DState} (h : Setup e m a) (hk : (nd m a).kind = kindContainer)
    (P : P41 e m a u V v stf (nd m a).length st1) (C : FieldsFirstExit e m a w V v stf st1) :
    ∃ t z n, DPiece e m a w z t n ∧ FieldsFirstBranch e m a z v stf st1 ∧
      t.map Prod.snd = fieldsFirstBranchCode m a stf st1 ∧ accessList (observe w (t.map Prod.snd)) = [] := by
  have he := h.entry
  have hend := PF.end_le he
  have hpe := P.pe
  have hs64 := sc_lt m a
  have hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1 := by
    have hp := P.pass
    rw [List.take_of_length_le (by rw [PF.fsl_len])] at hp
    exact hp
  have hfvl := PF.fv_lt he hk (k := (nd m a).length) (by rw [PF.fsl_len])
  have hsp := PF.fv_spec he (nd m a).length (by rw [PF.fsl_len])
  by_cases hz : fv m a (nd m a).length = 0
  · have hz0 : nv (fv m a (nd m a).length) = 0 := by rw [hz]; rfl
    have hold : Cc.ne.eval w.flags = false := by rw [C.flag, decide_eq_true hz0]; rfl
    obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_jf C.fs (j := 1056) i1056_l C.pc hold
    have rbp8 : s8.regs.get .rbp = nv (scope m a) := by rw [rg8, C.scopeReg]
    have rax8 : s8.regs.get .rax = nv (st1.pos - stf.pos) := by rw [rg8, C.spanReg]
    have hall : ∀ i (hi : i < (fsl m a).length), fieldVariable (fsl m a)[i] = false := by
      rcases hsp with ⟨_, hall0⟩ | ⟨i, hi, _, _, hfv⟩
      · exact fun i hi => hall0 i (by rw [← PF.fsl_len]; exact hi)
      · exfalso; rw [hz] at hfv
        have := PF.fa_ge he i; omega
    have hfl : (fsl m a).filter fieldVariable = [] := by
      rw [List.filter_eq_nil_iff]
      intro f hf
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      have := hall i hi
      exact fun h' => by rw [this] at h'; cases h'
    -- 1058: cmp rbp, rax
    obtain ⟨tr9, s9, p9, F9, rp9, rg9, fl9, mm9⟩ := h.pf_op F8 (j := 1058) i1058_l rp8 rfl rfl
      (PF.safe_nil (accessOf_binRegReg s8 3 .cmp .q .rbp .rax)) (cmpRegReg_step s8 F8.core.fr.live .rbp .rax 3)
      (fun _ _ => rfl)
    have hread : st1.pos - stf.pos < 2 ^ 64 := by omega
    have hne9 : Cc.ne.eval s9.flags = !decide (scope m a = st1.pos - stf.pos) := by
      have hdd : decide (nv (scope m a) = nv (st1.pos - stf.pos)) = decide (scope m a = st1.pos - stf.pos) :=
        decide_eq_decide.mpr (nv_eq_lit hs64 hread)
      rw [fl9, ssz_value_level.ne_sub, rbp8, rax8, hdd]
    have hfd : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf =
        (if scope m a ≠ st1.pos - stf.pos then .error Ssz.Status.SCOPE else .ok st1) := by
      exact PF.fields_none hpass hfl
    have I8 := PF.mapped_piece p8 C.fs.core C.pc i1056_l
    have I9 := PF.mapped_piece p9 F8.core rp8 i1058_l
    have A8 : accessList (observe w (tr8.map Prod.snd)) = [] := by simp [I8, observe, accessList, accessOf_jcc]
    have A9 : accessList (observe s8 (tr9.map Prod.snd)) = [] := by simp [I9, observe, accessList, accessOf_binRegReg]
    have q89 := p8.append p9
    have a89 := piece_access_append p8 p9 A8 A9
    by_cases hsc : scope m a = st1.pos - stf.pos
    · have hold9 : Cc.ne.eval s9.flags = false := by rw [hne9]; simp [hsc]
      obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_jf F9 (j := 1061) i1061_l rp9 hold9
      obtain ⟨tr11, s11, p11, F11, rp11, rg11, fl11, mm11⟩ := h.pf_jm F10 (j := 1067) (T := 1994) i1067_l (by decide)
        (by rw [offset_eq]; rfl) rp10
      have I10 := PF.mapped_piece p10 F9.core rp9 i1061_l
      have I11 := PF.mapped_piece p11 F10.core rp10 i1067_l
      have A10 : accessList (observe s9 (tr10.map Prod.snd)) = [] := by simp [I10, observe, accessList, accessOf_jcc]
      have A11 : accessList (observe s10 (tr11.map Prod.snd)) = [] := by simp [I11, observe, accessList, accessOf_jmp]
      refine ⟨_, _, _, (q89.append p10).append p11, .fixedOk hz hsc F11.core rp11 F11.cur, ?_, ?_⟩
      · simp only [fieldsFirstBranchCode, if_pos hz, if_pos hsc, List.map_append, I8, I9, I10, I11, List.cons_append, List.nil_append]
      · exact piece_access_append (q89.append p10) p11 (piece_access_append q89 p10 a89 A10) A11
    · have hold9 : Cc.ne.eval s9.flags = true := by rw [hne9]; simp [hsc]
      obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_jt F9 (j := 1061) (T := 2028) i1061_l (by decide)
        (by rw [offset_eq]; rfl) rp9 hold9
      have hwk : walk m a = .error Ssz.Status.SCOPE := by rw [walk_fields P.hF, hfd, if_pos hsc]; rfl
      have I10 := PF.mapped_piece p10 F9.core rp9 i1061_l
      have A10 : accessList (observe s9 (tr10.map Prod.snd)) = [] := by simp [I10, observe, accessList, accessOf_jcc]
      refine ⟨_, _, _, q89.append p10, .fixedScope hz hsc F10.core rp10 F10.cur hwk, ?_, ?_⟩
      · simp only [fieldsFirstBranchCode, if_pos hz, if_neg hsc, List.map_append, I8, I9, I10, List.cons_append, List.nil_append]
      · exact piece_access_append q89 p10 a89 A10
  · have hold : Cc.ne.eval w.flags = true := by
      rw [C.flag, Bool.not_eq_true']
      exact decide_eq_false (fun h' => hz ((PF.nv_zero hfvl).mp h'))
    obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_jt C.fs (j := 1056) (T := 1072) i1056_l (by decide)
      (by rw [offset_eq]; rfl) C.pc hold
    obtain ⟨i0, hi0, hv0, hb0, hfv⟩ : ∃ i0, ∃ hi : i0 < (fsl m a).length, fieldVariable (fsl m a)[i0] = true ∧
        (∀ (i : Nat) (h : i < (fsl m a).length), i < i0 → fieldVariable (fsl m a)[i] = false) ∧
        fv m a (nd m a).length = fa m a i0 := by
      rcases hsp with ⟨h0, _⟩ | ⟨i, hi, hv, hb, hfv⟩
      · exact absurd h0 hz
      · exact ⟨i, by rw [PF.fsl_len]; omega, hv, fun i' h' hlt => hb i' hlt, hfv⟩
    have H : P46 e m a s8 V v stf st1 i0 := by
      refine ⟨F8, rp8, P.hF, hpass, P.pos, P.pe, hi0, hv0, hb0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rg8, C.firstReg, hfv]
      · rw [rg8, C.spanReg]
      · rw [rg8, C.destReg]
      · rw [rg8, C.scopeReg]
      · exact P.l58
      · rw [P.l60, hfv]
      · exact P.l68
    have I8 := PF.mapped_piece p8 C.fs.core C.pc i1056_l
    exact ⟨_, _, _, p8, .vars hz H, by simpa only [fieldsFirstBranchCode, if_neg hz] using I8,
      by simp [I8, observe, accessList, accessOf_jcc]⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
