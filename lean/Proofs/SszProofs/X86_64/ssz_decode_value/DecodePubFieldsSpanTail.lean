import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsSpanRead
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableScanLoop

/-! The span test either refuses, advances to the next variable field, or completes validation. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.X86_64.ssz_get_generalized_index (ae_sub testRR_step)

inductive SpanAfter (e : Env) (m : Bytes) (a : Args) (u : Cpu) (v : Nat) (p s : DState) (f : TypeField)
    (rest : List TypeField) (i0 i q stop start : Nat) (fromR8 : Val) : Prop where
  | past {V : Nat → Val} : stop < start → q + 1 = (f :: rest).length → FSt e m a u V s →
      u.rip = pcOf dv e.link 2119 → walk m a = .error Ssz.Status.OFFSET_PAST_SCOPE →
      SpanAfter e m a u v p s f rest i0 i q stop start fromR8
  | unordered {V : Nat → Val} : stop < start → q + 1 ≠ (f :: rest).length → FSt e m a u V s →
      u.rip = pcOf dv e.link 2126 → walk m a = .error Ssz.Status.OFFSET_UNORDERED →
      SpanAfter e m a u v p s f rest i0 i q stop start fromR8
  | done {V : Nat → Val} : ¬stop < start → q + 1 = (f :: rest).length →
      P49 e m a u V v p s f rest i0 → SpanAfter e m a u v p s f rest i0 i q stop start fromR8
  | next {V : Nat → Val} {j : Nat} : ¬stop < start → q + 1 ≠ (f :: rest).length →
      fromR8 = nv (fa m a j) → P47 e m a u V v p s f rest i0 j (q + 1) → SpanAfter e m a u v p s f rest i0 i q stop start fromR8

def spanTailCode (bad last : Prop) [Decidable bad] [Decidable last] : List Instr :=
  if bad then [i1159, i1162, i1164, i1167] ++ (if last then [] else [i1173])
  else [i1159, i1162, i1178, i1181] ++ (if last then [] else [i1183, i1188])

def spanTailAccess (e : Env) (bad last : Prop) [Decidable bad] [Decidable last] : List Crypto.ARM64.Imported.DataAccess :=
  if bad ∨ last then [] else [⟨true, SP e + 0x48#64, 8⟩]

set_option maxHeartbeats 6500000 in
theorem field_span_tail_run (h : Setup e m a) (rs : RegionOffStack e m a) {u s : Cpu} {V : Nat → Val}
    {v : Nat} {stf st1 : DState} {f0 : TypeField} {rest : List TypeField} {i0 i q : Nat}
    (P : P47 e m a u V v stf st1 f0 rest i0 i q) (F : FSt e m a s V st1) (hr14 : s.regs.get .r14 = nv v)
    (hrbp : s.regs.get .rbp = nv (scope m a)) (pc : s.rip = pcOf dv e.link 1159)
    {stop start : Nat} (hr9 : s.regs.get .r9 = nv stop) (hrdx : s.regs.get .rdx = nv start)
    (hq : q < (f0 :: rest).length)
    (hstart : start = u32At m (stf.pos + (f0 :: rest)[q].sszOffset))
    (hstop : stop = stopOf m stf.pos (scope m a) (f0 :: rest) q) (hs64 : stop < 2 ^ 64)
    (hst64 : start < 2 ^ 64)
    (hlast : s.regs.get .r8 = 0 ↔ q + 1 = (f0 :: rest).length)
    (hnext : ¬ q + 1 = (f0 :: rest).length → ∃ j, ∃ hj : j < (fsl m a).length, i < j ∧
      fieldVariable (fsl m a)[j] = true ∧
      (∀ (l : Nat) (hl : l < (fsl m a).length), i < l → l < j → fieldVariable (fsl m a)[l] = false) ∧
      s.regs.get .r8 = nv (fa m a j))
    : ∃ t z n, DPiece e m a s z t n ∧ SpanAfter e m a z v stf st1 f0 rest i0 i q stop start (s.regs.get .r8) ∧
      t.map Prod.snd = spanTailCode (stop < start) (q + 1 = (f0 :: rest).length) ∧
      accessList (observe s (t.map Prod.snd)) = spanTailAccess e (stop < start) (q + 1 = (f0 :: rest).length) := by
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op F (j := 1159) i1159_l pc rfl rfl
    (PF.safe_nil (accessOf_binRegReg s 3 .cmp .q .r9 .rdx)) (cmpRegReg_step s F.core.fr.live .r9 .rdx 3)
    (fun _ _ => rfl)
  have hae : Cc.ae.eval s1.flags = decide (start ≤ stop) := by
    rw [fl1, ae_sub, hr9, hrdx, toNat_ofNat_lt hs64, toNat_ofNat_lt hst64]
  have I1 := PF.mapped_piece p1 F.core pc i1159_l
  have A1 : accessList (observe s (tr1.map Prod.snd)) = [] := by simp [I1, observe, accessList, accessOf_binRegReg]
  by_cases hbad : stop < start
  · have hold : Cc.ae.eval s1.flags = false := by rw [hae, decide_eq_false_iff_not]; omega
    obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_jf F1 (j := 1162) i1162_l rp1 hold
    obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 1164) i1164_l rp2 rfl rfl
      (PF.safe_nil (accessOf_binRegReg s2 3 .test .q .r8 .r8)) (testRR_step s2 F2.core.fr.live .r8 3)
      (fun _ _ => rfl)
    have I2 := PF.mapped_piece p2 F1.core rp1 i1162_l
    have I3 := PF.mapped_piece p3 F2.core rp2 i1164_l
    have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [] := by simp [I2, observe, accessList, accessOf_jcc]
    have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [] := by simp [I3, observe, accessList, accessOf_binRegReg]
    have Q2 := p1.append p2
    have Q3 := Q2.append p3
    have O3 := piece_access_append Q2 p3 (piece_access_append p1 p2 A1 A2) A3
    have hcf := chk_fail m stf.pos (scope m a) (f0 :: rest) hq P.chk (by rw [← hstop, ← hstart]; exact hbad)
    have e3 : Cc.e.eval s3.flags = decide (s.regs.get .r8 = 0) := by
      rw [fl3, ssz_value_level.e_logic, rg2, rg1]
    by_cases hl : q + 1 = (f0 :: rest).length
    · have hold3 : Cc.e.eval s3.flags = true := by rw [e3, decide_eq_true_iff]; exact hlast.mpr hl
      obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_jt F3 (j := 1167) (T := 2119) i1167_l (by decide)
        (by rw [offset_eq]; rfl) rp3 hold3
      rw [if_pos hl] at hcf
      have I4 := PF.mapped_piece p4 F3.core rp3 i1167_l
      have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [] := by
        simp [I4, observe, accessList, accessOf_jcc]
      have Q4 := Q3.append p4
      have O4 := piece_access_append Q3 p4 O3 A4
      refine ⟨_, _, _, Q4, .past hbad hl F4 rp4 (Setup.PF.walk_spans_err h P.hF P.pass P.hfl P.hfirst hcf), ?_, ?_⟩
      · simp only [Q4, Q3, Q2, spanTailCode, if_pos hbad, if_pos hl, List.map_append, I1, I2, I3, I4,
          List.cons_append, List.nil_append, List.append_nil]
      · simpa only [spanTailAccess, if_pos (Or.inl hbad), List.append_nil] using O4
    · have hold3 : Cc.e.eval s3.flags = false := by
        rw [e3, decide_eq_false_iff_not]; exact fun h' => hl (hlast.mp h')
      obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_jf F3 (j := 1167) i1167_l rp3 hold3
      obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_jm F4 (j := 1173) (T := 2126) i1173_l (by decide)
        (by rw [offset_eq]; rfl) rp4
      rw [if_neg hl] at hcf
      have I4 := PF.mapped_piece p4 F3.core rp3 i1167_l
      have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [] := by
        simp [I4, observe, accessList, accessOf_jcc]
      have Q4 := Q3.append p4
      have O4 := piece_access_append Q3 p4 O3 A4
      have I5 := PF.mapped_piece p5 F4.core rp4 i1173_l
      have A5 : accessList (observe s4 (tr5.map Prod.snd)) = [] := by
        simp [I5, observe, accessList, accessOf_jmp]
      have Q5 := Q4.append p5
      have O5 := piece_access_append Q4 p5 O4 A5
      refine ⟨_, _, _, Q5, .unordered hbad hl F5 rp5 (Setup.PF.walk_spans_err h P.hF P.pass P.hfl P.hfirst hcf), ?_, ?_⟩
      · simp only [Q5, Q4, Q3, Q2, spanTailCode, if_pos hbad, if_neg hl, List.map_append, I1, I2, I3, I4, I5,
          List.cons_append, List.nil_append]
      · simpa only [spanTailAccess, if_pos (Or.inl hbad), List.append_nil] using O5
  · have hold : Cc.ae.eval s1.flags = true := by rw [hae, decide_eq_true_iff]; omega
    obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_jt F1 (j := 1162) (T := 1178) i1162_l (by decide)
      (by rw [offset_eq]; rfl) rp1 hold
    obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 1178) i1178_l rp2 rfl rfl
      (PF.safe_nil (accessOf_binRegReg s2 3 .test .q .r8 .r8)) (testRR_step s2 F2.core.fr.live .r8 3)
      (fun _ _ => rfl)
    have I2 := PF.mapped_piece p2 F1.core rp1 i1162_l
    have I3 := PF.mapped_piece p3 F2.core rp2 i1178_l
    have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [] := by simp [I2, observe, accessList, accessOf_jcc]
    have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [] := by simp [I3, observe, accessList, accessOf_binRegReg]
    have Q2 := p1.append p2
    have Q3 := Q2.append p3
    have O3 := piece_access_append Q2 p3 (piece_access_append p1 p2 A1 A2) A3
    have e3 : Cc.e.eval s3.flags = decide (s.regs.get .r8 = 0) := by
      rw [fl3, ssz_value_level.e_logic, rg2, rg1]
    have rs3 : ∀ g, s3.regs.get g = s.regs.get g := fun g => by rw [rg3, rg2, rg1]
    have hchk1 : ∀ j (hj : j < q + 1) (hjl : j < (f0 :: rest).length),
        ¬ stopOf m stf.pos (scope m a) (f0 :: rest) j < u32At m (stf.pos + ((f0 :: rest)[j]).sszOffset) := by
      intro j hj hjl
      by_cases hjq : j < q
      · exact P.chk j hjq hjl
      · have : j = q := by omega
        subst this
        rw [← hstop, ← hstart]; exact hbad
    by_cases hl : q + 1 = (f0 :: rest).length
    · have hold3 : Cc.e.eval s3.flags = true := by rw [e3, decide_eq_true_iff]; exact hlast.mpr hl
      obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_jt F3 (j := 1181) (T := 1190) i1181_l (by decide)
        (by rw [offset_eq]; rfl) rp3 hold3
      have I4 := PF.mapped_piece p4 F3.core rp3 i1181_l
      have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [] := by
        simp [I4, observe, accessList, accessOf_jcc]
      have Q4 := Q3.append p4
      have O4 := piece_access_append Q3 p4 O3 A4
      refine ⟨_, _, _, Q4, .done hbad hl ⟨F4, rp4, P.hF, P.pass, P.hfl, P.hfirst, P.hP0,
        chk_all m stf.pos (scope m a) (f0 :: rest) (fun j hjl => hchk1 j (by omega) hjl), P.hoff,
        by rw [rg4, rs3]; exact hr14, by rw [rg4, rs3]; exact hrbp, P.l58, P.l60, P.l68⟩, ?_, ?_⟩
      · simp only [Q4, Q3, Q2, spanTailCode, if_neg hbad, if_pos hl, List.map_append, I1, I2, I3, I4,
          List.cons_append, List.nil_append, List.append_nil]
      · simpa only [spanTailAccess, if_pos (Or.inr hl), List.append_nil] using O4
    · have hold3 : Cc.e.eval s3.flags = false := by
        rw [e3, decide_eq_false_iff_not]; exact fun h' => hl (hlast.mp h')
      obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_jf F3 (j := 1181) i1181_l rp3 hold3
      obtain ⟨j, hj, hij, hvj, hfj, hr8⟩ := hnext hl
      obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_stR rs F4 (j := 1183) (len := 5) (d := 0x48) (by decide)
        i1183_l rp4
      obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_jm F5 (j := 1188) (T := 1097) i1188_l (by decide)
        (by rw [offset_eq]; rfl) rp5
      have rr : ∀ g, s6.regs.get g = s.regs.get g := fun g => by rw [rg6, rg5, rg4, rs3]
      have I4 := PF.mapped_piece p4 F3.core rp3 i1181_l
      have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [] := by
        simp [I4, observe, accessList, accessOf_jcc]
      have Q4 := Q3.append p4
      have O4 := piece_access_append Q3 p4 O3 A4
      have I5 := PF.mapped_piece p5 F4.core rp4 i1183_l
      have A5 : accessList (observe s4 (tr5.map Prod.snd)) = [⟨true, SP e + 0x48#64, 8⟩] := by
        simp [I5, observe, accessList, accessOf_store, F4.core.fr.rsp]
      have Q5 := Q4.append p5
      have O5 := piece_access_append Q4 p5 O4 A5
      have I6 := PF.mapped_piece p6 F5.core rp5 i1188_l
      have A6 : accessList (observe s5 (tr6.map Prod.snd)) = [] := by
        simp [I6, observe, accessList, accessOf_jmp]
      have Q6 := Q5.append p6
      have O6 := piece_access_append Q5 p6 O5 A6
      refine ⟨_, _, _, Q6, .next hbad hl hr8 ⟨F6, rp6, P.hF, P.pass, P.hfl, P.hfirst, P.hP0, posF_next P.hP hj hij hvj hfj, hchk1, P.hoff,
        ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [rr]; exact hr14
      · rw [rr]; exact hrbp
      · simp only [upd_same]; rw [rg4, rs3]; exact hr8
      · simp [upd, P.l58]
      · simp [upd, P.l60]
      · simp [upd, P.l68]
      · simp only [Q6, Q5, Q4, Q3, Q2, spanTailCode, if_neg hbad, if_neg hl, List.map_append,
          I1, I2, I3, I4, I5, I6, List.cons_append, List.nil_append]
      · simpa only [spanTailAccess, if_neg (fun h : stop < start ∨ q + 1 = (f0 :: rest).length => h.elim hbad hl), List.nil_append, List.append_nil] using O6

end Ssz.X86_64.ssz_decode_value.DecodePub
