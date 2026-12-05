import SszProofs.X86_64.ssz_decode_value.PathF12

/-! Group (f) on x86-64: the spans loop (label 47, offsets 1097 to 1189).

- `PF.stop_found`, `PF.stop_none`: the end of span `q` as the machine finds it.
- `P49`: the state at 1190 (label 49): the span checks passed.
- `Setup.pf_ref0`: the last refusal block (`mov $8, %eax` falling to 2131).
- `Setup.pf_span_step`: one span: `NEXT_END`, the compare of its end with its start; the refusals
  `OFFSET_PAST_SCOPE` (214) and `OFFSET_UNORDERED` (215), or the next variable field, or label 49. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err step_fields fields_eq)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {m : Bytes} {a : Args}

theorem PF.stop_found {fs V : List TypeField} {i q j : Nat} (hP : PosF fs V i q) (hj : j < fs.length) (hij : i < j)
    (hv : fieldVariable fs[j] = true)
    (hf : ∀ (l : Nat) (hl : l < fs.length), i < l → l < j → fieldVariable fs[l] = false) (e sc : Nat) :
    stopOf m e sc V q = u32At m (e + (fs[j]).sszOffset) := by
  have hP' := posF_next hP hj hij hv hf
  have hlt := posF_lt hP'
  rw [stopOf_lt hlt, posF_get hP' hlt hj]

theorem PF.stop_none {fs V : List TypeField} {i q : Nat} (hP : PosF fs V i q)
    (hf : ∀ (l : Nat) (hl : l < fs.length), i < l → fieldVariable fs[l] = false) (e sc : Nat) :
    stopOf m e sc V q = sc := by
  have := posF_last hP hf
  exact stopOf_last (by omega)

end

/-- The state at 1190 (label 49): every span check passed. -/
structure P49 (e : Env) (m : Bytes) (a : Args) (u : Cpu) (V : Nat → Val) (v : Nat) (stf st1 : DState)
    (f0 : TypeField) (rest : List TypeField) (i0 : Nat) : Prop where
  fs : FSt e m a u V st1
  rip : u.rip = pcOf dv e.link 1190
  hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf
  pass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1
  hfl : (fsl m a).filter fieldVariable = f0 :: rest
  hfirst : u32At m (stf.pos + f0.sszOffset) = st1.pos - stf.pos
  hP0 : PosF (fsl m a) (f0 :: rest) i0 0
  hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ()
  hoff : ∀ j, ∀ hj : j < (fsl m a).length, fieldVariable (fsl m a)[j] = true →
    pos m a ≤ stf.pos + (fsl m a)[j].sszOffset ∧ stf.pos + (fsl m a)[j].sszOffset + 4 ≤ endAddr m a
  r14 : u.regs.get .r14 = nv v
  rbp : u.regs.get .rbp = nv (scope m a)
  l58 : V 0x58 = nv stf.pos
  l60 : V 0x60 = nv (fa m a i0)
  l68 : V 0x68 = nv (fa m a (nd m a).length)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The refusal block at 2126 (`mov $c, %eax`, then label 280 at 2131). -/
theorem pf_ref0 {SB : Bytes → Args → Nat} {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st) {n : Nat}
    (hr : Reach e m a u n) (hn : n + 14 ≤ SB m a) {c : Nat}
    (hl1 : listed dv 2126 [⟨.mov .d (.reg .rax) (.imm (BitVec.ofNat 64 c)), 5⟩] = true)
    (pc : u.rip = pcOf dv e.link 2126) (hc : c < 2 ^ 64) (hx : BitVec.ofNat 64 c &&& Size.d.mask &&& Size.d.mask = nv c)
    (hwk : walk m a = .error c) : Fin SB e m a := by
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op hs (j := 2126) hl1 pc rfl rfl
    (PF.safe_nil (accessOf_movImmD u 5 (BitVec.ofNat 64 c)))
    (ssz_get_generalized_index.movImmD_step u hs.core.fr.live .rax (BitVec.ofNat 64 c) 5) (rk (R := u.regs) (by decide))
  have hrax : s1.regs.get .rax = nv c := by rw [rg1, Regs.get_set_same, hx]
  exact refuse_fin h (hr.append p1) (by omega) F1.core.fr rp1 (F1.cur.keepM (h.pf_measure hwk)) hc hrax hwk


/-- A refusal of the span checks is the walk's refusal. -/
theorem PF.walk_spans_err {m : Bytes} {a : Args} {v : Nat} {stf st1 : DState} {f0 : TypeField} {rest : List TypeField}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (pass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1)
    (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = st1.pos - stf.pos) {x : Nat}
    (hcf : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .error x) : walk m a = .error x := by
  rw [walk_fields hF, PF.fields_spans pass hfl hfirst, hfl, hcf]; rfl

set_option maxHeartbeats 16000000 in
/-- 1159 on: the span compare and what follows. -/
theorem pf_span_tail (rs : RegionOffStack e m a) {u s : Cpu} {V : Nat → Val}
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
    {n : Nat} (hr : Reach e m a s n) (hn : n + 64 ≤ stepBound m a)
    (go : ∀ u' V' n' j, P47 e m a u' V' v stf st1 f0 rest i0 j (q + 1) → Reach e m a u' n' → n' ≤ n + 10 →
      Fin stepBound e m a)
    (done : ∀ u' V' n', P49 e m a u' V' v stf st1 f0 rest i0 → Reach e m a u' n' → n' ≤ n + 10 →
      Fin stepBound e m a) : Fin stepBound e m a := by
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op F (j := 1159) i1159_l pc rfl rfl
    (PF.safe_nil (accessOf_binRegReg s 3 .cmp .q .r9 .rdx)) (cmpRegReg_step s F.core.fr.live .r9 .rdx 3)
    (fun _ _ => rfl)
  have hae : Cc.ae.eval s1.flags = decide (start ≤ stop) := by
    rw [fl1, ae_sub, hr9, hrdx, toNat_ofNat_lt hs64, toNat_ofNat_lt hst64]
  have R1 := hr.append p1
  by_cases hbad : stop < start
  · have hold : Cc.ae.eval s1.flags = false := by rw [hae, decide_eq_false_iff_not]; omega
    obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_jf F1 (j := 1162) i1162_l rp1 hold
    obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 1164) i1164_l rp2 rfl rfl
      (PF.safe_nil (accessOf_binRegReg s2 3 .test .q .r8 .r8)) (testRR_step s2 F2.core.fr.live .r8 3)
      (fun _ _ => rfl)
    have R3 := (R1.append p2).append p3
    have hcf := chk_fail m stf.pos (scope m a) (f0 :: rest) hq P.chk (by rw [← hstop, ← hstart]; exact hbad)
    have e3 : Cc.e.eval s3.flags = decide (s.regs.get .r8 = 0) := by
      rw [fl3, ssz_value_level.e_logic, rg2, rg1]
    by_cases hl : q + 1 = (f0 :: rest).length
    · have hold3 : Cc.e.eval s3.flags = true := by rw [e3, decide_eq_true_iff]; exact hlast.mpr hl
      obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_jt F3 (j := 1167) (T := 2119) i1167_l (by decide)
        (by rw [offset_eq]; rfl) rp3 hold3
      rw [if_pos hl] at hcf
      exact h.pf_ref F4 (R3.append p4) (by omega) i2119_l i2124_l (by rw [offset_eq]; rfl) rp4 (by decide)
        (by decide) (PF.walk_spans_err h P.hF P.pass P.hfl P.hfirst hcf)
    · have hold3 : Cc.e.eval s3.flags = false := by
        rw [e3, decide_eq_false_iff_not]; exact fun h' => hl (hlast.mp h')
      obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_jf F3 (j := 1167) i1167_l rp3 hold3
      obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_jm F4 (j := 1173) (T := 2126) i1173_l (by decide)
        (by rw [offset_eq]; rfl) rp4
      rw [if_neg hl] at hcf
      exact h.pf_ref0 F5 ((R3.append p4).append p5) (by omega) i2126_l rp5 (by decide) (by decide)
        (PF.walk_spans_err h P.hF P.pass P.hfl P.hfirst hcf)
  · have hold : Cc.ae.eval s1.flags = true := by rw [hae, decide_eq_true_iff]; omega
    obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_jt F1 (j := 1162) (T := 1178) i1162_l (by decide)
      (by rw [offset_eq]; rfl) rp1 hold
    obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 1178) i1178_l rp2 rfl rfl
      (PF.safe_nil (accessOf_binRegReg s2 3 .test .q .r8 .r8)) (testRR_step s2 F2.core.fr.live .r8 3)
      (fun _ _ => rfl)
    have R3 := (R1.append p2).append p3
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
      exact done s4 V _ ⟨F4, rp4, P.hF, P.pass, P.hfl, P.hfirst, P.hP0,
        chk_all m stf.pos (scope m a) (f0 :: rest) (fun j hjl => hchk1 j (by omega) hjl), P.hoff,
        by rw [rg4, rs3]; exact hr14, by rw [rg4, rs3]; exact hrbp, P.l58, P.l60, P.l68⟩ (R3.append p4) (by omega)
    · have hold3 : Cc.e.eval s3.flags = false := by
        rw [e3, decide_eq_false_iff_not]; exact fun h' => hl (hlast.mp h')
      obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_jf F3 (j := 1181) i1181_l rp3 hold3
      obtain ⟨j, hj, hij, hvj, hfj, hr8⟩ := hnext hl
      obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_stR rs F4 (j := 1183) (len := 5) (d := 0x48) (by decide)
        i1183_l rp4
      obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_jm F5 (j := 1188) (T := 1097) i1188_l (by decide)
        (by rw [offset_eq]; rfl) rp5
      have rr : ∀ g, s6.regs.get g = s.regs.get g := fun g => by rw [rg6, rg5, rg4, rs3]
      refine go s6 _ _ j ⟨F6, rp6, P.hF, P.pass, P.hfl, P.hfirst, P.hP0, posF_next P.hP hj hij hvj hfj, hchk1, P.hoff,
        ?_, ?_, ?_, ?_, ?_, ?_⟩ ((((R3.append p4).append p5).append p6)) (by omega)
      · rw [rr]; exact hr14
      · rw [rr]; exact hrbp
      · simp only [upd_same]; rw [rg4, rs3]; exact hr8
      · simp [upd, P.l58]
      · simp [upd, P.l60]
      · simp [upd, P.l68]


set_option maxHeartbeats 16000000 in
/-- One span of label 47. -/
theorem pf_span_step (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val}
    {v : Nat} {stf st1 : DState} {f0 : TypeField} {rest : List TypeField} {i0 i q : Nat}
    (P : P47 e m a u V v stf st1 f0 rest i0 i q) {n : Nat} (hr : Reach e m a u n)
    (hn : n + 5 * (nd m a).length + 96 ≤ stepBound m a)
    (go : ∀ u' V' n' j, P47 e m a u' V' v stf st1 f0 rest i0 j (q + 1) → Reach e m a u' n' →
      n' ≤ n + 5 * (nd m a).length + 32 → Fin stepBound e m a)
    (done : ∀ u' V' n', P49 e m a u' V' v stf st1 f0 rest i0 → Reach e m a u' n' →
      n' ≤ n + 5 * (nd m a).length + 32 → Fin stepBound e m a) : Fin stepBound e m a := by
  have he := h.entry
  have hP := P.hP
  obtain ⟨hi, hvi, hfi⟩ := hP
  have hi2 : i < (nd m a).length := by rw [← PF.fsl_len]; exact hi
  have hq : q < (f0 :: rest).length := posF_lt P.hP
  obtain ⟨cnt, tr1, s1, hcnt, p1, F1, rp1, nout, o1⟩ := h.pf_ne ne1097 hk P.fs P.rip hi2 P.l48 P.l58 P.l68 P.rbp P.hoff
  have hsog := PF.fsl_get (m := m) (a := a) hi
  have hoffi := P.hoff i hi hvi
  obtain ⟨f, hf⟩ : ∃ f, (fsl m a)[i] = f := ⟨_, rfl⟩
  rw [hf] at hsog hoffi
  have hso : f.sszOffset = u64At m (fa m a i + 16) := by rw [hsog]; rfl
  obtain ⟨tr2, s2, p2, F2, rp2, x2, o2, fl2, mm2⟩ := h.pf_ldL F1 (j := 1143) (len := 5) (d := 0x48) (by decide)
    (dst := .rcx) (by decide) i1143_l rp1
  rw [P.l48] at x2
  have w3 := h.pf_recWord F2.cur hk hi2 16 (by omega)
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 1148) i1148_l rp2 rfl rfl
    (h.pf_safe_of (accessOf_load s2 4 .rdx .rcx 0x10#64)
      (fun k hk => Or.inr (by rw [x2, PF.nv_addl]; exact w3.2 k hk)))
    (movLoad_step s2 F2.core.fr.live .rdx .rcx 0x10#64 4) (rk (R := s2.regs) (by decide))
  have x3 : s3.regs.get .rdx = nv f.sszOffset := by
    rw [rg3, Regs.get_set_same, x2, PF.nv_addl, w3.1, hso]
  have ha4 := h.pf_addr F3.core 0x58
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 1152) i1152_l rp3 rfl rfl
    (h.pf_safe_of (accessOf_addRMd s3 5 .rdx .rsp 0x58#64)
      (fun k hk => by rw [ha4]; exact h.pf_safeLoc F3.core 0x58 (by omega) false k hk))
    (addRMd_step s3 F3.core.fr.live .rdx .rsp 0x58#64 5) (rk (R := s3.regs) (by decide))
  have x4 : s4.regs.get .rdx = nv (stf.pos + f.sszOffset) := by
    rw [rg4, Regs.get_set_same, x3, ha4, F3.loc 0x58 (by decide), P.l58, ← BitVec.ofNat_add, Nat.add_comm]
  have w5 := h.pf_enc32 F4.cur hoffi
  obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op F4 (j := 1157) i1157_l rp4 rfl rfl
    (h.pf_safe_of (accessOf_loadD s4 2 .rdx .rdx 0x0#64)
      (fun k hk => Or.inr (by rw [x4, BitVec.add_zero]; exact w5.2 k hk)))
    (movLoadD_step s4 F4.core.fr.live .rdx .rdx 0x0#64 2) (rk (R := s4.regs) (by decide))
  have x5 : s5.regs.get .rdx = nv (u32At m (stf.pos + f.sszOffset)) := by
    rw [rg5, Regs.get_set_same, x4, BitVec.add_zero, w5.1]
    exact PF.and_mask32 _ (PF.u32_lt _ _)
  have o5 : ∀ g, g ≠ .rcx → g ≠ .rdx → s5.regs.get g = s1.regs.get g := fun g h1 h2 => by
    rw [rg5, rk_other h2, rg4, rk_other h2, rg3, rk_other h2, o2 g h1]
  have R5 : Reach e m a s5 (n + cnt + 1 + 1 + 1 + 1) := (((hr.append p1).append p2).append p3).append p4 |>.append p5
  have eS : (f0 :: rest)[q] = f := by rw [posF_get P.hP hq hi, hf]
  have hstart : u32At m (stf.pos + f.sszOffset) = u32At m (stf.pos + (f0 :: rest)[q].sszOffset) := by
    rw [eS]
  have hs64 : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hr14 : s5.regs.get .r14 = nv v := by rw [o5 .r14 (by decide) (by decide), o1 .r14 (by decide) (by decide), P.r14]
  have hrbp : s5.regs.get .rbp = nv (scope m a) := by
    rw [o5 .rbp (by decide) (by decide), o1 .rbp (by decide) (by decide), P.rbp]
  rcases nout with ⟨j, hj, hij, hvj, hfj, r8, r9⟩ | ⟨hall, r8, r9⟩
  · have hlt := posF_lt (posF_next P.hP hj hij hvj hfj)
    have hfaj := PF.fa_ge he j
    have hfj64 : fa m a j < 2 ^ 64 := by
      have hjl : j < (nd m a).length := by rw [← PF.fsl_len]; exact hj
      have := PF.fa_lt_end he hk hjl; have := (PF.fend he hk).1; omega
    have r8' : s5.regs.get .r8 = nv (fa m a j) := by rw [o5 .r8 (by decide) (by decide), r8]
    have r9' : s5.regs.get .r9 = nv (u32At m (stf.pos + (fsl m a)[j].sszOffset)) := by
      rw [o5 .r9 (by decide) (by decide), r9]
    refine h.pf_span_tail rs P F5 hr14 hrbp rp5 (stop := u32At m (stf.pos + (fsl m a)[j].sszOffset))
      (start := u32At m (stf.pos + f.sszOffset)) r9' x5 hq hstart
      (PF.stop_found P.hP hj hij hvj hfj _ _).symm (by have := PF.u32_lt m (stf.pos + (fsl m a)[j].sszOffset); omega)
      (by have := PF.u32_lt m (stf.pos + f.sszOffset); omega) ?_ ?_ R5 (by omega)
      (fun u' V' n' j' P' R' hn' => go u' V' n' j' P' R' (by omega))
      (fun u' V' n' P' R' hn' => done u' V' n' P' R' (by omega))
    · constructor
      · intro h0; rw [r8'] at h0; exact absurd ((PF.nv_zero hfj64).mp h0) (by omega)
      · intro h1; omega
    · intro _; exact ⟨j, hj, hij, hvj, hfj, r8'⟩
  · have hlast := posF_last P.hP hall
    have r8' : s5.regs.get .r8 = 0 := by rw [o5 .r8 (by decide) (by decide), r8]
    have r9' : s5.regs.get .r9 = nv (scope m a) := by rw [o5 .r9 (by decide) (by decide), r9]
    refine h.pf_span_tail rs P F5 hr14 hrbp rp5 (stop := scope m a) (start := u32At m (stf.pos + f.sszOffset))
      r9' x5 hq hstart (PF.stop_none P.hP hall _ _).symm hs64
      (by have := PF.u32_lt m (stf.pos + f.sszOffset); omega) ?_ ?_ R5 (by omega)
      (fun u' V' n' j' P' R' hn' => go u' V' n' j' P' R' (by omega))
      (fun u' V' n' P' R' hn' => done u' V' n' P' R' (by omega))
    · constructor
      · intro _; exact hlast
      · intro _; exact r8'
    · intro hno; exact absurd hlast hno


/-- The spans loop, by the variable fields left. -/
theorem pf_spans_loop (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {v : Nat}
    {stf st1 : DState} {f0 : TypeField} {rest : List TypeField} {i0 : Nat} (C : Nat)
    (hC : 5 * (nd m a).length + 32 ≤ C) :
    ∀ r (u : Cpu) (V : Nat → Val) (n i q : Nat), (f0 :: rest).length - q = r + 1 →
      P47 e m a u V v stf st1 f0 rest i0 i q → Reach e m a u n → n + (r + 1) * C + 96 ≤ stepBound m a →
      (∀ u' V' n', P49 e m a u' V' v stf st1 f0 rest i0 → Reach e m a u' n' → n' ≤ n + (r + 1) * C →
        Fin stepBound e m a) → Fin stepBound e m a
  | 0, u, V, n, i, q, hr0, P, R, hb, done => by
    rw [Nat.zero_add, Nat.one_mul] at hb
    exact h.pf_span_step rs hk P R (by omega) (fun u' V' n' j P' R' hn' => absurd (posF_lt P'.hP) (by omega))
      (fun u' V' n' P' R' hn' => done u' V' n' P' R' (by rw [Nat.zero_add, Nat.one_mul]; omega))
  | r + 1, u, V, n, i, q, hr0, P, R, hb, done => by
    rw [Nat.succ_mul] at hb
    exact h.pf_span_step rs hk P R (by omega)
      (fun u' V' n' j P' R' hn' =>
        pf_spans_loop rs hk C hC r u' V' n' j (q + 1) (by omega) P' R' (by omega)
          (fun u'' V'' n'' P'' R'' hn'' => done u'' V'' n'' P'' R'' (by rw [Nat.succ_mul]; omega)))
      (fun u' V' n' P' R' hn' => done u' V' n' P' R' (by rw [Nat.succ_mul]; omega))

end Setup

end Ssz.X86_64.ssz_decode_value
