import SszProofs.X86_64.ssz_decode_value.PathF14

/-! Group (f) on x86-64: one body of label 49 (offsets 1200 to 1355).

- `PF.chk_inv`: accepted span checks have every span end at or after its start.
- `P491`: the state at 1200 before the body of the variable field number `bq`.
- `Setup.pf_body_iter`: `NEXT_END`, the child call at 1322 (`DecCall.varField`) and the step to the next
  variable field, or label 288 (`J1967`) after the last, or a child refusal. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err step_fields fields_eq)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem PF.chk_inv : ∀ (l : List (TypeField × Nat × Nat)), checkSpans l = .ok () →
    ∀ (k : Nat) (hk : k < l.length), ¬ l[k].2.2 < l[k].2.1
  | [], _, k, hk => absurd hk (by simp)
  | (f, a, b) :: rest, h, k, hk => by
    simp only [checkSpans] at h
    split at h
    · cases h
    · rename_i hab
      cases k with
      | zero => exact hab
      | succ k => exact PF.chk_inv rest h k (by simpa using hk)

/-- The state at 1200 before the body of the variable field number `bq`, in walk state `st'`. -/
structure P491 (e : Env) (m : Bytes) (a : Args) (u : Cpu) (V : Nat → Val) (v : Nat) (stf st1 : DState)
    (f0 : TypeField) (rest : List TypeField) (i bq : Nat) (st' : DState) : Prop where
  fs : FSt e m a u V st'
  rip : u.rip = pcOf dv e.link 1200
  hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf
  pass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1
  hfl : (fsl m a).filter fieldVariable = f0 :: rest
  hfirst : u32At m (stf.pos + f0.sszOffset) = st1.pos - stf.pos
  hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ()
  hP : PosF (fsl m a) (f0 :: rest) i bq
  hbod : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take bq) st1 = .ok st'
  hoff : ∀ j, ∀ hj : j < (fsl m a).length, fieldVariable (fsl m a)[j] = true →
    pos m a ≤ stf.pos + (fsl m a)[j].sszOffset ∧ stf.pos + (fsl m a)[j].sszOffset + 4 ≤ endAddr m a
  r14 : u.regs.get .r14 = nv v
  rbp : u.regs.get .rbp = nv (scope m a)
  l48 : V 0x48 = nv (fa m a i)
  l58 : V 0x58 = nv stf.pos
  l68 : V 0x68 = nv (fa m a (nd m a).length)

/-- What `NEXT_END` leaves, in terms of the span `q` of the variable fields `Vv`. -/
theorem PF.nout_facts {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a)
    (hk : (nd m a).kind = kindContainer) {stf : DState} {Vv : List TypeField} {i q : Nat}
    (hP : PosF (fsl m a) Vv i q) {s : Cpu} (nout : NEOut m a stf i s) :
    ∃ stop, stop < 2 ^ 64 ∧ s.regs.get .r9 = nv stop ∧ stop = stopOf m stf.pos (scope m a) Vv q ∧
      (s.regs.get .r8 = 0 ↔ q + 1 = Vv.length) ∧
      (¬ q + 1 = Vv.length → ∃ j, ∃ hj : j < (fsl m a).length, i < j ∧ fieldVariable (fsl m a)[j] = true ∧
        (∀ (l : Nat) (hl : l < (fsl m a).length), i < l → l < j → fieldVariable (fsl m a)[l] = false) ∧
        s.regs.get .r8 = nv (fa m a j)) := by
  have hs64 : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  rcases nout with ⟨j, hj, hij, hvj, hfj, r8, r9⟩ | ⟨hall, r8, r9⟩
  · have hlt := posF_lt (posF_next hP hj hij hvj hfj)
    have hfaj := PF.fa_ge he j
    have hjl : j < (nd m a).length := by rw [← PF.fsl_len]; exact hj
    have hfj64 : fa m a j < 2 ^ 64 := by
      have := PF.fa_lt_end he hk hjl; have := (PF.fend he hk).1; omega
    refine ⟨u32At m (stf.pos + (fsl m a)[j].sszOffset), by have := PF.u32_lt m (stf.pos + (fsl m a)[j].sszOffset); omega,
      r9, (PF.stop_found hP hj hij hvj hfj _ _).symm, ⟨fun h0 => ?_, fun h1 => by omega⟩, fun _ => ⟨j, hj, hij, hvj, hfj, r8⟩⟩
    rw [r8] at h0; exact absurd ((PF.nv_zero hfj64).mp h0) (by omega)
  · have hlast := posF_last hP hall
    exact ⟨scope m a, hs64, r9, (PF.stop_none hP hall _ _).symm, ⟨fun _ => hlast, fun _ => r8⟩,
      fun hno => absurd hlast hno⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 32000000 in
/-- One body: from 1200 to 1200 for the next variable field, or label 288 after the last. -/
theorem pf_body_iter (rs : RegionOffStack e m a) (ih : IH stepBound m a) (hk : (nd m a).kind = kindContainer)
    {u : Cpu} {V : Nat → Val} {v : Nat} {stf st1 st' : DState} {f0 : TypeField} {rest : List TypeField}
    {i bq : Nat} (P : P491 e m a u V v stf st1 f0 rest i bq st') (j1967 : J1967 stepBound e m a) {n : Nat}
    (hr : Reach e m a u n) (hn : n + 2 ^ (72 * rank m a) + 5 * (nd m a).length + 128 ≤ stepBound m a)
    (go : ∀ u' V' n' j st'', P491 e m a u' V' v stf st1 f0 rest j (bq + 1) st'' → Reach e m a u' n' →
      n' ≤ n + 2 ^ (72 * rank m a) + 5 * (nd m a).length + 64 → Fin stepBound e m a) : Fin stepBound e m a := by
  have he := h.entry
  have hP := P.hP
  obtain ⟨hi, hvi, hfi⟩ := hP
  have hi2 : i < (nd m a).length := by rw [← PF.fsl_len]; exact hi
  have hq : bq < (f0 :: rest).length := posF_lt P.hP
  have hq' : bq < (varSpans m stf.pos (scope m a) (f0 :: rest)).length := by rw [vs_len]; exact hq
  obtain ⟨cnt, tr1, s1, hcnt, p1, F1, rp1, nout, o1⟩ := h.pf_ne ne1200 hk P.fs P.rip hi2 P.l48 P.l58 P.l68 P.rbp P.hoff
  obtain ⟨stop, hstop64, hr9, hstopEq, hlast, hnext⟩ := PF.nout_facts he hk P.hP nout
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_stR rs F1 (j := 1246) (len := 5) (d := 0x50) (by decide)
    i1246_l rp1
  have e1 := vs_get m stf.pos (scope m a) (f0 :: rest) bq hq
  have hspan := PF.chk_inv _ P.hchk bq hq'
  rw [e1] at hspan
  have hoffi := P.hoff i hi hvi
  have hfa := PF.fsl_get (m := m) (a := a) hi
  have hj := (PF.ffacts he hk hi).1
  have hz := (PF.ffacts he hk hi).2.1
  have eS := posF_get P.hP hq hi
  have top := DecCall.varField (m := m) v stf st1 P.hF P.pass f0 rest P.hfl P.hfirst P.hchk bq hq' st' P.hbod
  have cin := childIn_var he P.hF P.pass P.hfl P.hfirst P.hchk hq' P.hbod
  have bs := PF.bod_succ hq' P.hbod
  rw [e1] at top cin bs
  dsimp only at top cin bs hspan
  rw [eS] at top cin bs hspan
  rw [← hstopEq] at top cin bs hspan
  generalize hfe : (fsl m a)[i] = f at hfa hj hz hvi hoffi top cin bs hspan
  have hzero : (nodeRec (D m a) f.node).sszSize = 0 := of_decide_eq_true (hz.symm.trans hvi)
  have hss : u32At m (stf.pos + f.sszOffset) ≤ stop := not_lt.mp hspan
  obtain ⟨⟨tb, tf, ts⟩, tpos, hpn⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he top
  have hfit : v + f.memOffset < 2 ^ 64 ∧ v < 2 ^ 64 ∧ formPlace < 2 ^ 64 ∧ stop - u32At m (stf.pos + f.sszOffset) < 2 ^ 64 :=
    ⟨(hpn (Or.inr hzero)).1, tb, tf, ts⟩
  have r9' : s2.regs.get .r9 = nv stop := by rw [rg2]; exact hr9
  have r14' : s2.regs.get .r14 = nv v := by rw [rg2, o1 .r14 (by decide) (by decide), P.r14]
  obtain ⟨tr3, s3, V3, p3, CA, F3, a48, a50, a58, a60, a68, rr3⟩ := h.pf_f49_setup rs hk (f := f) (stf := stf)
    hfa hi2 hj F2 rp2 r9' r14' (by simp [upd, P.l48]) (by simp [upd, P.l58]) hoffi hss hstop64 top hfit
  obtain ⟨tr4, fS, k4, p4, hk4, AC⟩ := h.self_call rs ih (K := 2 ^ (72 * rank m a))
    (fun m' a' hlt => stepBound_child hlt) (J := 1322) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) CA cin
  have R4 : Reach e m a fS (n + cnt + 1 + 18 + k4) := (((hr.append p1).append p2).append p3).append p4
  have fc := AC.core
  have f14 : fS.regs.get .r14 = nv v := by
    rw [AC.regs .r14 (by simp [calleeSaved]), rr3 .r14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r14']
  have fbp : fS.regs.get .rbp = nv (scope m a) := by
    rw [AC.regs .rbp (by simp [calleeSaved]), rr3 .rbp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), rg2, o1 .rbp (by decide) (by decide), P.rbp]
  have res := AC.res
  cases hkid : kid m a f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - u32At m (stf.pos + f.sszOffset)) st' with
  | error c =>
    rw [hkid] at res
    obtain ⟨hrax, hc64, hkeep⟩ := res
    have hc0 : c ≠ 0 := (Ssz.Proofs.Reference.DecodeRequests2.child_err m a _ _ _ _ c he top hkid).1
    obtain ⟨tr5, s5, p5, c5, rp5, rg5, mm5, f5⟩ := h.pf_testC fc i1327_l AC.rip
    have hold5 : Cc.ne.eval s5.flags = true := by
      rw [f5, hrax]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro c'; exact hc0 ((nv_eq_lit hc64 (by decide)).mp c')
    obtain ⟨tr6, s6, p6, c6, mm6, rg6, rp6⟩ :=
      h.pa_jcc_taken c5 i1330_l rp5 2131 (by decide) (by rw [offset_eq]; rfl) hold5
    have R6 := (R4.append p5).append p6
    have hwk := PF.walk_err_of_kid top hkid
    have hw0 := h.pf_measure hwk
    exact refuse_fin h R6 (by omega) c6.fr rp6 (by show KeepM e m a s6.mem; rw [mm6, mm5]; exact hkeep hw0) hc64
      (by rw [rg6, rg5]; exact hrax) hwk
  | ok r =>
    rw [hkid] at res
    obtain ⟨hrax, curf⟩ := res
    have Fa := h.pf_after F3 AC curf
    obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op Fa (j := 1327) i1327_l AC.rip rfl rfl
      (PF.safe_nil (accessOf_binRegReg fS 3 .test .q .rax .rax)) (testRR_step fS fc.fr.live .rax 3) (fun _ _ => rfl)
    have hold5 : Cc.ne.eval s5.flags = false := by
      rw [fl5, ssz_get_generalized_index.ne_logic, hrax]; rfl
    obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_jf F5 (j := 1330) i1330_l rp5 hold5
    obtain ⟨tr7, s7, p7, F7, rp7, x7, o7, fl7, mm7⟩ := h.pf_ldL F6 (j := 1336) (len := 5) (d := 0x50) (by decide)
      (dst := .rax) (by decide) i1336_l rp6
    obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_stR rs F7 (j := 1341) (len := 5) (d := 0x48) (by decide)
      i1341_l rp7
    obtain ⟨tr9, s9, p9, F9, rp9, rg9, fl9, mm9⟩ := h.pf_op F8 (j := 1346) i1346_l rp8 rfl rfl
      (PF.safe_nil (accessOf_binRegReg s8 3 .test .q .rax .rax)) (testRR_step s8 F8.core.fr.live .rax 3)
      (fun _ _ => rfl)
    have R9 := ((((R4.append p5).append p6).append p7).append p8).append p9
    have hr8 : s8.regs.get .rax = s1.regs.get .r8 := by
      rw [rg8, x7, a50]; simp [upd]
    have hne9 : Cc.ne.eval s9.flags = !decide (s1.regs.get .r8 = 0) := by
      rw [fl9, ssz_get_generalized_index.ne_logic, hr8]
    have bs' : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take (bq + 1)) st1 = .ok r := by
      rw [bs, hkid]
    have rr : ∀ g, g ≠ .rax → s9.regs.get g = fS.regs.get g := fun g hg => by
      rw [rg9, rg8, o7 g hg, rg6, rg5]
    by_cases hl : bq + 1 = (f0 :: rest).length
    · have hz0 : s1.regs.get .r8 = 0 := hlast.mpr hl
      have hold9 : Cc.ne.eval s9.flags = false := by rw [hne9, hz0]; rfl
      obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_jf F9 (j := 1349) i1349_l rp9 hold9
      obtain ⟨tr11, s11, p11, F11, rp11, rg11, fl11, mm11⟩ := h.pf_jm F10 (j := 1355) (T := 1994) i1355_l (by decide)
        (by rw [offset_eq]; rfl) rp10
      have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
          decFinish (slotRef m a) (.ok r) := by
        rw [step_fields P.hF (kid m a), PF.fields_bodies P.pass P.hfl P.hfirst P.hchk,
          ← List.take_of_length_le (l := varSpans m stf.pos (scope m a) (f0 :: rest)) (i := bq + 1)
            (by rw [vs_len]; omega), bs']
      exact j1967 s11 _ r (R9.append p10 |>.append p11) (by omega) F11.core rp11 hstep F11.cur
    · have hnz : ¬ s1.regs.get .r8 = 0 := fun h0 => hl (hlast.mp h0)
      have hold9 : Cc.ne.eval s9.flags = true := by rw [hne9, decide_eq_false hnz]; rfl
      obtain ⟨jj, hjj, hij, hvj, hfj, hr8j⟩ := hnext hl
      obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_jt F9 (j := 1349) (T := 1200) i1349_l (by decide)
        (by rw [offset_eq]; rfl) rp9 hold9
      have R10 := R9.append p10
      refine go s10 _ _ jj r ⟨F10, rp10, P.hF, P.pass, P.hfl, P.hfirst, P.hchk,
        posF_next P.hP hjj hij hvj hfj, bs', P.hoff, ?_, ?_, ?_, ?_, ?_⟩ R10 (by omega)
      · rw [rg10, rr .r14 (by decide), f14]
      · rw [rg10, rr .rbp (by decide), fbp]
      · simp only [upd_same]; rw [x7, a50]; simp [upd, hr8j]
      · simp [upd, a58, P.l58]
      · simp [upd, a68, P.l68]

end Setup

end Ssz.X86_64.ssz_decode_value
