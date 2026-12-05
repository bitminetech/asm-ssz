import SszProofs.X86_64.ssz_decode_value.PathF8
import SszProofs.X86_64.ssz_decode_value.PathA4

/-! Group (f) on x86-64: a fixed field of pass 1 with its child call (labels 42, 43).

- `childIn_fixed`, `childIn_var`: a child's stores are the caller's (`ChildIn`).
- `Setup.pf_after`: the state of the passes after the self call returned.
- `Setup.pf_testC`: `test %rax, %rax` on `Core` before checking the child's status.
- `Setup.pf_iter_fix`: a fixed field of pass 1, from 895 to 895 (or a child refusal). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {m : Bytes} {a : Args}

theorem PF.pass_ok_of_walk {v : Nat} {stf : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf) {fin : DState} (hw : walk m a = .ok fin) :
    ∃ st1, decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1 := by
  rw [walk_fields hF] at hw
  cases hp : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf with
  | ok st1 => exact ⟨st1, rfl⟩
  | error c =>
    rw [fields_err _ _ _ _ _ hp] at hw
    unfold decFinish at hw
    cases hw

/-- A fixed field's child stores are the caller's. -/
theorem childIn_fixed (he : Ssz.Contract.DecodeValue.entry m a) {v : Nat} {stf st : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf) {k : Nat} (hkl : k < (fsl m a).length)
    (hfv : fieldVariable (fsl m a)[k] = false)
    (hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take k) stf = .ok st) :
    ChildIn m a (fsl m a)[k].node ⟨v + (fsl m a)[k].memOffset, v, formPlace⟩
      (nodeRec (D m a) (fsl m a)[k].node).sszSize st := by
  intro hw r hkid p hp
  obtain ⟨fin, hfin, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a he hw
  have hwk : walk m a = .ok fin := by rw [walk_eq]; exact hfin
  have hnv : ¬ fieldVariable (fsl m a)[k] = true := by intro h'; rw [hfv] at h'; cases h'
  have pass1 : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take (k + 1)) stf = .ok r := by
    rw [pass_succ hkl hpass, if_neg hnv]; exact hkid
  obtain ⟨st1, hst1⟩ := PF.pass_ok_of_walk hF hwk
  obtain ⟨ws1, e1⟩ := PF.pass_grows v (fsl m a) stf (k + 1) pass1 hst1
  obtain ⟨ws2, e2⟩ := PF.walk_writes_ext hF hst1 hwk
  right
  refine ⟨hw, fin, hwk, ?_⟩
  obtain ⟨w, hwm, c1, c2⟩ := hp
  exact ⟨w, by rw [e2, e1, List.append_assoc]; exact List.mem_append_left _ hwm, c1, c2⟩

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The state of the passes after the self call returned and accepted. -/
theorem pf_after {u f : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat} {st' r : DState} {V : Nat → Val}
    (hs : FSt e m a u V st') (AC : AfterCall e m a u f J j t sc st') (hres : CurAt e m a f r) : FSt e m a f V r := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  refine ⟨AC.core, hres, fun d hd => ?_⟩
  have hd8 : d + 8 ≤ 168 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [← hs.loc d hd]
  apply load_congr
  intro j' hj
  have e1 : nv (rE e - 168 + d) + BitVec.ofNat 64 j' = nv (rE e - 168 + d + j') := by rw [← BitVec.ofNat_add]
  rw [e1]
  apply AC.frame
  · exact h.stack_nat _ (by omega) (by omega)
  · rw [h.sp_toNat, toNat_ofNat_lt (by omega)]; omega

/-- `test %rax, %rax` on `Core`. -/
theorem pf_testC {w : Cpu} (hc : Core e m a w) {j : Nat}
    (hl : listed dv j [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] = true) (pc : w.rip = pcOf dv e.link j) :
    ∃ tr s, DPiece e m a w s tr 1 ∧ Core e m a s ∧ s.rip = pcOf dv e.link (j + 3) ∧ s.regs = w.regs ∧
      s.mem = w.mem ∧ Cc.ne.eval s.flags = !decide (w.regs.get .rax = 0) := by
  have p := h.pf_piece hc hl pc rfl rfl (PF.safe_nil (accessOf_binRegReg w 3 .test .q .rax .rax))
  rw [testRR_step w hc.fr.live .rax 3] at p
  refine ⟨_, _, p, Core.same hc rfl hc.fr.live (by rw [p.run.df]; exact hc.fr.df) rfl rfl rfl rfl, ?_, rfl, rfl, ?_⟩
  · show w.rip + _ = _; rw [pc, pcOf_next]
  · exact ssz_get_generalized_index.ne_logic _ _ _

set_option maxHeartbeats 16000000 in
/-- A fixed field of pass 1 with its child call: from 895 with `k` fields done to 895 with `k + 1`. -/
theorem pf_iter_fix (rs : RegionOffStack e m a) (ih : IH stepBound m a)
    (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val} {v : Nat} {stf st : DState} {k : Nat}
    (P : P41 e m a u V v stf k st) (hkl : k < (fsl m a).length) (hfv : fieldVariable (fsl m a)[k] = false)
    {n : Nat} (hr : Reach e m a u n) (hn : n + 2 ^ (72 * rank m a) + 64 ≤ stepBound m a)
    (go : ∀ u' V' n' st', P41 e m a u' V' v stf (k + 1) st' → Reach e m a u' n' →
      n' ≤ n + 2 ^ (72 * rank m a) + 24 → Fin stepBound e m a) : Fin stepBound e m a := by
  have he := h.entry
  have hkl2 : k < (nd m a).length := by rw [← PF.fsl_len]; exact hkl
  have hfa := PF.fsl_get (m := m) (a := a) hkl
  have hj := (PF.ffacts he hk hkl).1
  have hz := (PF.ffacts he hk hkl).2.1
  have hpassk := pass_succ hkl P.pass
  have top : TopCall m a _ _ _ st := DecCall.fixedField v stf P.hF k hkl hfv st P.pass
  have cin := childIn_fixed he P.hF hkl hfv P.pass
  have hsum := PF.sum_succ (D m a) hkl
  have hfvs := fv_succ (m := m) (a := a) hkl
  -- 895 to 911, 919
  obtain ⟨tr1, s1, p1, F1, rp1, x1, o1, fl1⟩ := h.pf_f41_head hk P hkl
  generalize hf : (fsl m a)[k] = f at hj hz hfa hpassk top cin hsum hfvs fl1
  have hfv' : fieldVariable f = false := by rw [← hf]; exact hfv
  have hs : ¬ (nodeRec (D m a) f.node).sszSize = 0 := by
    rw [hfv'] at hz
    exact of_decide_eq_false hz.symm
  have hold : Cc.e.eval s1.flags = true := by
    rw [fl1]
    have h1 : ¬ (f.flags % 2 = 1) := fun h' => by
      have := (PF.fvar_iff _).mpr h'; rw [hfv'] at this; cases this
    rw [decide_eq_true_iff]; omega
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_jt F1 (j := 919) (T := 958) i919_l (by decide)
    (by rw [offset_eq]; rfl) rp1 hold
  have x2 : s2.regs.get .rcx = nv (fa m a k) := by rw [rg2, x1]
  have r14' : s2.regs.get .r14 = nv v := by rw [rg2, o1 .r14 (by decide), P.r14]
  have hfit := (Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he top).1
  obtain ⟨tr3, s3, V3, p3, CA, F3, a48, a58, a60, a68, rr3⟩ := h.pf_f42_setup rs hk (f := f) hfa hkl2 hj
    F2 rp2 x2 r14' top hfit
  obtain ⟨tr4, fS, k4, p4, hk4, AC⟩ := h.self_call rs ih (K := 2 ^ (72 * rank m a))
    (fun m' a' hlt => stepBound_child hlt) (J := 1014) (Or.inr (Or.inr (Or.inl rfl))) CA cin
  have R4 : Reach e m a fS (n + 4 + 1 + 14 + k4) := ((hr.append p1).append p2 |>.append p3).append p4
  have fc := AC.core
  have f14 : fS.regs.get .r14 = nv v := by
    rw [AC.regs .r14 (by simp [calleeSaved]), rr3 .r14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r14']
  have fbp : fS.regs.get .rbp = nv (scope m a) := by
    rw [AC.regs .rbp (by simp [calleeSaved]), rr3 .rbp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), rg2, o1 .rbp (by decide), P.rbp]
  have res := AC.res
  cases hkid : kid m a f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec (D m a) f.node).sszSize st with
  | error c =>
    rw [hkid] at res
    obtain ⟨hrax, hc64, hkeep⟩ := res
    have hc0 : c ≠ 0 := (Ssz.Proofs.Reference.DecodeRequests2.child_err m a _ _ _ _ c he top hkid).1
    obtain ⟨tr5, s5, p5, c5, rp5, rg5, mm5, f5⟩ := h.pf_testC fc i1019_l AC.rip
    have hold5 : Cc.ne.eval s5.flags = true := by
      rw [f5, hrax]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro c'; exact hc0 ((nv_eq_lit hc64 (by decide)).mp c')
    obtain ⟨tr6, s6, p6, c6, mm6, rg6, rp6⟩ :=
      h.pa_jcc_taken c5 i1022_l rp5 2131 (by decide) (by rw [offset_eq]; rfl) hold5
    have R6 := (R4.append p5).append p6
    have hwk := PF.walk_err_of_kid top hkid
    have hw0 := h.pf_measure hwk
    exact refuse_fin h R6 (by omega) c6.fr rp6 (by show KeepM e m a s6.mem; rw [mm6, mm5]; exact hkeep hw0) hc64
      (by rw [rg6, rg5]; exact hrax) hwk
  | ok r =>
    rw [hkid] at res
    obtain ⟨hrax, curf⟩ := res
    have Fa := h.pf_after F3 AC curf
    obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op Fa (j := 1019) i1019_l AC.rip rfl rfl
      (PF.safe_nil (accessOf_binRegReg fS 3 .test .q .rax .rax)) (testRR_step fS fc.fr.live .rax 3) (fun _ _ => rfl)
    have hold5 : Cc.ne.eval s5.flags = false := by
      rw [fl5, ssz_get_generalized_index.ne_logic, hrax]; rfl
    obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_jf F5 (j := 1022) i1022_l rp5 hold5
    obtain ⟨tr7, s7, p7, F7, rp7, rg7, fl7, mm7⟩ := h.pf_addL rs F6 (j := 1028) (len := 6) (d := 0x48) (by decide)
      (w := 0x20#64) i1028_l rp6
    obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_jm F7 (j := 1034) (T := 895) i1034_l (by decide)
      (by rw [offset_eq]; rfl) rp7
    have R8 := ((((R4.append p5).append p6).append p7).append p8)
    obtain ⟨hpos', hpe'⟩ := PF.fix_child (st'' := r) he P.hF hkl hfv P.pass (by rw [hf]; exact hkid)
    rw [hf] at hpos'
    have hnv : ¬ fieldVariable f = true := by intro h'; rw [hfv'] at h'; cases h'
    have rr : ∀ g, s8.regs.get g = fS.regs.get g := fun g => by rw [rg8, rg7, rg6, rg5]
    refine go s8 _ _ r ⟨F8, rp8, P.hF, by omega, ?_, ?_, hpe', ?_, ?_, ?_, ?_, ?_, ?_⟩ R8 (by omega)
    · rw [hpassk, if_neg hnv]; exact hkid
    · rw [hsum, ← Nat.add_assoc, ← P.pos]; exact hpos'
    · rw [rr]; exact f14
    · rw [rr]; exact fbp
    · simp only [upd_same]
      rw [a48, P.l48, PF.nv_addl, PF.fa_succ]
    · simp [upd, a58, P.l58]
    · have hf1 : fv m a (k + 1) = fv m a k := by rw [hfvs, if_neg (fun hh => hnv hh.2)]
      simp [upd, a60, P.l60, hf1]
    · simp [upd, a68, P.l68]

end Setup

end Ssz.X86_64.ssz_decode_value
