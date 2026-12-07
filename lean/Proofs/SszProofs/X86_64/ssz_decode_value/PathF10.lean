import SszProofs.X86_64.ssz_decode_value.PathF9

/-! Group (f) on x86-64: pass 1 as a loop, and label 44 (offsets 895 to 1071).

- `Setup.pf_pass1`: pass 1 over the fields left, by induction; the continuation `done` gets the state
  at 895 with every field done (`P41` at `length`).
- `P46`: the state at 1072 (label 46): a variable field exists, RCX = the first variable record.
- `Setup.pf_l44`: 895 with every field done, to label 44: no variable field: the `SCOPE` refusal
  or label 288 (`J1967`); a variable field: label 46 (`P46`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err step_fields fields_eq)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem PF.nv_sub {x y : Nat} (hy : y ≤ x) (hx : x < 2 ^ 64) : nv x - nv y = nv (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hx, toNat_ofNat_lt (show y < 2 ^ 64 by omega),
    toNat_ofNat_lt (show x - y < 2 ^ 64 by omega)]
  omega

/-- A variable field exists: its record is the first variable one. -/
theorem PF.filter_first {fs : List TypeField} {i0 : Nat} (hi : i0 < fs.length) (hv : fieldVariable fs[i0] = true)
    (hb : ∀ (i : Nat) (h : i < fs.length), i < i0 → fieldVariable fs[i] = false) :
    fs.filter fieldVariable = fs[i0] :: (fs.drop (i0 + 1)).filter fieldVariable := by
  have e := filter_skip (fs := fs) i0 0 (by omega) (fun l hl _ h2 => hb l hl (by omega))
  rw [List.drop_zero, Nat.zero_add] at e
  rw [e, filter_drop_var hi hv]

theorem PF.fields_none {m : Bytes} {a : Args} {n : TypeNode} {v scope : Nat} {stf st1 : DState}
    (hp : decFixedPass (D m a) (kid m a) v (endAddr m a) (fieldRecs (D m a) n) stf = .ok st1)
    (hfl : (fieldRecs (D m a) n).filter fieldVariable = []) :
    decFields (D m a) m (kid m a) n v scope (endAddr m a) stf =
      (if scope ≠ st1.pos - stf.pos then .error Ssz.Status.SCOPE else .ok st1) := by
  rw [fields_eq, hp]; dsimp only; rw [hfl]

/-- The state at 1072 (label 46) after pass 1 ended in `st1`. -/
structure P46 (e : Env) (m : Bytes) (a : Args) (u : Cpu) (V : Nat → Val) (v : Nat) (stf st1 : DState) (i0 : Nat) :
    Prop where
  fs : FSt e m a u V st1
  rip : u.rip = pcOf dv e.link 1072
  hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf
  pass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1
  pos : st1.pos = stf.pos + (((fsl m a).take (nd m a).length).map (fw (D m a))).sum
  pe : st1.pos ≤ endAddr m a
  hi : i0 < (fsl m a).length
  hv : fieldVariable (fsl m a)[i0] = true
  hb : ∀ (i : Nat) (h : i < (fsl m a).length), i < i0 → fieldVariable (fsl m a)[i] = false
  rcx : u.regs.get .rcx = nv (fa m a i0)
  rax : u.regs.get .rax = nv (st1.pos - stf.pos)
  r14 : u.regs.get .r14 = nv v
  rbp : u.regs.get .rbp = nv (scope m a)
  l58 : V 0x58 = nv stf.pos
  l60 : V 0x60 = nv (fa m a i0)
  l68 : V 0x68 = nv (fa m a (nd m a).length)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Pass 1 as a loop. -/
theorem pf_pass1 (rs : RegionOffStack e m a) (ih : IH stepBound m a)
    (hk : (nd m a).kind = kindContainer) {v : Nat} {stf : DState} (d : Nat) :
    ∀ (u : Cpu) (V : Nat → Val) (n k : Nat) (st : DState), k + d = (nd m a).length →
      P41 e m a u V v stf k st → Reach e m a u n →
      n + d * (2 ^ (72 * rank m a) + 64) + 128 ≤ stepBound m a →
      (∀ u' V' n' st', P41 e m a u' V' v stf (nd m a).length st' → Reach e m a u' n' →
        n' ≤ n + d * (2 ^ (72 * rank m a) + 64) → Fin stepBound e m a) → Fin stepBound e m a := by
  induction d with
  | zero =>
    intro u V n k st hkd P hr hb done
    have hk' : k = (nd m a).length := by omega
    subst hk'
    exact done u V n st P hr (by omega)
  | succ d ihd =>
    intro u V n k st hkd P hr hb done
    have hKpos : 0 < 2 ^ (72 * rank m a) := Nat.two_pow_pos _
    have hkl : k < (fsl m a).length := by rw [PF.fsl_len]; omega
    rw [Nat.succ_mul] at hb
    by_cases hv : fieldVariable (fsl m a)[k] = true
    · exact h.pf_iter_var rs hk P hkl hv hr (by omega) (fun u' V' n' st' P' R' hn' =>
        ihd u' V' n' (k + 1) st' (by omega) P' R' (by omega)
          (fun u'' V'' n'' st'' P'' R'' hn'' => done u'' V'' n'' st'' P'' R'' (by rw [Nat.succ_mul]; omega)))
    · exact h.pf_iter_fix rs ih hk P hkl (Bool.eq_false_iff.mpr hv) hr (by omega)
        (fun u' V' n' st' P' R' hn' =>
          ihd u' V' n' (k + 1) st' (by omega) P' R' (by omega)
            (fun u'' V'' n'' st'' P'' R'' hn'' => done u'' V'' n'' st'' P'' R'' (by rw [Nat.succ_mul]; omega)))

set_option maxHeartbeats 16000000 in
/-- 895 with every field done to label 44. -/
theorem pf_l44 (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) (j1967 : J1967 stepBound e m a)
    {u : Cpu} {V : Nat → Val} {v : Nat} {stf st1 : DState} (P : P41 e m a u V v stf (nd m a).length st1) {n : Nat}
    (hr : Reach e m a u n) (hn : n + 64 ≤ stepBound m a)
    (go : ∀ u' V' n' i0, P46 e m a u' V' v stf st1 i0 → Reach e m a u' n' → n' ≤ n + 12 → Fin stepBound e m a) :
    Fin stepBound e m a := by
  have he := h.entry
  obtain ⟨fe1, fe2, fe3, fe4⟩ := PF.fend he hk
  have hend := PF.end_le he
  have hpe := P.pe
  have hs64 : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hstf : stf.pos ≤ st1.pos := by rw [P.pos]; omega
  have hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1 := by
    have hp := P.pass
    rw [List.take_of_length_le (by rw [PF.fsl_len])] at hp
    exact hp
  -- 895, 900, 905
  obtain ⟨tr1, s1, p1, F1, rp1, x1, o1, fl1, mm1⟩ := h.pf_ldL P.fs (j := 895) (len := 5) (d := 0x48) (by decide)
    (dst := .rcx) (by decide) i895_l P.rip
  rw [P.l48] at x1
  have ha2 := h.pf_addr F1.core 0x68
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := 900) i900_l rp1 rfl rfl
    (h.pf_safe_of (accessOf_binRM s1 5 .cmp .rcx .rsp 0x68#64)
      (fun k hk => by rw [ha2]; exact h.pf_safeLoc F1.core 0x68 (by omega) false k hk))
    (MerkleSteps.cmpRM_step s1 F1.core.fr.live .rcx .rsp 0x68#64 5) (fun _ _ => rfl)
  have hold3 : Cc.ae.eval s2.flags = true := by
    rw [fl2, ae_sub, ha2, F1.loc 0x68 (by decide), P.l68, x1, toNat_ofNat_lt fe1]
    simp
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_jt F2 (j := 905) (T := 1039) i905_l (by decide)
    (by rw [offset_eq]; rfl) rp2 hold3
  have o3 : ∀ g, g ≠ .rcx → s3.regs.get g = u.regs.get g := fun g hg => by rw [rg3, rg2, o1 g hg]
  -- 1039: rax := [r13]
  have w4 := h.pf_r13Word F3.core F3.cur
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 1039) i1039_l rp3 rfl rfl
    (h.pf_safe_of (accessOf_load s3 4 .rax .r13 0x0#64) (fun k hk => Or.inr (w4.2.1 k hk)))
    (movLoad_step s3 F3.core.fr.live .rax .r13 0x0#64 4) (rk (R := s3.regs) (by decide))
  have x4 : s4.regs.get .rax = nv st1.pos := by rw [rg4, Regs.get_set_same, w4.1]
  -- 1043: rax -= [SP + 0x58]
  have ha5 := h.pf_addr F4.core 0x58
  obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op F4 (j := 1043) i1043_l rp4 rfl rfl
    (h.pf_safe_of (accessOf_binRM s4 5 .sub .rax .rsp 0x58#64)
      (fun k hk => by rw [ha5]; exact h.pf_safeLoc F4.core 0x58 (by omega) false k hk))
    (subRM_step s4 F4.core.fr.live .rax .rsp 0x58#64 5) (rk (R := s4.regs) (by decide))
  have x5 : s5.regs.get .rax = nv (st1.pos - stf.pos) := by
    rw [rg5, Regs.get_set_same, x4, ha5, F4.loc 0x58 (by decide), P.l58]
    exact PF.nv_sub hstf (by omega)
  -- 1048: rcx := [SP + 0x60]
  obtain ⟨tr6, s6, p6, F6, rp6, x6, o6, fl6, mm6⟩ := h.pf_ldL F5 (j := 1048) (len := 5) (d := 0x60) (by decide)
    (dst := .rcx) (by decide) i1048_l rp5
  rw [P.l60] at x6
  have y6 : s6.regs.get .rax = nv (st1.pos - stf.pos) := by rw [o6 .rax (by decide), x5]
  -- 1053: test rcx, rcx
  obtain ⟨tr7, s7, p7, F7, rp7, rg7, fl7, mm7⟩ := h.pf_op F6 (j := 1053) i1053_l rp6 rfl rfl
    (PF.safe_nil (accessOf_binRegReg s6 3 .test .q .rcx .rcx)) (testRR_step s6 F6.core.fr.live .rcx 3)
    (fun _ _ => rfl)
  have hne : Cc.ne.eval s7.flags = !decide (nv (fv m a (nd m a).length) = 0) := by
    rw [fl7, ssz_get_generalized_index.ne_logic, x6]
  have hfvl := PF.fv_lt he hk (k := (nd m a).length) (by rw [PF.fsl_len])
  have R7 := (((((hr.append p1).append p2).append p3).append p4).append p5).append p6 |>.append p7
  have r14' : s7.regs.get .r14 = nv v := by
    rw [rg7, o6 .r14 (by decide), rg5, rk_other (by decide), rg4, rk_other (by decide), o3 .r14 (by decide),
      P.r14]
  have rbp' : s7.regs.get .rbp = nv (scope m a) := by
    rw [rg7, o6 .rbp (by decide), rg5, rk_other (by decide), rg4, rk_other (by decide), o3 .rbp (by decide),
      P.rbp]
  have hsp := PF.fv_spec he (nd m a).length (by rw [PF.fsl_len])
  by_cases hz : fv m a (nd m a).length = 0
  · -- no variable field
    have hz0 : nv (fv m a (nd m a).length) = 0 := by rw [hz]; rfl
    have hold : Cc.ne.eval s7.flags = false := by rw [hne, decide_eq_true hz0]; rfl
    obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_jf F7 (j := 1056) i1056_l rp7 hold
    have rbp8 : s8.regs.get .rbp = nv (scope m a) := by rw [rg8]; exact rbp'
    have rax8 : s8.regs.get .rax = nv (st1.pos - stf.pos) := by rw [rg8, rg7, y6]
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
    have R9 := (R7.append p8).append p9
    have hread : st1.pos - stf.pos < 2 ^ 64 := by omega
    have hne9 : Cc.ne.eval s9.flags = !decide (scope m a = st1.pos - stf.pos) := by
      have hdd : decide (nv (scope m a) = nv (st1.pos - stf.pos)) = decide (scope m a = st1.pos - stf.pos) :=
        decide_eq_decide.mpr (nv_eq_lit hs64 hread)
      rw [fl9, ssz_value_level.ne_sub, rbp8, rax8, hdd]
    have hwf : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
        decFinish (slotRef m a) (decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf) :=
      step_fields P.hF _
    have hfd : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf =
        (if scope m a ≠ st1.pos - stf.pos then .error Ssz.Status.SCOPE else .ok st1) := by
      exact PF.fields_none hpass hfl
    by_cases hsc : scope m a = st1.pos - stf.pos
    · have hold9 : Cc.ne.eval s9.flags = false := by rw [hne9]; simp [hsc]
      obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_jf F9 (j := 1061) i1061_l rp9 hold9
      obtain ⟨tr11, s11, p11, F11, rp11, rg11, fl11, mm11⟩ := h.pf_jm F10 (j := 1067) (T := 1994) i1067_l (by decide)
        (by rw [offset_eq]; rfl) rp10
      refine j1967 s11 _ st1 (R9.append p10 |>.append p11) (by omega) F11.core rp11 ?_ F11.cur
      rw [hwf, hfd, if_neg (fun h' => h' hsc)]
    · have hold9 : Cc.ne.eval s9.flags = true := by rw [hne9]; simp [hsc]
      obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_jt F9 (j := 1061) (T := 2028) i1061_l (by decide)
        (by rw [offset_eq]; rfl) rp9 hold9
      have hwk : walk m a = .error Ssz.Status.SCOPE := by
        rw [walk_fields P.hF, hfd, if_pos hsc]; rfl
      exact h.pf_ref F10 (R9.append p10) (by omega) i2028_l i2033_l (by rw [offset_eq]; rfl) rp10 (by decide)
        (by decide) hwk
  · -- a variable field: label 46
    have hold : Cc.ne.eval s7.flags = true := by
      rw [hne]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact fun h' => hz ((PF.nv_zero hfvl).mp h')
    obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_jt F7 (j := 1056) (T := 1072) i1056_l (by decide)
      (by rw [offset_eq]; rfl) rp7 hold
    obtain ⟨i0, hi0, hv0, hb0, hfv⟩ : ∃ i0, ∃ hi : i0 < (fsl m a).length, fieldVariable (fsl m a)[i0] = true ∧
        (∀ (i : Nat) (h : i < (fsl m a).length), i < i0 → fieldVariable (fsl m a)[i] = false) ∧
        fv m a (nd m a).length = fa m a i0 := by
      rcases hsp with ⟨h0, _⟩ | ⟨i, hi, hv, hb, hfv⟩
      · exact absurd h0 hz
      · exact ⟨i, by rw [PF.fsl_len]; omega, hv, fun i' h' hlt => hb i' hlt, hfv⟩
    have R8 := R7.append p8
    refine go s8 _ _ i0 ⟨F8, rp8, P.hF, hpass, P.pos, P.pe, hi0, hv0, hb0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ R8 (by omega)
    · rw [rg8, rg7, x6, hfv]
    · rw [rg8, rg7, y6]
    · rw [rg8]; exact r14'
    · rw [rg8]; exact rbp'
    · exact P.l58
    · rw [P.l60, hfv]
    · exact P.l68

end Setup

end Ssz.X86_64.ssz_decode_value
