import SszProofs.ARM64.ssz_decode_value.PathF47F

/-!
Group (f), label 49: the bodies loop (7608 to 7760).

- `bodies_loop`: from 7608 at the variable field `i` (number `k`), with the bodies before it done,
  to `Done`: `NEXT_END`, `body_prep`, `DE_CHILD` (`de_call`), the refusal (`cbnz x0`), the next
  field (`cbnz x28`) or the end (`b 8300`, `J288`).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState nodeRec fieldRecs fieldVariable decFixedPass decFields decFinish varSpans
  checkSpans decBodies decStep)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq fields_bodies step_fields)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Field record `i` with its bound named: in loop proofs `(fsl m a)[i]` runs `get_elem_tactic`, whose
`assumption` can time out comparing the bound with other hypotheses. -/
abbrev fR (m : Bytes) (a : Args) (i : Nat) (h : i < (fsl m a).length) : TypeField := (fsl m a)[i]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem var_call' {v : Nat} {stf s1 st : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok s1)
    {f0 : TypeField} {rest : List TypeField} (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ()) {i k : Nat}
    (hi : i < (fsl m a).length) (pf : PosF (fsl m a) (f0 :: rest) i k) {f : TypeField}
    (hf : (fsl m a)[i] = f)
    (hpre : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take k) s1 = .ok st) :
    DecCall (D m a) m (endAddr m a) (childFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a)
      f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩
      (stopOf m stf.pos (scope m a) (f0 :: rest) k - u32At m (stf.pos + f.sszOffset)) st := by
  subst hf
  exact var_call hF hpass hfl hfirst hchk hi pf hpre

theorem bod_step' {v : Nat} {stf s1 st : DState} {f0 : TypeField} {rest : List TypeField} {i k : Nat}
    (hi : i < (fsl m a).length) (pf : PosF (fsl m a) (f0 :: rest) i k) {f : TypeField}
    (hf : (fsl m a)[i] = f)
    (hpre : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take k) s1 = .ok st) :
    decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take (k + 1)) s1 =
      kid m a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩
        (stopOf m stf.pos (scope m a) (f0 :: rest) k - u32At m (stf.pos + f.sszOffset)) st := by
  subst hf
  exact bod_step hi pf hpre

theorem fa_pos64 (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    (fend : fa m a (nd m a).length < 2 ^ 64) {j : Nat} (hj : j < (nd m a).length) :
    0 < fa m a j ∧ fa m a j < 2 ^ 64 := by
  have h1 := fa_lt_end he hk hj
  have h2 := fa_ge he j
  omega

theorem bodies_loop (en : ErrNZ) (cs : CallStores) (ih : IHyp stB m a) (he : entry m a)
    (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    (j288 : J288 stB e m a) {v w : Nat} {stf s1 : DState} {f0 : TypeField} {rest : List TypeField}
    (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ())
    (hr : ∀ j (hjl : j < (f0 :: rest).length),
      ¬stopOf m stf.pos (scope m a) (f0 :: rest) j < u32At m (stf.pos + ((f0 :: rest)[j]).sszOffset)) :
    ∀ (n k i : Nat) (st : DState) (u : State) (evs : List Event), (f0 :: rest).length - k = n →
      Core e m a u evs → evs.length + ((nd m a).length - i) * (Cb m a + 40) + 64 ≤ stB m a →
      u.pc = e.base + BitVec.ofNat 64 7608 → LS e m a v stf s1 st w u →
      u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i) → PosF (fsl m a) (f0 :: rest) i k →
      decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take k) s1 = .ok st →
      Done e m a stB := by
  intro n
  induction n with
  | zero =>
    intro k i st u evs hn _ _ _ _ _ pf _
    have := posF_lt pf
    omega
  | succ n ihn =>
    intro k i st u evs hn core hT pc p x28 pf hpre
    have hil : i < (fsl m a).length := pf.1
    obtain ⟨f, hf⟩ : ∃ f, fR m a i hil = f := ⟨_, rfl⟩
    have hv : fieldVariable f = true := by rw [← hf]; exact pf.2.1
    have hkV := posF_lt pf
    have hiL : i < (nd m a).length := hil.trans_eq fsl_len
    obtain ⟨x, evs1, c1, pc1, m1, k1, v10, hcase⟩ := next_end he A fend ne6360 pf hk core pc x28 p
    have k1' : ∀ j : BitVec 5, j = 22#5 ∨ j = 25#5 ∨ j = 28#5 → x.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
      fun j hj => k1 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide)
    have p1 : LS e m a v stf s1 st w x := p.kp m1 (k1' _ (Or.inl rfl)) (k1' _ (Or.inr (Or.inl rfl)))
    have x28x : x.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i) := by
      rw [k1' _ (Or.inr (Or.inr rfl))]; exact x28
    have hsc : scope m a < 2 ^ 64 := u64_lt m _
    have hs64 := stopOf_lt64 m stf.pos (scope m a) (f0 :: rest) k hsc
    have hV : (f0 :: rest)[k] = f := (posF_get pf hkV hil).trans hf
    have hle : u32At m (stf.pos + f.sszOffset) ≤ stopOf m stf.pos (scope m a) (f0 :: rest) k := by
      have := hr k hkV
      rw [hV] at this
      omega
    -- the span of the iteration and the next field
    obtain ⟨d, hd1, hdL, hlen1, hcont⟩ : ∃ d, 1 ≤ d ∧ i + d ≤ (nd m a).length ∧ evs1.length ≤ evs.length + 6 * d + 4 ∧
        ((∃ j, PosF (fsl m a) (f0 :: rest) j (k + 1) ∧ j = i + d ∧
            x.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j)) ∨
          (k + 1 = (f0 :: rest).length ∧ x.readReg64 (.gpr 9#5) = 0#64 ∧ i + d = (nd m a).length)) := by
      rcases hcase with ⟨j, pj, hij, x9j, hl⟩ | ⟨hl, x90, hlen⟩
      · have hjl : j < (nd m a).length := pj.1.trans_eq fsl_len
        exact ⟨j - i, by omega, by omega, by omega, Or.inl ⟨j, pj, by omega, x9j⟩⟩
      · exact ⟨(nd m a).length - i, by omega, by omega, by omega, Or.inr ⟨hl, x90, by omega⟩⟩
    obtain ⟨b1, b2, b3⟩ := bud_d (nd m a).length i d (Cb m a) evs.length (stB m a) hd1 hdL hT
    obtain ⟨y, evs2, c2, pc2, hl2, x10y, x24y, x27y, l160, p2⟩ :=
      body_prep he A hk hil hf c1 pc1 p1 hv x28x v10 hs64 hle
    have hdc := var_call' p.hF p.pass hfl hfirst hchk hil pf hf hpre
    obtain ⟨g, evs3, cg, pcg, hl3, kept, fr, res⟩ :=
      de_call_any (j := f.node) (t := ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩)
        (sc := stopOf m stf.pos (scope m a) (f0 :: rest) k - u32At m (stf.pos + f.sszOffset))
        (st' := st) en cs he A ih c2 dc6460 pc2 (by decide) (by decide) i7744 (by decide) (by decide) (by decide)
        (by decide) x10y p2.x22
        (by show (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace; decide) x27y x24y
        p2.cur p2.so hdc
    have hl3 : evs3.length ≤ 10 + Cb m a := hl3
    have pcg' : g.pc = e.base + BitVec.ofNat 64 7748 := pcg
    revert res
    cases hR : kid m a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩
        (stopOf m stf.pos (scope m a) (f0 :: rest) k - u32At m (stf.pos + f.sszOffset)) st with
    | error c =>
      intro res
      obtain ⟨h0, hc0⟩ := res
      obtain ⟨f1, s1', c1', j1⟩ := step_cbnz_taken (ret := ret e) (d := 8460) cg.ctx pcg' (by decide) i7748
        (by decide)
        (show g.readReg64 (.gpr 0#5) ≠ 0#64 by
          intro h; apply hc0; rw [← h0]; show (g.readReg64 (.gpr 0#5)).toNat = 0; rw [h]; try rfl)
      have core' := cg.jump s1' c1' (good_pev1 A 7748) j1
      refine done_here core' j1.pc (by show (f1.readReg64 (.gpr 0#5)).toNat = c; rw [j1.regs]; exact h0) ?_ ?_
      · exact wv_bodies_err p.hF p.pass hfl hfirst hchk
          (bod_err (k := k + 1) (by rw [bod_step' hil pf hf hpre, hR]))
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    | ok st'' =>
      intro res
      obtain ⟨h0, cur'', so''⟩ := res
      obtain ⟨f1, s1', c1', j1⟩ := step_cbnz_next (ret := ret e) cg.ctx pcg' (by decide) i7748 h0
      have core1' := cg.jump s1' c1' (good_pev1 A 7748) j1
      -- 7752: X28 = [sp, #160]
      obtain ⟨f2, s2', c2', r2'⟩ := ld_loc A core1'.ctx j1.pc (by decide) i7752 rfl (by decide) (k := 160) (by omega)
      have core2' := core1'.reg s2' c2' (good_loc A (c := 160) (by omega) _ false) r2'
      have lg : g.mem.read64 (S0 e.state + 160#64) = x.readReg64 (.gpr 9#5) := by
        rw [← l160]
        exact read64_congr fun q hq => fr _ (by unfold Within; bv_omega)
      have v28 : f2.readReg64 (.gpr 28#5) = x.readReg64 (.gpr 9#5) := by
        rw [r2'.val, j1.mem]; exact lg
      have m2 : f2.mem = g.mem := by rw [r2'.mem, j1.mem]
      have p3 : LS e m a v stf s1 st'' w g :=
        LS.call p2 (fun j hj => by rcases hj with rfl | rfl <;> exact kept _ (by decide) (by decide)) fr cur'' so''
      have k2 : ∀ j : BitVec 5, j ≠ 28#5 → f2.readReg64 (.gpr j) = g.readReg64 (.gpr j) := fun j hj => by
        rw [r2'.other _ hj, j1.regs]
      have p4 : LS e m a v stf s1 st'' w f2 :=
        p3.kp m2 (k2 _ (by decide)) (k2 _ (by decide))
      have hbod : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take (k + 1)) s1 = .ok st'' := by
        rw [bod_step' hil pf hf hpre, hR]
      rcases hcont with ⟨j, pj, hj, x9j⟩ | ⟨hlast, x90, hdL'⟩
      · have hjl : j < (nd m a).length := pj.1.trans_eq fsl_len
        obtain ⟨hfa0, hfa64⟩ := fa_pos64 he hk fend hjl
        have x28j : f2.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a j) := by rw [v28, x9j]
        obtain ⟨f3, s3', c3', j3⟩ := step_cbnz_taken (ret := ret e) (d := 7608) core2'.ctx r2'.pc (by decide) i7756
          (by decide)
          (by show f2.readReg64 (.gpr 28#5) ≠ 0#64; rw [x28j]; intro h; have := (ofNat_eq_iff hfa64 (by decide)).mp h; omega)
        have core3' := core2'.jump s3' c3' (good_pev1 A 7756) j3
        have m3 : f3.mem = f2.mem := j3.mem
        have p5 : LS e m a v stf s1 st'' w f3 := p4.kp m3 (j3.regs _) (j3.regs _)
        have hn' : (f0 :: rest).length - (k + 1) = n := by rw [Nat.sub_succ, hn] <;> rfl
        refine ihn (k + 1) j st'' f3 _ hn' core3' ?_ j3.pc p5 (by rw [j3.regs]; exact x28j) pj hbod
        subst hj
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · have hall : decBodies (kid m a) v (varSpans m stf.pos (scope m a) (f0 :: rest)) s1 = .ok st'' := by
          have hlen : (varSpans m stf.pos (scope m a) (f0 :: rest)).length ≤ k + 1 := by rw [vs_len]; omega
          rw [List.take_of_length_le hlen] at hbod
          exact hbod
        obtain ⟨f3, s3', c3', j3⟩ := step_cbnz_next (ret := ret e) core2'.ctx r2'.pc (by decide) i7756
          (by show f2.readReg64 (.gpr 28#5) = 0#64; rw [v28, x90])
        have core3' := core2'.jump s3' c3' (good_pev1 A 7756) j3
        obtain ⟨f4, s4', c4', j4⟩ := step_b (ret := ret e) (d := 8300) core3'.ctx j3.pc (by decide) i7760 (by decide)
        have core4' := core3'.jump s4' c4' (good_pev1 A 7760) j4
        refine j288 f4 _ st'' core4' ?_ j4.pc (step_bodies_ok p.hF p.pass hfl hfirst hchk hall)
          (cur''.mem_eq (by rw [j4.mem, j3.mem, m2]))
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega

end

end Ssz.ARM64.ssz_decode_value
