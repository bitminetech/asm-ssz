import SszProofs.ARM64.ssz_decode_value.PathF47G

/-!
Group (f), label 47: the span checks (6260 to 6356).

- `spans_loop`: from 6260 at the variable field `i` (number `k`), the spans before it in order,
  to `Done`: `NEXT_END`, the start offset, the compare, a refusal (`OFFSET_PAST_SCOPE` at 7200,
  `OFFSET_UNORDERED` at 7208) or the next field (`b 6260`) or, after the last, label 49
  (`bodies_loop`).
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
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem spans_loop (en : ErrNZ) (cs : CallStores) (ih : IHyp stB m a) (he : entry m a)
    (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    (j288 : J288 stB e m a) {v w : Nat} {stf s1 : DState} {f0 : TypeField} {rest : List TypeField}
    (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = s1.pos - stf.pos) {i0 : Nat} (hw : w = fa m a i0)
    (pf0 : PosF (fsl m a) (f0 :: rest) i0 0) :
    ∀ (n k i : Nat) (u : State) (evs : List Event), (f0 :: rest).length - k = n →
      Core e m a u evs →
      evs.length + ((nd m a).length - i) * 19 + ((nd m a).length - i0) * (Cb m a + 40) + 80 ≤ stB m a →
      u.pc = e.base + BitVec.ofNat 64 6260 → LS e m a v stf s1 s1 w u →
      u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i) → PosF (fsl m a) (f0 :: rest) i k →
      (∀ j (hj : j < k) (hjl : j < (f0 :: rest).length),
        ¬stopOf m stf.pos (scope m a) (f0 :: rest) j < u32At m (stf.pos + ((f0 :: rest)[j]).sszOffset)) →
      Done e m a stB := by
  intro n
  induction n with
  | zero =>
    intro k i u evs hn _ _ _ _ _ pf _
    have := posF_lt pf
    omega
  | succ n ihn =>
    intro k i u evs hn core hT pc p x28 pf hall
    have hil : i < (fsl m a).length := pf.1
    obtain ⟨f, hf⟩ : ∃ f, fR m a i hil = f := ⟨_, rfl⟩
    have hfa : Ssz.Layout.fieldAt m (fa m a i) = f := (fsl_get hil).symm.trans hf
    have hv : fieldVariable f = true := by rw [← hf]; exact pf.2.1
    have hkV := posF_lt pf
    obtain ⟨x, evs1, c1, pc1, m1, k1, v10, hcase⟩ := next_end he A fend ne6260 pf hk core pc x28 p
    have k1' : ∀ j : BitVec 5, j = 22#5 ∨ j = 25#5 ∨ j = 28#5 → x.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
      fun j hj => k1 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide)
    have p1 : LS e m a v stf s1 s1 w x := p.kp m1 (k1' _ (Or.inl rfl)) (k1' _ (Or.inr (Or.inl rfl)))
    have x28x : x.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i) := by
      rw [k1' _ (Or.inr (Or.inr rfl))]; exact x28
    have hsc : scope m a < 2 ^ 64 := u64_lt m _
    have hs64 := stopOf_lt64 m stf.pos (scope m a) (f0 :: rest) k hsc
    have hV : (f0 :: rest)[k] = f := (posF_get pf hkV hil).trans hf
    have hu32 := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (stf.pos + f.sszOffset)
    obtain ⟨d, hd1, hdL, hlen1, hcont⟩ : ∃ d, 1 ≤ d ∧ i + d ≤ (nd m a).length ∧ evs1.length ≤ evs.length + 6 * d + 4 ∧
        ((∃ j, PosF (fsl m a) (f0 :: rest) j (k + 1) ∧ j = i + d ∧
            x.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j)) ∨
          (k + 1 = (f0 :: rest).length ∧ x.readReg64 (.gpr 9#5) = 0#64 ∧ i + d = (nd m a).length)) := by
      rcases hcase with ⟨j, pj, hij, x9j, hl⟩ | ⟨hl, x90, hlen⟩
      · have hjl : j < (nd m a).length := pj.1.trans_eq fsl_len
        exact ⟨j - i, by omega, by omega, by omega, Or.inl ⟨j, pj, by omega, x9j⟩⟩
      · have hiL : i < (nd m a).length := hil.trans_eq fsl_len
        exact ⟨(nd m a).length - i, by omega, by omega, by omega, Or.inr ⟨hl, x90, by omega⟩⟩
    -- 6316: X14 = ssz_offset of the field
    obtain ⟨ok2, val2, g2⟩ := frec he A hk (hil.trans_eq fsl_len) (c := 16) (by omega) 6316
    rw [← ofNat_add] at ok2 val2 g2
    obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1.ctx pc1 (by decide) i6316 rfl (by decide) x28x ok2
    have core2 := c1.reg s2 c2 g2 r2
    have v14 : u2.readReg64 (.gpr 14#5) = BitVec.ofNat 64 f.sszOffset := by
      rw [r2.val, val2, ← hfa] <;> rfl
    -- 6320: X11 = the start of the encoding
    obtain ⟨u3, s3, c3, r3⟩ := ld_loc A core2.ctx r2.pc (by decide) i6320 rfl (by decide) (k := 168) (by omega)
    have core3 := core2.reg s3 c3 (good_loc A (c := 168) (by omega) _ false) r3
    have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos := by rw [r3.val, r2.mem]; exact p1.l168
    -- 6324: X15 = the start of the span
    obtain ⟨hlo0, hhi0⟩ := off_in2 he p1 hil pf.2.1
    have hlo : pos m a ≤ stf.pos + f.sszOffset := by rw [← hf]; exact hlo0
    have hhi : stf.pos + f.sszOffset + 4 ≤ s1.pos := by rw [← hf]; exact hhi0
    obtain ⟨cr, vr, gr⟩ := pe_word he A core3.ctx hlo (by have := p1.pe; omega) 6324
    have ad : u3.readReg64 (.gpr 11#5) + (u3.readReg64 (.gpr 14#5) <<< 0) =
        BitVec.ofNat 64 (stf.pos + f.sszOffset) := by
      rw [r3.other 14#5 (by decide), v14, v11, BitVec.shiftLeft_zero, ofNat_add]
    obtain ⟨u4, s4, c4, r4⟩ := step_ldrw_reg (ret := ret e) core3.ctx r3.pc (by decide) i6324 rfl (by decide)
      (by rw [ad]; exact cr)
    rw [ad] at s4
    have v15 : u4.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (u32At m (stf.pos + f.sszOffset)) := by
      rw [r4.val, ad]; exact vr
    have core4 := core3.reg s4 c4 gr r4
    -- 6328: the compare
    obtain ⟨u5, s5, c5, f5⟩ := step_cmp (ret := ret e) core4.ctx r4.pc (by decide) i6328
    have core5 := core4.flag s5 c5 (good_pev1 A _) f5
    have x10_4 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stopOf m stf.pos (scope m a) (f0 :: rest) k) := by
      rw [r4.other 10#5 (by decide), r3.other 10#5 (by decide), r2.other 10#5 (by decide)]; exact v10
    have k5 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 14#5 → j ≠ 15#5 → u5.readReg64 (.gpr j) = x.readReg64 (.gpr j) :=
      fun j a11 a14 a15 => by rw [f5.regs, r4.other _ a15, r3.other _ a11, r2.other _ a14]
    have m5 : u5.mem = x.mem := by rw [f5.mem, r4.mem, r3.mem, r2.mem]
    have p5 : LS e m a v stf s1 s1 w u5 :=
      p1.kp m5 (k5 _ (by decide) (by decide) (by decide)) (k5 _ (by decide) (by decide) (by decide))
    have x9_5 : u5.readReg64 (.gpr 9#5) = x.readReg64 (.gpr 9#5) := k5 _ (by decide) (by decide) (by decide)
    have v10_5 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stopOf m stf.pos (scope m a) (f0 :: rest) k) := by
      rw [f5.regs]; exact x10_4
    have v15_5 : u5.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (u32At m (stf.pos + f.sszOffset)) := by
      rw [f5.regs]; exact v15
    have hcsiff : ConditionHolds .CS u5.pstate =
        decide (u32At m (stf.pos + f.sszOffset) ≤ stopOf m stf.pos (scope m a) (f0 :: rest) k) := by
      rw [f5.pstate, cs_iffF, x10_4, v15, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs64,
        Nat.mod_eq_of_lt (by omega)]
    by_cases hok : u32At m (stf.pos + f.sszOffset) ≤ stopOf m stf.pos (scope m a) (f0 :: rest) k
    · obtain ⟨u6, s6, c6, j6⟩ := step_bcond_taken (ret := ret e) (d := 6344) core5.ctx f5.pc (by decide) i6332
        (by decide) (by rw [hcsiff]; exact decide_eq_true hok)
      have core6 := core5.jump s6 c6 (good_pev1 A _) j6
      have m6 : u6.mem = u5.mem := j6.mem
      have p6 : LS e m a v stf s1 s1 w u6 := p5.kp m6 (j6.regs _) (j6.regs _)
      have hall' : ∀ j (hj : j < k + 1) (hjl : j < (f0 :: rest).length),
          ¬stopOf m stf.pos (scope m a) (f0 :: rest) j < u32At m (stf.pos + ((f0 :: rest)[j]).sszOffset) :=
        fun j hj hjl => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
          · exact hall j h hjl
          · subst h
            rw [hV]
            omega
      rcases hcont with ⟨j, pj, hj, x9j⟩ | ⟨hlast, x90, hdL'⟩
      · -- the next variable field
        have hjl : j < (nd m a).length := pj.1.trans_eq fsl_len
        obtain ⟨hfa0, hfa64⟩ := fa_pos64 he hk fend hjl
        have x9' : u6.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j) := by rw [j6.regs, x9_5]; exact x9j
        obtain ⟨u7, s7, c7, j7⟩ := step_cbz_next (ret := ret e) core6.ctx j6.pc (by decide) i6344
          (by rw [x9']; intro h; have := (ofNat_eq_iff hfa64 (by decide)).mp h; omega)
        have core7 := core6.jump s7 c7 (good_pev1 A _) j7
        obtain ⟨u8, s8, c8, r8⟩ := step_mov (ret := ret e) core7.ctx j7.pc (by decide) i6348 rfl (by decide)
        have core8 := core7.reg s8 c8 (good_pev1 A _) r8
        obtain ⟨u9, s9, c9, j9⟩ := step_b (ret := ret e) (d := 6260) core8.ctx r8.pc (by decide) i6352 (by decide)
        have core9 := core8.jump s9 c9 (good_pev1 A _) j9
        have x28_9 : u9.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a j) := by
          rw [j9.regs, r8.val, j7.regs, x9']
        have p9 : LS e m a v stf s1 s1 w u9 :=
          p6.kp (by rw [j9.mem, r8.mem, j7.mem]) (by rw [j9.regs, r8.other _ (by decide), j7.regs])
            (by rw [j9.regs, r8.other _ (by decide), j7.regs])
        have hn' : (f0 :: rest).length - (k + 1) = n := by rw [Nat.sub_succ, hn] <;> rfl
        refine ihn (k + 1) j u9 _ hn' core9 ?_ j9.pc p9 x28_9 pj hall'
        subst hj
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · -- the last: label 49
        have x9z : u6.readReg64 (.gpr 9#5) = 0#64 := by rw [j6.regs, x9_5]; exact x90
        obtain ⟨u7, s7, c7, j7⟩ := step_cbz_taken (ret := ret e) (d := 6356) core6.ctx j6.pc (by decide) i6344
          (by decide) x9z
        have core7 := core6.jump s7 c7 (good_pev1 A _) j7
        obtain ⟨u8, s8, c8, r8⟩ := ld_loc A core7.ctx j7.pc (by decide) i6356 rfl (by decide) (k := 176) (by omega)
        have core8 := core7.reg s8 c8 (good_loc A (c := 176) (by omega) _ false) r8
        have x28_8 : u8.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i0) := by
          have h176 := p6.l176
          rw [hw] at h176
          rw [r8.val, j7.mem]; exact h176
        have p8 : LS e m a v stf s1 s1 w u8 :=
          p6.kp (by rw [r8.mem, j7.mem]) (by rw [r8.other _ (by decide), j7.regs])
            (by rw [r8.other _ (by decide), j7.regs])
        have hr_all : ∀ j (hjl : j < (f0 :: rest).length),
            ¬stopOf m stf.pos (scope m a) (f0 :: rest) j < u32At m (stf.pos + ((f0 :: rest)[j]).sszOffset) :=
          fun j hjl => hall' j (by omega) hjl
        have hchk := chk_all m stf.pos (scope m a) (f0 :: rest) hr_all
        refine bodies_loop en cs ih he A fend hk j288 hfl hfirst hchk hr_all _ 0 i0 s1 u8 _ rfl core8 ?_ r8.pc p8
          x28_8 pf0 (by simp [decBodies] <;> rfl)
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    · have hbad : stopOf m stf.pos (scope m a) (f0 :: rest) k < u32At m (stf.pos + f.sszOffset) := by
        omega
      obtain ⟨u6, s6, c6, j6⟩ := step_bcond_next (ret := ret e) core5.ctx f5.pc (by decide) i6332
        (by rw [hcsiff]; exact decide_eq_false hok)
      have core6 := core5.jump s6 c6 (good_pev1 A _) j6
      have hbad' : stopOf m stf.pos (scope m a) (f0 :: rest) k <
          u32At m (stf.pos + ((f0 :: rest)[k]).sszOffset) := by rw [hV]; exact hbad
      have hchk := chk_fail m stf.pos (scope m a) (f0 :: rest) hkV hall hbad'
      rcases hcont with ⟨j, pj, hj, x9j⟩ | ⟨hlast, x90, hdL'⟩
      · -- not the last: OFFSET_UNORDERED
        have hjl : j < (nd m a).length := pj.1.trans_eq fsl_len
        obtain ⟨hfa0, hfa64⟩ := fa_pos64 he hk fend hjl
        have hne : k + 1 ≠ (f0 :: rest).length := by have := posF_lt pj; omega
        have x9' : u6.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j) := by rw [j6.regs, x9_5]; exact x9j
        obtain ⟨u7, s7, c7, j7⟩ := step_cbz_next (ret := ret e) core6.ctx j6.pc (by decide) i6336
          (by rw [x9']; intro h; have := (ofNat_eq_iff hfa64 (by decide)).mp h; omega)
        have core7 := core6.jump s7 c7 (good_pev1 A _) j7
        obtain ⟨u8, s8, c8, j8⟩ := step_b (ret := ret e) (d := 7208) core7.ctx j7.pc (by decide) i6340 (by decide)
        have core8 := core7.jump s8 c8 (good_pev1 A _) j8
        refine done_unordered A core8 j8.pc ?_ ?_
        · exact wv_chk_err p.hF p.pass hfl hfirst (c := 8) (by rw [hchk, if_neg hne] <;> rfl)
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
      · -- the last: OFFSET_PAST_SCOPE
        have x9z : u6.readReg64 (.gpr 9#5) = 0#64 := by rw [j6.regs, x9_5]; exact x90
        obtain ⟨u7, s7, c7, j7⟩ := step_cbz_taken (ret := ret e) (d := 7200) core6.ctx j6.pc (by decide) i6336
          (by decide) x9z
        have core7 := core6.jump s7 c7 (good_pev1 A _) j7
        refine done_err A core7 j7.pc (c := 9) (by simp [refusals]) ?_ ?_
        · exact wv_chk_err p.hF p.pass hfl hfirst (c := 9) (by rw [hchk, if_pos hlast] <;> rfl)
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega

end

end Ssz.ARM64.ssz_decode_value
