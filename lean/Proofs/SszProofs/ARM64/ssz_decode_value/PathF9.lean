import SszProofs.ARM64.ssz_decode_value.PathF8

/-!
Group (f), label 44 (2500 to 2528): the bytes read by pass 1; with no variable field,
`SCOPE` unless they are the scope, else accepted (to 3344); with one, to label 46 (2532).

- `pass_all`, `filter_nil`: the walk side.
- `J46`: the state at 2532.
- `path44 : J46 → J288 → J44`.
- `fend_of`: the end pointer of the field records does not wrap (`fields_end_lt`).
- `PathF46`: label 46 from the group's hypotheses; `path_f_of`, `path_f` (for the `stB` of
  `Paths`) give `PathF` from it, `ErrNZ` and `CallStores`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq step_fields)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- 2532 (label 46): pass 1 done in state `st`, a variable field noted at `S0 + 176`. -/
def J46 (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs v stf st, Core e m a u evs → evs.length ≤ 144 + (nd m a).length * (Cb m a + 64) →
    u.pc = e.base + BitVec.ofNat 64 2532 → PS e m a v stf (nd m a).length st u → fv m a (nd m a).length ≠ 0 →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos →
    u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos) →
    u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fv m a (nd m a).length) → Done e m a stB

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem pass_all {v : Nat} {stf st : DState} {n : Nat} {u : State} (p : PSx e m a v stf (nd m a).length st n u) :
    decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st := by
  have h := p.pass
  rwa [← fsl_len, List.take_length] at h

theorem filter_nil (he : entry m a) (h0 : fv m a (nd m a).length = 0) : (fsl m a).filter fieldVariable = [] := by
  rcases fv_spec he (nd m a).length fsl_len.symm.le with ⟨_, hall⟩ | ⟨i, hi, _, _, hfv⟩
  · rw [List.filter_eq_nil_iff]
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    have := hall i (by rw [← fsl_len]; exact hi)
    simp [this]
  · have := fa_ge he i; omega

theorem path44 (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (he : entry m a) (A : Adm e m a)
    (j46 : J46 stB e m a) (j288 : J288 stB e m a) : J44 stB e m a := by
  intro u evs v stf st core hl pc p
  have hk := p.hF.1
  have hb := bud hB he hk
  have hle : stf.pos ≤ st.pos := by rw [p.pos]; omega
  have h63 := e63 he
  have pe := p.pe
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret e) core.ctx pc (by decide) i2500 rfl (by decide)
    (by rw [core.x21]; exact cur_rd he A core.ctx)
  rw [core.x21] at s1 r1
  have v10 : u1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 st.pos := by rw [r1.val]; exact cur_pos_val p.cur
  obtain ⟨u2, s2, c2, r2⟩ := ld_loc A c1 r1.pc (by decide) i2504 rfl (by decide) (k := 168) (by omega)
  have v11 : u2.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos := by rw [r2.val, r1.mem]; exact p.l168
  obtain ⟨u3, s3, c3, r3⟩ := step_subr (ret := ret e) c2 r2.pc (by decide) i2508 rfl (by decide)
  have v12 : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos) := by
    rw [r3.val, r2.other 10#5 (by decide), v10, v11]
    bv_omega
  obtain ⟨u4, s4, c4, r4⟩ := ld_loc A c3 r3.pc (by decide) i2512 rfl (by decide) (k := 176) (by omega)
  have v13 : u4.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fv m a (nd m a).length) := by
    rw [r4.val, r3.mem, r2.mem, r1.mem]; exact p.l176
  have k4 : ∀ j, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j a1 a2 a3 a4 => by rw [r4.other _ a4, r3.other _ a3, r2.other _ a2, r1.other _ a1]
  have m4 : u4.mem = u.mem := by rw [r4.mem, r3.mem, r2.mem, r1.mem]
  have g4 := (good_cur he A (c := 0) (by omega) 2500 false).append ((good_loc A (c := 168) (by omega) 2504 false).append
    ((good_pev1 A 2508).append (good_loc A (c := 176) (by omega) 2512 false)))
  have flt := fv_lt he hk (k := (nd m a).length) fsl_len.symm.le
  have keepC : ∀ {y : State}, (∀ j, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → y.readReg64 (.gpr j) = u.readReg64 (.gpr j)) →
      ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → y.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun h j hj => h j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
  by_cases h0 : fv m a (nd m a).length = 0
  · obtain ⟨u5, s5, c5, j5⟩ := step_cbnz_next (ret := ret e) c4 r4.pc (by decide) i2516
      (show u4.readReg64 (.gpr 13#5) = 0#64 by rw [v13, h0]; try rfl)
    obtain ⟨u6, s6, c6, f6⟩ := step_cmp (ret := ret e) c5 j5.pc (by decide) i2520
    have sclt : scope m a < 2 ^ 64 := u64_lt m _
    have hne : ConditionHolds .NE u6.pstate = !decide (scope m a = st.pos - stf.pos) := by
      rw [f6.pstate, ne_iff', j5.regs, j5.regs, k4 _ (by decide) (by decide) (by decide) (by decide), p.x25,
        r4.other _ (by decide), v12]
      simp only [ofNat_eq_iff sclt (show st.pos - stf.pos < 2 ^ 64 by omega)]
    have hfl := filter_nil he h0
    have k6 : ∀ j, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
      fun j a1 a2 a3 a4 => by rw [f6.regs, j5.regs, k4 j a1 a2 a3 a4]
    have m6 : u6.mem = u.mem := by rw [f6.mem, j5.mem, m4]
    by_cases hsc : scope m a = st.pos - stf.pos
    · obtain ⟨u7, s7, c7, j7⟩ := step_bcond_next (ret := ret e) c6 f6.pc (by decide) i2524 (by rw [hne]; simp [hsc])
      obtain ⟨u8, s8, c8, j8⟩ := step_b (ret := ret e) (d := 3344) c7 j7.pc (by decide) i2528 (by decide)
      have core8 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))) c8
        (g4.append ((good_pev1 A 2516).append ((good_pev1 A 2520).append ((good_pev1 A 2524).append
          (good_pev1 A 2528)))))
        (keepC fun j a1 a2 a3 a4 => by rw [j8.regs, j7.regs, k6 j a1 a2 a3 a4]) (fun q _ => by rw [j8.mem, j7.mem, m6])
      refine j288 u8 _ st core8 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j8.pc ?_
        (p.cur.mem_eq (by rw [j8.mem, j7.mem, m6]))
      have hfe : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf = .ok st := by
        rw [fields_eq, pass_all p, hfl]; exact if_neg (fun h => h hsc)
      rw [step_fields p.hF, hfe]
    · obtain ⟨u7, s7, c7, j7⟩ := step_bcond_taken (ret := ret e) (d := 3388) c6 f6.pc (by decide) i2524 (by decide)
        (by rw [hne]; simp [hsc])
      have core7 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))) c7
        (g4.append ((good_pev1 A 2516).append ((good_pev1 A 2520).append (good_pev1 A 2524))))
        (keepC fun j a1 a2 a3 a4 => by rw [j7.regs, k6 j a1 a2 a3 a4]) (fun q _ => by rw [j7.mem, m6])
      refine done_err A core7 j7.pc (c := 2) (by simp [refusals]) ?_
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      have hfe : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf =
          .error Ssz.Status.SCOPE := by
        rw [fields_eq, pass_all p, hfl]; exact if_pos hsc
      rw [wv_fields p.hF, hfe]; rfl
  · obtain ⟨u5, s5, c5, j5⟩ := step_cbnz_taken (ret := ret e) (d := 2532) c4 r4.pc (by decide) i2516 (by decide)
      (show u4.readReg64 (.gpr 13#5) ≠ 0#64 by rw [v13]; intro h; exact h0 ((ofNat_eq_iff flt (by decide)).mp h))
    have core5 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans s5)))) c5 (g4.append (good_pev1 A 2516))
      (keepC fun j a1 a2 a3 a4 => by rw [j5.regs, k4 j a1 a2 a3 a4]) (fun q _ => by rw [j5.mem, m4])
    refine j46 u5 _ v stf st core5 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j5.pc
      (PSx.keep he A p (fun j hj => by
        rw [j5.regs, k4 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
          (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)])
        (fun q _ => by rw [j5.mem, m4]) (fun q _ => by rw [j5.mem, m4])) h0
      (by rw [j5.regs, r4.other _ (by decide), r3.other _ (by decide)]; exact v11)
      (by rw [j5.regs, r4.other _ (by decide)]; exact v12) (by rw [j5.regs]; exact v13)

end


/-- Label 46 (2532 to 2804: `FIRST_OFFSET`, the span checks, the variable field bodies),
for every call of the group. -/
def PathF46 (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J288 stB e m a → J46 stB e m a

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The end pointer of a container's field records is below 2^64. -/
theorem fend_of (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) :
    fa m a (nd m a).length < 2 ^ 64 :=
  (Ssz.Proofs.Reference.DecodeRequests.fields_end_lt m a he _ (node_of he).1 hk).2.1

theorem path_f_of (en : ErrNZ) (cs : CallStores) (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a)
    (h46 : PathF46 stB) : PathF stB := by
  intro e m a he adm ih j288
  have A : Adm e m a := adm
  by_cases hk : (nd m a).kind = Ssz.Layout.kindContainer
  · exact head40 he A (pass1 en cs ih hB he A (fend_of he hk)
      (path44 hB he A (h46 e m a he adm ih j288) j288))
  · intro u evs v stf _ _ _ hF
    exact absurd hF.1 hk

end

/-- Group (f) for the instruction bound of `Paths`, from label 46. -/
theorem path_f (en : ErrNZ) (cs : CallStores) (h46 : PathF46 stB) : PathF stB :=
  path_f_of en cs (fun m a => stB_ge m a) h46

end Ssz.ARM64.ssz_decode_value
