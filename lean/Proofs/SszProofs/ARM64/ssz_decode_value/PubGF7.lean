import SszProofs.ARM64.ssz_decode_value.PubGF6

/-!
Public trace, group F, label 44 (6208 to 6236) for two runs: `path44P : J46P → J288P → J44P`.

- `p44head`: 6208 to 6224 (the bytes read by pass 1, the frame words).
- `p44a`: 6224 with a variable field noted: to 6240. `p44b`, `p44c`: no variable field: the scope
  equals the bytes read (to 7052), or not (`SCOPE`, 7096).
- `P46`, `J46P`: the state at 6240 for two runs.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub.PF

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields decStep decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq step_fields)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The events of 6208 to 6220. -/
def ev44h (base sp S : BitVec 64) (cursor : Nat) : List Event :=
  [aev base 6208 sp false (BitVec.ofNat 64 cursor + 0#64), aev base 6212 sp false (S + BitVec.ofNat 64 168),
    pev base 6216 sp, aev base 6220 sp false (S + BitVec.ofNat 64 176)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- 6208 to 6224: X10 = `cursor.pos`, X11 = the start of the encoding, X12 = the bytes read, X13 = `fv`. -/
theorem p44head (he : entry m a) (A : Adm e m a) {v : Nat} {stf st : DState} {u : State} {evs : List Event}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 6208) (p : PS e m a v stf (nd m a).length st u) :
    ∃ w, Acc e m a u evs w (ev44h e.base (T0 e).sp (S0 e.state) a.cursor) ∧
      w.pc = e.base + BitVec.ofNat 64 6224 ∧
      w.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos ∧
      w.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos) ∧
      w.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fv m a (nd m a).length) ∧
      w.mem = u.mem ∧ (∀ j, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → w.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      PS e m a v stf (nd m a).length st w := by
  have hk := p.hF.1
  have hle : stf.pos ≤ st.pos := by rw [p.pos]; omega
  have h63 := e63 he
  have pe := p.pe
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret e) core.ctx pc (by decide) i6208 rfl (by decide)
    (by rw [core.x21]; exact cur_rd he A core.ctx)
  rw [core.x21] at s1 r1
  have v10 : u1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 st.pos := by rw [r1.val]; exact cur_pos_val p.cur
  obtain ⟨u2, s2, c2, r2⟩ := ld_loc A c1 r1.pc (by decide) i6212 rfl (by decide) (k := 168) (by omega)
  have v11 : u2.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos := by rw [r2.val, r1.mem]; exact p.l168
  obtain ⟨u3, s3, c3, r3⟩ := step_subr (ret := ret e) c2 r2.pc (by decide) i6216 rfl (by decide)
  have v12 : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos) := by
    rw [r3.val, r2.other 10#5 (by decide), v10, v11]
    bv_omega
  obtain ⟨u4, s4, c4, r4⟩ := ld_loc A c3 r3.pc (by decide) i6220 rfl (by decide) (k := 176) (by omega)
  have v13 : u4.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fv m a (nd m a).length) := by
    rw [r4.val, r3.mem, r2.mem, r1.mem]; exact p.l176
  have k4 : ∀ j, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j a1 a2 a3 a4 => by rw [r4.other _ a4, r3.other _ a3, r2.other _ a2, r1.other _ a1]
  have m4 : u4.mem = u.mem := by rw [r4.mem, r3.mem, r2.mem, r1.mem]
  have g4 := (good_cur he A (c := 0) (by omega) 6208 false).append ((good_loc A (c := 168) (by omega) 6212 false).append
    ((good_pev1 A 6216).append (good_loc A (c := 176) (by omega) 6220 false)))
  have core4 := (Acc.start core).ext (s1.trans (s2.trans (s3.trans s4))) c4 g4
    (fun j hj => k4 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun q _ => by rw [m4])
  refine ⟨u4, Acc.of_eq (by simp [ev44h]) core4, r4.pc, ?_, ?_, v13, m4, k4, ?_⟩
  · rw [r4.other _ (by decide), r3.other _ (by decide)]; exact v11
  · rw [r4.other _ (by decide)]; exact v12
  · exact PSx.keep he A p (fun j hj => k4 j (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [m4]) (fun q _ => by rw [m4])


/-- 6224 with a variable field noted (X13 is not 0): to 6240. -/
theorem p44a {u : State} {evs : List Event} (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6224) {fvv : Nat} (hz : fvv ≠ 0) (flt : fvv < 2 ^ 64)
    (x13 : u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 fvv) :
    ∃ w, Acc e m a u evs w [pev e.base 6224 (T0 e).sp] ∧ w.pc = e.base + BitVec.ofNat 64 6240 ∧
      w.mem = u.mem ∧ (∀ j, w.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  obtain ⟨u5, s5, c5, j5⟩ := step_cbnz_taken (ret := ret e) (d := 6240) core.ctx pc (by decide) i6224 (by decide)
    (show u.readReg64 (.gpr 13#5) ≠ 0#64 by
      rw [x13]; intro h; exact hz ((ofNat_eq_iff flt (by decide)).mp h))
  have a5 := (Acc.start core).ext s5 c5 (good_pev1 A 6224) (fun j _ => j5.regs j) (fun q _ => by rw [j5.mem])
  exact ⟨u5, Acc.of_eq (by simp) a5, j5.pc, j5.mem, j5.regs⟩

/-- The events of 6224 to 6236. -/
def ev44b (base sp : BitVec 64) : List Event :=
  [pev base 6224 sp, pev base 6228 sp, pev base 6232 sp, pev base 6236 sp]

/-- 6224 to 7052: no variable field, the scope is the bytes read. -/
theorem p44b (he : entry m a) (A : Adm e m a) {v : Nat} {stf st : DState} {u : State} {evs : List Event}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 6224)
    (p : PS e m a v stf (nd m a).length st u) (h0 : fv m a (nd m a).length = 0)
    (hsc : scope m a = st.pos - stf.pos)
    (x13 : u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fv m a (nd m a).length))
    (x12 : u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos)) :
    ∃ w, Acc e m a u evs w (ev44b e.base (T0 e).sp) ∧ w.pc = e.base + BitVec.ofNat 64 7052 ∧ CurAt m a w st ∧
      decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
        decFinish (slotRef m a) (.ok st) := by
  have hk := p.hF.1
  have hle : stf.pos ≤ st.pos := by rw [p.pos]; omega
  have pe := p.pe
  obtain ⟨u5, s5, c5, j5⟩ := step_cbnz_next (ret := ret e) core.ctx pc (by decide) i6224
    (show u.readReg64 (.gpr 13#5) = 0#64 by rw [x13, h0]; try rfl)
  obtain ⟨u6, s6, c6, f6⟩ := step_cmp (ret := ret e) c5 j5.pc (by decide) i6228
  have sclt : scope m a < 2 ^ 64 := u64_lt m _
  have e63 := pe_e63 he
  have hne : ConditionHolds .NE u6.pstate = !decide (scope m a = st.pos - stf.pos) := by
    rw [f6.pstate, ne_iff', j5.regs, j5.regs, p.x25, x12]
    simp only [ofNat_eq_iff sclt (show st.pos - stf.pos < 2 ^ 64 by omega)]
  have hfl := filter_nil he h0
  obtain ⟨u7, s7, c7, j7⟩ := step_bcond_next (ret := ret e) c6 f6.pc (by decide) i6232 (by rw [hne]; simp [hsc])
  obtain ⟨u8, s8, c8, j8⟩ := step_b (ret := ret e) (d := 7052) c7 j7.pc (by decide) i6236 (by decide)
  have m8 : u8.mem = u.mem := by rw [j8.mem, j7.mem, f6.mem, j5.mem]
  have a8 := (Acc.start core).ext (s5.trans (s6.trans (s7.trans s8))) c8
    ((good_pev1 A 6224).append ((good_pev1 A 6228).append ((good_pev1 A 6232).append (good_pev1 A 6236))))
    (fun j hj => by rw [j8.regs, j7.regs, f6.regs, j5.regs]) (fun q _ => by rw [m8])
  refine ⟨u8, Acc.of_eq (by simp [ev44b]) a8, j8.pc, p.cur.mem_eq m8, ?_⟩
  have hfe : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf = .ok st := by
    rw [fields_eq, pass_all p, hfl]; exact if_neg (fun h => h hsc)
  rw [step_fields p.hF, hfe]

/-- The events of a refused scope (6224 to 7100). -/
def ev44c (base sp : BitVec 64) : List Event :=
  [pev base 6224 sp, pev base 6228 sp, pev base 6232 sp, pev base 7096 sp, pev base 7100 sp]

/-- 6224 to 7100: no variable field, the scope is not the bytes read. -/
theorem p44c (he : entry m a) (A : Adm e m a) {v : Nat} {stf st : DState} {u : State} {evs : List Event}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 6224)
    (p : PS e m a v stf (nd m a).length st u) (h0 : fv m a (nd m a).length = 0)
    (hsc : ¬scope m a = st.pos - stf.pos)
    (x13 : u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fv m a (nd m a).length))
    (x12 : u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos)) :
    ErrOut e m a u evs (ev44c e.base (T0 e).sp) 2 := by
  have hk := p.hF.1
  have hle : stf.pos ≤ st.pos := by rw [p.pos]; omega
  have pe := p.pe
  obtain ⟨u5, s5, c5, j5⟩ := step_cbnz_next (ret := ret e) core.ctx pc (by decide) i6224
    (show u.readReg64 (.gpr 13#5) = 0#64 by rw [x13, h0]; try rfl)
  obtain ⟨u6, s6, c6, f6⟩ := step_cmp (ret := ret e) c5 j5.pc (by decide) i6228
  have sclt : scope m a < 2 ^ 64 := u64_lt m _
  have e63 := pe_e63 he
  have hne : ConditionHolds .NE u6.pstate = !decide (scope m a = st.pos - stf.pos) := by
    rw [f6.pstate, ne_iff', j5.regs, j5.regs, p.x25, x12]
    simp only [ofNat_eq_iff sclt (show st.pos - stf.pos < 2 ^ 64 by omega)]
  have hfl := filter_nil he h0
  obtain ⟨u7, s7, c7, j7⟩ := step_bcond_taken (ret := ret e) (d := 7096) c6 f6.pc (by decide) i6232 (by decide)
    (by rw [hne]; simp [hsc])
  have m7 : u7.mem = u.mem := by rw [j7.mem, f6.mem, j5.mem]
  have a7 := (Acc.start core).ext (s5.trans (s6.trans s7)) c7
    ((good_pev1 A 6224).append ((good_pev1 A 6228).append (good_pev1 A 6232)))
    (fun j hj => by rw [j7.regs, f6.regs, j5.regs]) (fun q _ => by rw [m7])
  have hfe : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf =
      .error Ssz.Status.SCOPE := by
    rw [fields_eq, pass_all p, hfl]; exact if_pos hsc
  have hw : wv m a = .error 2 := by rw [wv_fields p.hF, hfe]; rfl
  have := done_err_ev A a7 j7.pc (c := 2) (by simp [refusals]) hw
  exact ErrOut.of_eq (by simp [ev44c]) this

end

/-! ## Two runs -/

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The facts of both runs at 6240 (label 46): a variable field is noted. -/
structure P46 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (v : Nat) (stf st : DState)
    (u₁ : State) (evs₁ : List Event) (u₂ : State) (evs₂ : List Event) : Prop where
  c₁ : Core e₁ m₁ a u₁ evs₁
  c₂ : Core e₂ m₂ a u₂ evs₂
  pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 6240
  pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 6240
  p₁ : PS e₁ m₁ a v stf (nd m₁ a).length st u₁
  p₂ : PS e₂ m₂ a v stf (nd m₂ a).length st u₂
  nz₁ : fv m₁ a (nd m₁ a).length ≠ 0
  nz₂ : fv m₂ a (nd m₂ a).length ≠ 0
  x11₁ : u₁.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos
  x11₂ : u₂.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos
  x12₁ : u₁.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos)
  x12₂ : u₂.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos)
  x13₁ : u₁.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fv m₁ a (nd m₁ a).length)
  x13₂ : u₂.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fv m₂ a (nd m₂ a).length)

/-- 6240 (label 46) for two runs. -/
def J46P (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ u₁ evs₁ u₂ evs₂ v stf st, P46 e₁ e₂ m₁ m₂ a v stf st u₁ evs₁ u₂ evs₂ → RestTwo e₁ e₂ u₁ u₂

theorem path44P (p : Pr e₁ e₂ m₁ m₂ a) (j46 : J46P e₁ e₂ m₁ m₂ a) (j288 : J288P e₁ e₂ m₁ m₂ a) :
    J44P e₁ e₂ m₁ m₂ a := by
  intro u₁ evs₁ u₂ evs₂ v stf st P
  have rc := refAgree_of_pr p
  have hk := P.p₁.hF.1
  have hl₂ : (nd m₂ a).length = (nd m₁ a).length := by rw [rc.nd]
  obtain ⟨y₁, a₁, pc₁, x11₁, x12₁, x13₁, m₁', k₁, q₁⟩ := p44head p.he₁ p.A₁ P.c₁ P.pc₁ P.p₁
  obtain ⟨y₂, a₂, pc₂, x11₂, x12₂, x13₂, m₂', k₂, q₂⟩ := p44head p.he₂ p.A₂ P.c₂ P.pc₂ P.p₂
  have hL : ev44h e₂.base (T0 e₂).sp (S0 e₂.state) a.cursor = ev44h e₁.base (T0 e₁).sp (S0 e₁.state) a.cursor := by
    rw [p.base, T0sp_eq p, S0_eq' p]
  rw [hL] at a₂
  refine (Two.of_eq a₁.seg a₂.seg).rest ?_
  have hfv : fv m₂ a (nd m₂ a).length = fv m₁ a (nd m₁ a).length := by rw [hl₂]; exact fv_same p hk _
  have flt₁ := fv_lt p.he₁ hk (k := (nd m₁ a).length) fsl_len.symm.le
  have flt₂ := fv_lt p.he₂ P.p₂.hF.1 (k := (nd m₂ a).length) fsl_len.symm.le
  by_cases h0 : fv m₁ a (nd m₁ a).length = 0
  · have h0₂ : fv m₂ a (nd m₂ a).length = 0 := by rw [hfv]; exact h0
    by_cases hsc : scope m₁ a = st.pos - stf.pos
    · have hsc₂ : scope m₂ a = st.pos - stf.pos := by rw [rc.scope]; exact hsc
      obtain ⟨w₁, b₁, pcw₁, cur₁, hstep⟩ := p44b p.he₁ p.A₁ a₁.core pc₁ q₁ h0 hsc x13₁ x12₁
      obtain ⟨w₂, b₂, pcw₂, cur₂, -⟩ := p44b p.he₂ p.A₂ a₂.core pc₂ q₂ h0₂ hsc₂ x13₂ x12₂
      have hL' : ev44b e₂.base (T0 e₂).sp = ev44b e₁.base (T0 e₁).sp := by rw [p.base, T0sp_eq p]
      rw [hL'] at b₂
      refine (Two.of_eq b₁.seg b₂.seg).rest ?_
      exact j288 w₁ _ w₂ _ st hstep ⟨b₁.core, pcw₁, cur₁⟩ ⟨b₂.core, pcw₂, cur₂⟩
    · have hsc₂ : ¬scope m₂ a = st.pos - stf.pos := by rw [rc.scope]; exact hsc
      have e₁' := p44c p.he₁ p.A₁ a₁.core pc₁ q₁ h0 hsc x13₁ x12₁
      have e₂' := p44c p.he₂ p.A₂ a₂.core pc₂ q₂ h0₂ hsc₂ x13₂ x12₂
      exact err_pair p e₁' e₂' (by rw [p.base, T0sp_eq p])
  · have h0₂ : fv m₂ a (nd m₂ a).length ≠ 0 := by rw [hfv]; exact h0
    obtain ⟨w₁, b₁, pcw₁, mw₁, rw₁⟩ := p44a p.A₁ a₁.core pc₁ h0 flt₁ x13₁
    obtain ⟨w₂, b₂, pcw₂, mw₂, rw₂⟩ := p44a p.A₂ a₂.core pc₂ h0₂ flt₂ x13₂
    have hL' : [pev e₂.base 6224 (T0 e₂).sp] = [pev e₁.base 6224 (T0 e₁).sp] := by rw [p.base, T0sp_eq p]
    rw [hL'] at b₂
    refine (Two.of_eq b₁.seg b₂.seg).rest ?_
    exact j46 w₁ _ w₂ _ v stf st
      ⟨b₁.core, b₂.core, pcw₁, pcw₂,
        PSx.keep p.he₁ p.A₁ q₁ (fun j _ => rw₁ _) (fun q _ => by rw [mw₁]) (fun q _ => by rw [mw₁]),
        PSx.keep p.he₂ p.A₂ q₂ (fun j _ => rw₂ _) (fun q _ => by rw [mw₂]) (fun q _ => by rw [mw₂]),
        h0, h0₂, by rw [rw₁]; exact x11₁, by rw [rw₂]; exact x11₂, by rw [rw₁]; exact x12₁,
        by rw [rw₂]; exact x12₂, by rw [rw₁]; exact x13₁, by rw [rw₂]; exact x13₂⟩

end

end Ssz.ARM64.ssz_decode_value.Pub.PF
