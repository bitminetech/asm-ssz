import SszProofs.ARM64.ssz_decode_value.PubGF1

/-!
Public trace, group F, pass 1 (labels 41): the variable field iteration for two runs.

- `ev41`: the five events of `head41` (7316 to 7332), `head41S` with the segment.
- `var_pre`: 7316 to 7348 for a variable field (the first variable field is noted at `S0 + 176`).
- `var_tailS`: 7348 to 7316, or the refusal `TRUNCATED` (8352).
- `Acc.trans`, `ErrOut.trans`, `AtOut.trans`: composing a segment with the rest.
- `iterVarP`: one iteration of pass 1 on a variable field, for two runs (continuation `next`).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub.PF

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeField)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields decStep decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem Acc.trans {u₀ u w : State} {evs₀ L L' : List Event} (h : Acc e m a u₀ evs₀ u L)
    (h' : Acc e m a u (evs₀ ++ L) w L') : Acc e m a u₀ evs₀ w (L ++ L') :=
  ⟨by rw [← List.append_assoc]; exact h'.core, h.seg.trans h'.seg⟩

theorem ErrOut.of_eq {u₀ : State} {evs₀ L L' : List Event} {c : Nat} (h : L = L')
    (x : ErrOut e m a u₀ evs₀ L c) : ErrOut e m a u₀ evs₀ L' c := by subst h; exact x

theorem AtOut.of_eq {u₀ : State} {evs₀ L L' : List Event} {st : DState} (h : L = L')
    (x : AtOut e m a u₀ evs₀ L st) : AtOut e m a u₀ evs₀ L' st := by subst h; exact x

theorem ErrOut.trans {u₀ u : State} {evs₀ L L' : List Event} {c : Nat} (h : Acc e m a u₀ evs₀ u L)
    (h' : ErrOut e m a u (evs₀ ++ L) L' c) : ErrOut e m a u₀ evs₀ (L ++ L') c := by
  obtain ⟨v, s, d⟩ := h'
  exact ⟨v, h.seg.trans s, by rw [← List.append_assoc]; exact d⟩

theorem AtOut.trans {u₀ u : State} {evs₀ L L' : List Event} {st : DState} (h : Acc e m a u₀ evs₀ u L)
    (h' : AtOut e m a u (evs₀ ++ L) L' st) : AtOut e m a u₀ evs₀ (L ++ L') st := by
  obtain ⟨v, s, d⟩ := h'
  exact ⟨v, h.seg.trans s, by rw [← List.append_assoc]; exact d⟩

end

/-- The events of `head41` (7316 to 7332) for the record at `fk`. -/
def ev41 (base sp S : BitVec 64) (fk : Nat) : List Event :=
  [aev base 7316 sp false (S + BitVec.ofNat 64 184), pev base 7320 sp, pev base 7324 sp,
    aev base 7328 sp false (BitVec.ofNat 64 fk + BitVec.ofNat 64 24), pev base 7332 sp]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- 7316 to 7332 for field `k < length`: at 7336 (variable) or 7376 (fixed), X10 = flags. -/
theorem head41S (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k n : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 7316) (p : PSx e m a v stf k st n u) (hkl : k < (nd m a).length) :
    ∃ w, Acc e m a u evs w (ev41 e.base (T0 e).sp (S0 e.state) (fa m a k)) ∧
      w.pc = e.base + BitVec.ofNat 64 (if fieldVariable ((fsl m a)[k]'(by rw [fsl_len]; exact hkl)) then 7336 else 7376) ∧
      w.mem = u.mem ∧ (∀ j, j ≠ 10#5 → w.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  have hk := p.hF.1
  have hlt := fa_lt_end he hk hkl
  obtain ⟨u1, s1, c1, r1⟩ := ld_loc A core.ctx pc (by decide) i7316 rfl (by decide) (k := 184) (by omega)
  obtain ⟨u2, s2, c2, f2⟩ := step_cmp (ret := ret e) c1 r1.pc (by decide) i7320
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next (ret := ret e) c2 f2.pc (by decide) i7324
    (by rw [f2.pstate, cs_iffF, r1.val, r1.other _ (by decide), p.x28, p.l184, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt fend, Nat.mod_eq_of_lt (by omega)]
        simp only [decide_eq_false_iff_not]; omega)
  obtain ⟨ok, val, g⟩ := frec he A hk hkl (c := 24) (by omega) 7328
  rw [← ofNat_add] at ok val g
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret e) c3 j3.pc (by decide) i7328 rfl (by decide)
    (by rw [j3.regs, f2.regs, r1.other _ (by decide)]; exact p.x28) ok
  have hkl' : k < (fsl m a).length := by rw [fsl_len]; exact hkl
  have hflag : u64At m (fa m a k + 24) = ((fsl m a)[k]'hkl').flags := by rw [fsl_get]; rfl
  have k4 : ∀ j, j ≠ 10#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r4.other _ hj, j3.regs, f2.regs, r1.other _ hj]
  have m4 : u4.mem = u.mem := by rw [r4.mem, j3.mem, f2.mem, r1.mem]
  have lsb : (u4.readReg64 (.gpr 10#5)).getLsbD 0 = fieldVariable ((fsl m a)[k]'hkl') := by
    rw [r4.val, val, hflag, BitVec.getLsbD_ofNat]
    simp [Nat.testBit_zero, fieldVariable]
  have g5 := (good_loc A (c := 184) (by omega) 7316 false).append ((good_pev1 A 7320).append ((good_pev1 A 7324).append
    (g.append (good_pev1 A 7332))))
  by_cases hv : fieldVariable ((fsl m a)[k]'hkl') = true
  · obtain ⟨u5, s5, c5, j5⟩ := step_tbz_next (ret := ret e) c4 r4.pc (by decide) i7332 (by rw [lsb]; exact hv)
    refine ⟨u5, ?_, by rw [j5.pc, if_pos hv], by rw [j5.mem, m4], fun j hj => by rw [j5.regs, k4 j hj]⟩
    have := (Acc.start core).ext (s1.trans (s2.trans (s3.trans (s4.trans s5)))) c5 g5
      (fun j hj => by rw [j5.regs, k4 j (by rcases hj with rfl | rfl | rfl <;> decide)])
      (fun q _ => by rw [j5.mem, m4])
    exact Acc.of_eq (by simp [ev41]) this
  · obtain ⟨u5, s5, c5, j5⟩ := step_tbz_taken (ret := ret e) (d := 7376) c4 r4.pc (by decide) i7332 (by decide)
      (by rw [lsb]; simpa using hv)
    refine ⟨u5, ?_, by rw [j5.pc, if_neg hv], by rw [j5.mem, m4], fun j hj => by rw [j5.regs, k4 j hj]⟩
    have := (Acc.start core).ext (s1.trans (s2.trans (s3.trans (s4.trans s5)))) c5 g5
      (fun j hj => by rw [j5.regs, k4 j (by rcases hj with rfl | rfl | rfl <;> decide)])
      (fun q _ => by rw [j5.mem, m4])
    exact Acc.of_eq (by simp [ev41]) this


/-- The events of 7316 to 7348 for a variable field (`z`: no variable field was noted before). -/
def evVarPre (base sp S : BitVec 64) (fk : Nat) (z : Bool) : List Event :=
  ev41 base sp S fk ++ ([aev base 7336 sp false (S + BitVec.ofNat 64 176), pev base 7340 sp] ++
    (if z then [aev base 7344 sp true (S + BitVec.ofNat 64 176)] else []))

/-- 7316 to 7348 for a variable field `k`: the frame word at `S0 + 176` becomes `fv (k + 1)`. -/
theorem var_pre (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 7316)
    (p : PS e m a v stf k st u) (hkl : k < (fsl m a).length) (hv : fieldVariable (fsl m a)[k] = true) :
    ∃ y, Acc e m a u evs y (evVarPre e.base (T0 e).sp (S0 e.state) (fa m a k) (decide (fv m a k = 0))) ∧
      y.pc = e.base + BitVec.ofNat 64 7348 ∧ PSx e m a v stf k st (fv m a (k + 1)) y := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  obtain ⟨w, cw, pcw, mw, kw⟩ := head41S he A fend core pc p hkl2
  rw [if_pos hv] at pcw
  obtain ⟨u1, s1, c1, r1⟩ := ld_loc A cw.ctx pcw (by decide) i7336 rfl (by decide) (k := 176) (by omega)
  have v11 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fv m a k) := by rw [r1.val, mw]; exact p.l176
  have flt := fv_lt he hk (k := k) (by omega)
  have keepP : ∀ {y : State}, (∀ j, j ≠ 10#5 → j ≠ 11#5 → y.readReg64 (.gpr j) = u.readReg64 (.gpr j)) →
      ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → y.readReg64 (.gpr j) = w.readReg64 (.gpr j) :=
    fun h j hj => by
      rw [h j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide),
        kw j (by rcases hj with rfl | rfl | rfl <;> decide)]
  by_cases h0 : fv m a k = 0
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbnz_next (ret := ret e) c1 r1.pc (by decide) i7340
      (show u1.readReg64 (.gpr 11#5) = 0#64 by rw [v11, h0]; try rfl)
    obtain ⟨u3, s3, c3, pc3, m3, g3⟩ := st_loc A c2 j2.pc (by decide) i7344 (k := 176) (by omega) (by omega)
    have k3 : ∀ j, j ≠ 10#5 → j ≠ 11#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 => by
      rw [g3, j2.regs, r1.other _ a2, kw j a1]
    have core3 := cw.ext (s1.trans (s2.trans s3)) c3 ((good_loc A (c := 176) (by omega) 7336 false).append
      ((good_pev1 A 7340).append (good_loc A (c := 176) (by omega) 7344 true))) (keepP k3)
      (fun q hq => by
        rw [m3, read8_write64_out, j2.mem, r1.mem]
        intro hw; unfold Within at hq hw; bv_omega)
    have x28 : u3.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a k) := by
      rw [k3 _ (by decide) (by decide)]; exact p.x28
    have hmo : ∀ q, ¬Within (S0 e.state + BitVec.ofNat 64 176) 8 q → u3.mem.read8 q = u.mem.read8 q := fun q hq => by
      rw [m3, read8_write64_out _ _ _ _ hq, j2.mem, r1.mem, mw]
    have l : ∀ c, 160 ≤ c → c + 8 ≤ 192 → (c + 8 ≤ 176 ∨ 184 ≤ c) →
        u3.mem.read64 (S0 e.state + BitVec.ofNat 64 c) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 c) :=
      fun c h1 h2 h3 => read64_congr fun j hj => hmo _ (by unfold Within; bv_omega)
    have hst : ∀ q, ¬Contract.stack e q → u3.mem.read8 q = u.mem.read8 q := fun q hq =>
      hmo q (fun hw => hq (within_frame A (by omega) hw))
    refine ⟨u3, Acc.of_eq ?_ core3, pc3, p.hF, p.hk, p.pass, p.pos, p.pe,
      by rw [k3 _ (by decide) (by decide)]; exact p.x22,
      by rw [k3 _ (by decide) (by decide)]; exact p.x25, x28,
      by rw [l 184 (by omega) (by omega) (by omega)]; exact p.l184,
      by rw [l 168 (by omega) (by omega) (by omega)]; exact p.l168, ?_, cur_frame he A hst p.so p.cur, p.so⟩
    · simp [evVarPre, ev41, h0]
    · rw [m3, read64_write64_same, j2.regs, r1.other _ (by decide), kw _ (by decide), p.x28, fv_var hkl hv, if_pos h0]
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbnz_taken (ret := ret e) (d := 7348) c1 r1.pc (by decide) i7340 (by decide)
      (show u1.readReg64 (.gpr 11#5) ≠ 0#64 by
        rw [v11]; intro h; exact h0 ((ofNat_eq_iff flt (by decide)).mp h))
    have k2 : ∀ j, j ≠ 10#5 → j ≠ 11#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 => by
      rw [j2.regs, r1.other _ a2, kw j a1]
    have m2 : u2.mem = u.mem := by rw [j2.mem, r1.mem, mw]
    have core2 := cw.ext (s1.trans s2) c2 ((good_loc A (c := 176) (by omega) 7336 false).append (good_pev1 A 7340))
      (keepP k2) (fun q _ => by rw [m2, mw])
    have e1 : fv m a (k + 1) = fv m a k := by rw [fv_var hkl hv, if_neg h0]
    refine ⟨u2, Acc.of_eq ?_ core2, j2.pc, p.hF, p.hk, p.pass, p.pos, p.pe,
      by rw [k2 _ (by decide) (by decide)]; exact p.x22,
      by rw [k2 _ (by decide) (by decide)]; exact p.x25, by rw [k2 _ (by decide) (by decide)]; exact p.x28,
      by rw [m2]; exact p.l184, by rw [m2]; exact p.l168, by rw [m2, e1]; exact p.l176, p.cur.mem_eq m2, p.so⟩
    simp [evVarPre, ev41, h0]

/-- The events of 7348 to 6112. -/
def evVarT1 (base sp : BitVec 64) (cursor ctx : Nat) : List Event :=
  [aev base 7348 sp false (BitVec.ofNat 64 cursor + 0#64), pev base 7352 sp,
    aev base 7356 sp false (BitVec.ofNat 64 ctx + 24#64), pev base 7360 sp]

/-- The events of a refused variable field (`TRUNCATED`, 7348 to 8356). -/
def evVarErr (base sp : BitVec 64) (cursor ctx : Nat) : List Event :=
  evVarT1 base sp cursor ctx ++ [pev base 7364 sp, pev base 8352 sp, pev base 8356 sp]

/-- The events of 7348 to 6204. -/
def evVarOk (base sp : BitVec 64) (cursor ctx : Nat) : List Event :=
  evVarT1 base sp cursor ctx ++ [pev base 7364 sp, aev base 7368 sp true (BitVec.ofNat 64 cursor + 0#64),
    pev base 7372 sp, pev base 7448 sp, pev base 7452 sp]

/-- 7348 to 7452 for a variable field `k`: refused with `TRUNCATED`, or the next record. -/
theorem var_tailS (he : entry m a) (A : Adm e m a)
    {v k : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 7348)
    (p : PSx e m a v stf k st (fv m a (k + 1)) u) (hkl : k < (fsl m a).length)
    (hv : fieldVariable (fsl m a)[k] = true) :
    (endAddr m a < st.pos + 4 ∧ ErrOut e m a u evs (evVarErr e.base (T0 e).sp a.cursor a.ctx) 5) ∨
    (¬endAddr m a < st.pos + 4 ∧ ∃ w, Acc e m a u evs w (evVarOk e.base (T0 e).sp a.cursor a.ctx) ∧
      w.pc = e.base + BitVec.ofNat 64 7316 ∧ PS e m a v stf (k + 1) { st with pos := st.pos + 4 } w) := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  have hlt := fa_lt_end he hk hkl2
  have pe := p.pe
  have h63 := e63 he
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret e) core.ctx pc (by decide) i7348 rfl (by decide)
    (by rw [core.x21]; exact cur_rd he A core.ctx)
  rw [core.x21] at s1 r1
  have v11 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 st.pos := by rw [r1.val]; exact cur_pos_val p.cur
  obtain ⟨u2, s2, c2, r2⟩ := step_addi (ret := ret e) c1 r1.pc (by decide) i7352 rfl (by decide)
  have v12 : u2.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos + 4) := by
    rw [r2.val, v11]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  obtain ⟨okE, vE, gE⟩ := end_word he A 7356
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret e) c2 r2.pc (by decide) i7356 rfl (by decide)
    (by rw [r2.other _ (by decide), r1.other _ (by decide)]; exact core.x19) okE
  obtain ⟨u4, s4, c4, f4⟩ := step_cmp (ret := ret e) c3 r3.pc (by decide) i7360
  have hi : ConditionHolds .HI u4.pstate = decide (endAddr m a < st.pos + 4) := by
    rw [f4.pstate, hi_iff', r3.other 12#5 (by decide), v12, r3.val, vE, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have k4 : ∀ j, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j a1 a2 a3 => by rw [f4.regs, r3.other _ a3, r2.other _ a2, r1.other _ a1]
  have m4 : u4.mem = u.mem := by rw [f4.mem, r3.mem, r2.mem, r1.mem]
  have g4 := (good_cur he A (c := 0) (by omega) 7348 false).append ((good_pev1 A 7352).append (gE.append
    (good_pev1 A 7360)))
  have hkl' : k < (fsl m a).length := hkl
  have acc4 := (Acc.start core).ext (s1.trans (s2.trans (s3.trans s4))) c4 g4
    (fun j hj => k4 j (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun q _ => by rw [m4])
  by_cases htr : endAddr m a < st.pos + 4
  · refine Or.inl ⟨htr, ?_⟩
    obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret e) (d := 8352) c4 f4.pc (by decide) i7364 (by decide)
      (by rw [hi]; simp [htr])
    have acc5 := acc4.ext s5 c5 (good_pev1 A 7364) (fun j _ => j5.regs j) (fun q _ => by rw [j5.mem])
    have h1 : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take (k + 1)) stf = .error 5 := by
      rw [pass_succ hkl' p.pass, if_pos hv, if_pos htr]; try rfl
    have hw : wv m a = .error 5 := by
      rw [wv_fields p.hF, fields_err _ _ _ _ 5 (pass_err h1)]; try rfl
    have := done_err_ev A acc5 j5.pc (c := 5) (by simp [refusals]) hw
    refine ErrOut.of_eq ?_ this
    simp [evVarErr, evVarT1]
  · refine Or.inr ⟨htr, ?_⟩
    obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next (ret := ret e) c4 f4.pc (by decide) i7364 (by rw [hi]; simp [htr])
    have x21 : u5.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := by
      rw [j5.regs, k4 _ (by decide) (by decide) (by decide)]; exact core.x21
    obtain ⟨u6, s6, c6, pc6, m6, g6, _⟩ := step_str (ret := ret e) c5 j5.pc (by decide) i7368
      (by rw [x21]; exact cur_wr he A c5) (by rw [x21]; exact cur_wsF he)
    rw [x21, j5.regs, f4.regs, r3.other 12#5 (by decide), v12, j5.mem, m4] at m6
    rw [x21] at s6
    obtain ⟨u7, s7, c7, j7⟩ := step_b (ret := ret e) (d := 7448) c6 pc6 (by decide) i7372 (by decide)
    obtain ⟨u8, s8, c8, r8⟩ := step_addi (ret := ret e) c7 j7.pc (by decide) i7448 rfl (by decide)
    obtain ⟨u9, s9, c9, j9⟩ := step_b (ret := ret e) (d := 7316) c8 r8.pc (by decide) i7452 (by decide)
    have m9 : u9.mem = u.mem.write64 (BitVec.ofNat 64 a.cursor + 0#64) (BitVec.ofNat 64 (st.pos + 4)) := by
      rw [j9.mem, r8.mem, j7.mem, m6]
    have k9 : ∀ j, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 28#5 → u9.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
      fun j a1 a2 a3 a4 => by rw [j9.regs, r8.other _ a4, j7.regs, g6, j5.regs, k4 j a1 a2 a3]
    have hst : ∀ q, Contract.stack e q → u9.mem.read8 q = u.mem.read8 q := fun q hq => by
      rw [m9, read8_write64_out _ _ _ _ (cur_off_stack he A q hq)]
    have g9 := (good_pev1 A 7364).append ((good_cur he A (c := 0) (by omega) 7368 true).append
      ((good_pev1 A 7372).append ((good_pev1 A 7448).append (good_pev1 A 7452))))
    have acc9 := acc4.ext (s5.trans (s6.trans (s7.trans (s8.trans s9)))) c9 g9
      (fun j hj => by
        rw [k9 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
          (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide),
          k4 j (by rcases hj with rfl | rfl | rfl <;> decide)
          (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)])
      (fun q hq => by
        have := hst q (fr_stack A (c := 128) (by omega) (by omega) hq)
        rw [this, m4])
    have x28 : u9.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a (k + 1)) := by
      rw [j9.regs, r8.val, j7.regs, g6, j5.regs, k4 _ (by decide) (by decide) (by decide), p.x28]
      have h2 : fa m a (k + 1) = fa m a k + 32 := by
        unfold fa Ssz.Layout.Descriptor.fieldAddr; simp only [Ssz.Layout.fieldStride]; omega
      rw [h2]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    have l : ∀ c, 160 ≤ c → c + 8 ≤ 192 →
        u9.mem.read64 (S0 e.state + BitVec.ofNat 64 c) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 c) :=
      fun c h1 h2 => read64_congr fun j hj => hst _ (fr_stack A (c := 160) (by omega) (by omega)
        (loc_in h1 h2 j hj))
    have cur9 : CurAt m a u9 { st with pos := st.pos + 4 } :=
      cur_pos_store he (t := u) (by omega) p.cur p.so m9
    refine ⟨u9, Acc.of_eq ?_ acc9, j9.pc,
      ⟨p.hF, by omega, ?_, ?_, by show st.pos + 4 ≤ endAddr m a; omega,
        by rw [k9 _ (by decide) (by decide) (by decide) (by decide)]; exact p.x22,
        by rw [k9 _ (by decide) (by decide) (by decide) (by decide)]; exact p.x25, x28,
        by rw [l 184 (by omega) (by omega)]; exact p.l184, by rw [l 168 (by omega) (by omega)]; exact p.l168,
        by rw [l 176 (by omega) (by omega)]; exact p.l176, cur9, p.so⟩⟩
    · simp [evVarOk, evVarT1]
    · rw [pass_succ hkl' p.pass, if_pos hv, if_neg htr]
    · show st.pos + 4 = _
      rw [pos_var he hk hkl hv, p.pos]; omega

end

end Ssz.ARM64.ssz_decode_value.Pub.PF
