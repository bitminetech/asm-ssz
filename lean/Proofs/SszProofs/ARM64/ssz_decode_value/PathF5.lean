import SszProofs.ARM64.ssz_decode_value.PathF4

/-!
Group (f), pass 1, a variable field: `var_tail` (7348 to 7452: the `TRUNCATED` check,
`cursor.pos += 4`, the next record) and `iter_var` (7316 to 7452).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- A cursor store leaves the stack. -/
theorem cur_off_stack (he : entry m a) (A : Adm e m a) :
    ∀ p, Contract.stack e p → ¬Within (BitVec.ofNat 64 a.cursor + 0#64) 8 p := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  intro p hs hw
  exact cur_not_stack A (by unfold Ssz.Layout.Within; unfold Within at hw; bv_omega) hs

theorem fr_stack (A : Adm e m a) {c : Nat} (hc : 96 ≤ c) (hc2 : c + 32 ≤ 192) {p : BitVec 64}
    (hp : Within (S0 e.state + BitVec.ofNat 64 c) 32 p) : Contract.stack e p := by
  apply in_frame A
  unfold Within at hp; unfold S0 at hp ⊢; bv_omega

theorem fv_var {k : Nat} (hk : k < (fsl m a).length) (hv : fieldVariable (fsl m a)[k] = true) :
    fv m a (k + 1) = if fv m a k = 0 then fa m a k else fv m a k := by
  rw [fv_succ hk]
  by_cases h : fv m a k = 0
  · rw [if_pos ⟨h, hv⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

theorem pos_var (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) {k : Nat}
    (hkl : k < (fsl m a).length) (hv : fieldVariable (fsl m a)[k] = true) :
    (((fsl m a).take (k + 1)).map (fw (D m a))).sum = (((fsl m a).take k).map (fw (D m a))).sum + 4 := by
  rw [sum_succ _ hkl, fw_eq]
  obtain ⟨_, hvar, _⟩ := ffacts he hk hkl
  rw [hv] at hvar
  rw [if_pos (by simpa using hvar.symm)]

/-- 7348 to 7452 for a variable field `k`, the word at `S0 + 176` already `fv (k + 1)`. -/
theorem var_tail (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (he : entry m a) (A : Adm e m a)
    (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (hl : evs.length ≤ 128 + k * (Cb m a + 64) + 12) (pc : u.pc = e.base + BitVec.ofNat 64 7348)
    (p : PSx e m a v stf k st (fv m a (k + 1)) u) (hkl : k < (fsl m a).length)
    (hv : fieldVariable (fsl m a)[k] = true)
    (next : ∀ w evs', Core e m a w evs' → evs'.length ≤ 128 + (k + 1) * (Cb m a + 64) →
      w.pc = e.base + BitVec.ofNat 64 7316 → PS e m a v stf (k + 1) { st with pos := st.pos + 4 } w →
      Done e m a stB) : Done e m a stB := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  have hlt := fa_lt_end he hk hkl2
  have hb := bud hB he hk
  have hkL : k * (Cb m a + 64) ≤ (nd m a).length * (Cb m a + 64) := Nat.mul_le_mul_right _ (by omega)
  have hsucc : (k + 1) * (Cb m a + 64) = k * (Cb m a + 64) + (Cb m a + 64) := Nat.succ_mul _ _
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
  by_cases htr : endAddr m a < st.pos + 4
  · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret e) (d := 8352) c4 f4.pc (by decide) i7364 (by decide)
      (by rw [hi]; simp [htr])
    have core5 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans s5)))) c5 (g4.append (good_pev1 A 7364))
      (fun j hj => by rw [j5.regs, k4 j (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)])
      (fun q _ => by rw [j5.mem, m4])
    refine done_err A core5 j5.pc (c := 5) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have h1 : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take (k + 1)) stf = .error 5 := by
      rw [pass_succ hkl' p.pass, if_pos hv, if_pos htr]; try rfl
    rw [wv_fields p.hF, fields_err _ _ _ _ 5 (pass_err h1)]; try rfl
  · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next (ret := ret e) c4 f4.pc (by decide) i7364 (by rw [hi]; simp [htr])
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
    have g9 := g4.append ((good_pev1 A 7364).append ((good_cur he A (c := 0) (by omega) 7368 true).append
      ((good_pev1 A 7372).append ((good_pev1 A 7448).append (good_pev1 A 7452)))))
    have core9 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans
      s9)))))))) c9 g9
      (fun j hj => k9 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun q hq => hst q (fr_stack A (c := 128) (by omega) (by omega) hq))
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
    refine next u9 _ core9 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j9.pc
      ⟨p.hF, by omega, ?_, ?_, by show st.pos + 4 ≤ endAddr m a; omega,
        by rw [k9 _ (by decide) (by decide) (by decide) (by decide)]; exact p.x22,
        by rw [k9 _ (by decide) (by decide) (by decide) (by decide)]; exact p.x25, x28,
        by rw [l 184 (by omega) (by omega)]; exact p.l184, by rw [l 168 (by omega) (by omega)]; exact p.l168,
        by rw [l 176 (by omega) (by omega)]; exact p.l176, cur9, p.so⟩
    · rw [pass_succ hkl' p.pass, if_pos hv, if_neg htr]
    · show st.pos + 4 = _
      rw [pos_var he hk hkl hv, p.pos]; omega

/-- 7316 to 7452 for a variable field `k`. -/
theorem iter_var (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (he : entry m a) (A : Adm e m a)
    (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (hl : evs.length ≤ 128 + k * (Cb m a + 64)) (pc : u.pc = e.base + BitVec.ofNat 64 7316)
    (p : PS e m a v stf k st u) (hkl : k < (fsl m a).length) (hv : fieldVariable (fsl m a)[k] = true)
    (next : ∀ w evs', Core e m a w evs' → evs'.length ≤ 128 + (k + 1) * (Cb m a + 64) →
      w.pc = e.base + BitVec.ofNat 64 7316 → PS e m a v stf (k + 1) { st with pos := st.pos + 4 } w →
      Done e m a stB) : Done e m a stB := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  obtain ⟨w, cw, pcw, mw, kw⟩ := head41 he A fend core pc p hkl2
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
    refine var_tail hB he A fend core3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      pc3 ⟨p.hF, p.hk, p.pass, p.pos, p.pe, by rw [k3 _ (by decide) (by decide)]; exact p.x22,
        by rw [k3 _ (by decide) (by decide)]; exact p.x25, x28,
        by rw [l 184 (by omega) (by omega) (by omega)]; exact p.l184,
        by rw [l 168 (by omega) (by omega) (by omega)]; exact p.l168, ?_, cur_frame he A hst p.so p.cur, p.so⟩
      hkl hv next
    rw [m3, read64_write64_same, j2.regs, r1.other _ (by decide), kw _ (by decide), p.x28, fv_var hkl hv, if_pos h0]
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbnz_taken (ret := ret e) (d := 7348) c1 r1.pc (by decide) i7340 (by decide)
      (show u1.readReg64 (.gpr 11#5) ≠ 0#64 by
        rw [v11]; intro h; exact h0 ((ofNat_eq_iff flt (by decide)).mp h))
    have k2 : ∀ j, j ≠ 10#5 → j ≠ 11#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 => by
      rw [j2.regs, r1.other _ a2, kw j a1]
    have m2 : u2.mem = u.mem := by rw [j2.mem, r1.mem, mw]
    have core2 := cw.ext (s1.trans s2) c2 ((good_loc A (c := 176) (by omega) 7336 false).append (good_pev1 A 7340))
      (keepP k2) (fun q _ => by rw [m2, mw])
    have e1 : fv m a (k + 1) = fv m a k := by rw [fv_var hkl hv, if_neg h0]
    refine var_tail hB he A fend core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j2.pc ⟨p.hF, p.hk, p.pass, p.pos, p.pe, by rw [k2 _ (by decide) (by decide)]; exact p.x22,
        by rw [k2 _ (by decide) (by decide)]; exact p.x25, by rw [k2 _ (by decide) (by decide)]; exact p.x28,
        by rw [m2]; exact p.l184, by rw [m2]; exact p.l168, by rw [m2, e1]; exact p.l176, p.cur.mem_eq m2, p.so⟩
      hkl hv next

end

end Ssz.ARM64.ssz_decode_value
