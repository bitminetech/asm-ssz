import SszProofs.ARM64.ssz_decode_value.PathF47B

/-!
Group (f), `NEXT_END` (`ne_scan`, `next_end`), see PathF47B.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState nodeRec fieldRecs fieldVariable decFixedPass decFields decFinish varSpans
  checkSpans decBodies)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq step_fields)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- The loop over the fixed fields (`N + 8`): from the record `r` after `i` to the next variable
field (or the end of the records), X9 and X10 as `NEXT_END` leaves them. -/
theorem ne_scan (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {N : Nat} (ne : NE N) {v w : Nat} {stf q1 st : DState} {V : List TypeField} {i k : Nat}
    (pf : PosF (fsl m a) V i k) (hk : (nd m a).kind = Ssz.Layout.kindContainer) :
    ∀ (n r : Nat) (u : State) (evs : List Event), (nd m a).length - r = n → i < r → r ≤ (nd m a).length →
      (∀ l (hl : l < (fsl m a).length), i < l → l < r → fieldVariable (fsl m a)[l] = false) →
      Core e m a u evs → u.pc = e.base + BitVec.ofNat 64 (N + 8) →
      u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a r) →
      u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fa m a (nd m a).length) →
      LS e m a v stf q1 st w u →
      ∃ x evs', Core e m a x evs' ∧ x.pc = e.base + BitVec.ofNat 64 (N + 56) ∧ x.mem = u.mem ∧
        (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
          x.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
        x.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stopOf m stf.pos (scope m a) V k) ∧
        ((∃ j, PosF (fsl m a) V j (k + 1) ∧ r ≤ j ∧ x.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j) ∧
            evs'.length ≤ evs.length + 6 * (j - r) + 8) ∨
         (k + 1 = V.length ∧ x.readReg64 (.gpr 9#5) = 0#64 ∧
            evs'.length ≤ evs.length + 6 * ((nd m a).length - r) + 4)) := by
  have hkl := fsl_len (m := m) (a := a)
  intro n
  induction n with
  | zero =>
    intro r u evs hn hir hrL hfix core pc x9 x11 p
    have hr : r = (nd m a).length := by omega
    subst hr
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (ne.p (k := 8) (by omega) (by omega)) ne.i8
    have hcs : ConditionHolds .CS u1.pstate = true := by
      rw [f1.pstate, cs_iffF, x9, x11]; simp
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := N + 48) c1 f1.pc (ne.p (k := 12) (by omega) (by omega))
      ne.i12 ne.d12 hcs
    obtain ⟨u3, s3, c3, r3⟩ := step_movz (ret := ret e) c2 j2.pc (ne.p (k := 48) (by omega) (by omega)) ne.i48
      rfl (by decide)
    obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := ret e) c3 r3.pc (ne.p (k := 52) (by omega) (by omega)) ne.i52
      rfl (by decide)
    have core4 := (((core.flag s1 c1 (good_pev1 A _) f1).jump s2 c2 (good_pev1 A _) j2).reg s3 c3 (good_pev1 A _) r3).reg
      s4 c4 (good_pev1 A _) r4
    have m4 : u4.mem = u.mem := by rw [r4.mem, r3.mem, j2.mem, f1.mem]
    have k4 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a9 a10 _ _ _ => by
      rw [r4.other _ a10, r3.other _ a9, j2.regs, f1.regs]
    have v10 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (scope m a) := by
      rw [r4.val, r3.other _ (by decide), j2.regs, f1.regs, p.x25]
    have hlast := posF_last pf (fun l hl hil => hfix l hl hil (by omega))
    refine ⟨u4, _, core4, r4.pc, m4, k4, ?_, Or.inr ⟨hlast, ?_, ?_⟩⟩
    · rw [v10, stopOf_last (by omega)]
    · rw [r4.other _ (by decide), r3.val] <;> rfl
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | succ n ih =>
    intro r u evs hn hir hrL hfix core pc x9 x11 p
    have hrl : r < (nd m a).length := by omega
    have hrl' : r < (fsl m a).length := by omega
    have hlt := fa_lt_end he hk hrl
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (ne.p (k := 8) (by omega) (by omega)) ne.i8
    have hcs : ConditionHolds .CS u1.pstate = false := by
      rw [f1.pstate, cs_iffF, x9, x11, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fend,
        Nat.mod_eq_of_lt (by omega)]
      simp only [decide_eq_false_iff_not]; omega
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (ne.p (k := 12) (by omega) (by omega)) ne.i12 hcs
    have core2 := (core.flag s1 c1 (good_pev1 A _) f1).jump s2 c2 (good_pev1 A _) j2
    have x9' : u2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a r) := by rw [j2.regs, f1.regs, x9]
    -- N + 16: the flags
    obtain ⟨ok3, val3, g3⟩ := frec he A hk hrl (c := 24) (by omega) (N + 16)
    rw [← ofNat_add] at ok3 val3 g3
    obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret e) c2 j2.pc (ne.p (k := 16) (by omega) (by omega)) ne.i16 rfl
      (by decide) x9' ok3
    have core3 := core2.reg s3 c3 g3 r3
    have lsb : (u3.readReg64 (.gpr 12#5)).getLsbD 0 = fieldVariable (fsl m a)[r] :=
      lsb_of hrl' (by rw [r3.val, val3])
    have x9'' : u3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a r) := by rw [r3.other _ (by decide), x9']
    have m3 : u3.mem = u.mem := by rw [r3.mem, j2.mem, f1.mem]
    have k3 : ∀ j : BitVec 5, j ≠ 12#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
      rw [r3.other _ hj, j2.regs, f1.regs]
    by_cases hv : fieldVariable (fsl m a)[r] = true
    · -- a variable field
      obtain ⟨u4, s4, c4, j4⟩ := step_tbnz_taken (ret := ret e) (d := N + 32) c3 r3.pc (ne.p (k := 20) (by omega) (by omega))
        ne.i20 ne.d20 (by rw [lsb]; exact hv)
      have core4 := core3.jump s4 c4 (good_pev1 A _) j4
      -- N + 32: ssz_offset
      obtain ⟨ok5, val5, g5⟩ := frec he A hk hrl (c := 16) (by omega) (N + 32)
      rw [← ofNat_add] at ok5 val5 g5
      obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret e) c4 j4.pc (ne.p (k := 32) (by omega) (by omega)) ne.i32 rfl
        (by decide) (by rw [j4.regs, x9'']) ok5
      have core5 := core4.reg s5 c5 g5 r5
      have v12 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (fsl m a)[r].sszOffset := by
        rw [r5.val, val5, fsl_get hrl']; rfl
      -- N + 36: the start of the encoding
      obtain ⟨u6, s6, c6, r6⟩ := ld_loc A c5 r5.pc (ne.p (k := 36) (by omega) (by omega)) ne.i36 rfl
        (by decide) (k := 168) (by omega)
      have core6 := core5.reg s6 c6 (good_loc A (c := 168) (by omega) _ false) r6
      have v13 : u6.readReg64 (.gpr 13#5) = BitVec.ofNat 64 stf.pos := by
        rw [r6.val, r5.mem, j4.mem, m3]; exact p.l168
      -- N + 40: the offset word
      obtain ⟨hlo, hhi⟩ := off_in2 he p hrl' hv
      obtain ⟨cr, vr, gr⟩ := pe_word he A c6 hlo (by have := p.pe; omega) (N + 40)
      have ad : u6.readReg64 (.gpr 13#5) + (u6.readReg64 (.gpr 12#5) <<< 0) =
          BitVec.ofNat 64 (stf.pos + (fsl m a)[r].sszOffset) := by
        rw [r6.other 12#5 (by decide), v12, v13, BitVec.shiftLeft_zero, ofNat_add]
      obtain ⟨u7, s7, c7, r7⟩ := step_ldrw_reg (ret := ret e) c6 r6.pc (ne.p (k := 40) (by omega) (by omega)) ne.i40
        rfl (by decide) (by rw [ad]; exact cr)
      rw [ad] at s7
      have v10 : u7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (u32At m (stf.pos + (fsl m a)[r].sszOffset)) := by
        rw [r7.val, ad]; exact vr
      have core7 := core6.reg s7 c7 gr r7
      obtain ⟨u8, s8, c8, j8⟩ := step_b (ret := ret e) (d := N + 56) c7 r7.pc (ne.p (k := 44) (by omega) (by omega))
        ne.i44 ne.d44
      have core8 := core7.jump s8 c8 (good_pev1 A _) j8
      have m8 : u8.mem = u.mem := by
        rw [j8.mem, r7.mem, r6.mem, r5.mem, j4.mem, m3]
      have k8 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
          u8.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a9 a10 a11 a12 a13 => by
        rw [j8.regs, r7.other _ a10, r6.other _ a13, r5.other _ a12, j4.regs, k3 _ a12]
      have pfr : PosF (fsl m a) V r (k + 1) :=
        posF_next pf hrl' hir hv (fun l hl h1 h2 => hfix l hl h1 h2)
      have hpl := posF_lt pfr
      have hVr : V[k + 1] = (fsl m a)[r] := posF_get pfr hpl hrl'
      refine ⟨u8, _, core8, j8.pc, m8, k8, ?_, Or.inl ⟨r, pfr, le_refl _, ?_, ?_⟩⟩
      · rw [j8.regs, stopOf_lt hpl, hVr]; exact v10
      · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs, k3 _ (by decide), x9]
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · -- a fixed field
      have hvf : fieldVariable (fsl m a)[r] = false := by simpa using hv
      obtain ⟨u4, s4, c4, j4⟩ := step_tbnz_next (ret := ret e) c3 r3.pc (ne.p (k := 20) (by omega) (by omega)) ne.i20
        (by rw [lsb, hvf])
      have core4 := core3.jump s4 c4 (good_pev1 A _) j4
      obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := ret e) c4 j4.pc (ne.p (k := 24) (by omega) (by omega)) ne.i24
        rfl (by decide)
      have core5 := core4.reg s5 c5 (good_pev1 A _) r5
      have v9 : u5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a (r + 1)) := by
        rw [r5.val, j4.regs, x9'', ofNat_fa_succ]
      obtain ⟨u6, s6, c6, j6⟩ := step_b (ret := ret e) (d := N + 8) c5 r5.pc (ne.p (k := 28) (by omega) (by omega)) ne.i28
        ne.d28
      have core6 := core5.jump s6 c6 (good_pev1 A _) j6
      have m6 : u6.mem = u.mem := by rw [j6.mem, r5.mem, j4.mem, m3]
      have k6 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 12#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a9 a12 => by
        rw [j6.regs, r5.other _ a9, j4.regs, k3 _ a12]
      have x11' : u6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fa m a (nd m a).length) := by
        rw [k6 _ (by decide) (by decide), x11]
      have p6 : LS e m a v stf q1 st w u6 :=
        p.kp m6 (k6 _ (by decide) (by decide)) (k6 _ (by decide) (by decide))
      obtain ⟨x, evs', cx, pcx, mx, kx, v10, hcase⟩ := ih (r + 1) u6 _ (by omega) (by omega) (by omega)
        (fun l hl h1 h2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
          · exact hfix l hl h1 h
          · subst h; exact hvf)
        core6 j6.pc (by rw [j6.regs]; exact v9) x11' p6
      refine ⟨x, evs', cx, pcx, by rw [mx, m6], ?_, v10, ?_⟩
      · intro j a9 a10 a11 a12 a13
        rw [kx j a9 a10 a11 a12 a13, k6 j a9 a12]
      · rcases hcase with ⟨j, pj, hj, x9j, hlen⟩ | ⟨hl, x90, hlen⟩
        · refine Or.inl ⟨j, pj, by omega, x9j, ?_⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
        · refine Or.inr ⟨hl, x90, ?_⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega

/-- `NEXT_END` (`N` to `N + 56`) from the variable field `i` (number `k` of `V`): X9 = the next
variable field's record (0 when none), X10 = where the body of field `i` ends. -/
theorem next_end (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {N : Nat} (ne : NE N) {v w : Nat} {stf q1 st : DState} {V : List TypeField} {i k : Nat}
    (pf : PosF (fsl m a) V i k) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {u : State} {evs : List Event} (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 N)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i)) (p : LS e m a v stf q1 st w u) :
    ∃ x evs', Core e m a x evs' ∧ x.pc = e.base + BitVec.ofNat 64 (N + 56) ∧ x.mem = u.mem ∧
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        x.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      x.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stopOf m stf.pos (scope m a) V k) ∧
      ((∃ j, PosF (fsl m a) V j (k + 1) ∧ i < j ∧ x.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j) ∧
          evs'.length ≤ evs.length + 6 * (j - i) + 4) ∨
       (k + 1 = V.length ∧ x.readReg64 (.gpr 9#5) = 0#64 ∧
          evs'.length ≤ evs.length + 6 * ((nd m a).length - i))) := by
  have hkl := fsl_len (m := m) (a := a)
  have hi : i < (fsl m a).length := pf.1
  obtain ⟨u1, s1, c1, r1⟩ := ld_loc A core.ctx pc (ne.p (k := 0) (by omega) (by omega)) ne.i0 rfl (by decide)
    (k := 184) (by omega)
  have core1 := core.reg s1 c1 (good_loc A (c := 184) (by omega) _ false) r1
  have v11 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fa m a (nd m a).length) := by rw [r1.val]; exact p.l184
  obtain ⟨u2, s2, c2, r2⟩ := step_addi (ret := ret e) c1 r1.pc (ne.p (k := 4) (by omega) (by omega)) ne.i4 rfl (by decide)
  have core2 := core1.reg s2 c2 (good_pev1 A _) r2
  have v9 : u2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a (i + 1)) := by
    rw [r2.val, r1.other _ (by decide), x28, ofNat_fa_succ]
  have m2 : u2.mem = u.mem := by rw [r2.mem, r1.mem]
  have k2 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 11#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a9 a11 => by
    rw [r2.other _ a9, r1.other _ a11]
  obtain ⟨x, evs', cx, pcx, mx, kx, v10, hcase⟩ := ne_scan he A fend ne pf hk _ (i + 1) u2 _ rfl (by omega) (by omega)
    (fun l hl h1 h2 => by omega) core2 r2.pc v9 (by rw [r2.other _ (by decide)]; exact v11)
    (p.kp m2 (k2 _ (by decide) (by decide)) (k2 _ (by decide) (by decide)))
  refine ⟨x, evs', cx, pcx, by rw [mx, m2], fun j a9 a10 a11 a12 a13 => by rw [kx j a9 a10 a11 a12 a13, k2 j a9 a11],
    v10, ?_⟩
  rcases hcase with ⟨j, pj, hj, x9j, hlen⟩ | ⟨hl, x90, hlen⟩
  · refine Or.inl ⟨j, pj, by omega, x9j, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
  · refine Or.inr ⟨hl, x90, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega

end

end Ssz.ARM64.ssz_decode_value
