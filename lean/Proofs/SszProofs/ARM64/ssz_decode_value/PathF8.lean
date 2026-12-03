import SszProofs.ARM64.ssz_decode_value.PathF7

/-!
Group (f), pass 1 complete.

- `iter_fix`: 2360 to 2496 for a fixed field: the setup, the self call (`CallF`), a
  refusal to 280 (`cbnz x0`), else the next record.
- `pass1`: `J44 → J41` (induction on the fields left).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem kept_of {j : BitVec 5} (h : 19 ≤ j.toNat ∧ j.toNat ≤ 29) : Ssz.ARM64.MerkleRec.Kept j := Or.inr h

/-- 2360 to 2496 for a fixed field `k`. -/
theorem iter_fix (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (he : entry m a) (A : Adm e m a)
    (fend : fa m a (nd m a).length < 2 ^ 64) (callF : CallF e m a)
    {v k : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (hl : evs.length ≤ 128 + k * (Cb m a + 64)) (pc : u.pc = e.base + BitVec.ofNat 64 2360)
    (p : PS e m a v stf k st u) (hkl : k < (fsl m a).length) (hfv : fieldVariable (fsl m a)[k] = false)
    (next : ∀ w evs' st', Core e m a w evs' → evs'.length ≤ 128 + (k + 1) * (Cb m a + 64) →
      w.pc = e.base + BitVec.ofNat 64 2360 → PS e m a v stf (k + 1) st' w → Done e m a stB) : Done e m a stB := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  have hb := bud hB he hk
  have hkL : k * (Cb m a + 64) ≤ (nd m a).length * (Cb m a + 64) := Nat.mul_le_mul_right _ (by omega)
  have hsucc : (k + 1) * (Cb m a + 64) = k * (Cb m a + 64) + (Cb m a + 64) := Nat.succ_mul _ _
  have hkL1 : (k + 1) * (Cb m a + 64) ≤ (nd m a).length * (Cb m a + 64) := Nat.mul_le_mul_right _ (by omega)
  have hC : 2 ^ (72 * rank m a) = Cb m a := rfl
  have hlt := fa_lt_end he hk hkl2
  obtain ⟨w, ev1, cw, hl1, pcw, x0, x1, x2, x3, wp, wb, wf, ws, pw⟩ := fix_setup he A fend core pc p hkl hfv
  obtain ⟨f, ev2, R⟩ := callF w _ 2484 (fsl m a)[k].node ⟨v + (fsl m a)[k].memOffset, v, Ssz.Layout.formPlace⟩
    (nodeRec (D m a) (fsl m a)[k].node).sszSize st cw pcw (Or.inl rfl) x0 x1 x2 x3 wp wb wf ws
    (DecCall.fixedField v stf p.hF k hkl hfv st p.pass) pw.cur pw.so
  have cf := cw.ext R.seg R.ctx R.good
    (fun j hj => R.kept j (kept_of (by rcases hj with rfl | rfl | rfl <;> decide)))
    (fun q hq => R.frame q (by unfold Within at hq ⊢; bv_omega))
  have hl2 := R.len
  have res := R.res
  have hfv' : ¬fieldVariable (fsl m a)[k] = true := by rw [hfv]; decide
  cases hR : kid m a (fsl m a)[k].node ⟨v + (fsl m a)[k].memOffset, v, Ssz.Layout.formPlace⟩
      (nodeRec (D m a) (fsl m a)[k].node).sszSize st with
  | error c =>
    rw [hR] at res
    obtain ⟨h0, hc0⟩ := res
    obtain ⟨f1, s1, c1, j1⟩ := step_cbnz_taken (ret := ret e) (d := 3504) R.ctx R.pc (by decide) i2488 (by decide)
      (show f.readReg64 (.gpr 0#5) ≠ 0#64 by
        intro h; apply hc0; rw [← h0]; show (f.readReg64 (.gpr 0#5)).toNat = 0; rw [h]; rfl)
    have c1' := cf.ext s1 c1 (good_pev1 A 2488) (fun j _ => j1.regs j) (fun q _ => by rw [j1.mem])
    refine done_here c1' j1.pc (by show (f1.readReg64 (.gpr 0#5)).toNat = c; rw [j1.regs]; exact h0) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hl1 ⊢; omega)
    have h1 : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take (k + 1)) stf = .error c := by
      rw [pass_succ hkl p.pass, if_neg hfv', hR]
    rw [wv_fields p.hF, fields_err _ _ _ _ c (pass_err h1)]; rfl
  | ok st'' =>
    rw [hR] at res
    obtain ⟨h0, cur'', so''⟩ := res
    obtain ⟨f1, s1, c1, j1⟩ := step_cbnz_next (ret := ret e) R.ctx R.pc (by decide) i2488 h0
    obtain ⟨f2, s2, c2, r2⟩ := step_addi (ret := ret e) c1 j1.pc (by decide) i2492 rfl (by decide)
    obtain ⟨f3, s3, c3, j3⟩ := step_b (ret := ret e) (d := 2360) c2 r2.pc (by decide) i2496 (by decide)
    have m3 : f3.mem = f.mem := by rw [j3.mem, r2.mem, j1.mem]
    have k3 : ∀ j, j ≠ 28#5 → f3.readReg64 (.gpr j) = f.readReg64 (.gpr j) := fun j h => by
      rw [j3.regs, r2.other _ h, j1.regs]
    have core3 := cf.ext (s1.trans (s2.trans s3)) c3 ((good_pev1 A 2488).append ((good_pev1 A 2492).append
      (good_pev1 A 2496))) (fun j hj => k3 j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [m3])
    obtain ⟨hpos, hpe⟩ := fix_child he p.hF hkl hfv p.pass hR
    have l : ∀ c, 160 ≤ c → c + 8 ≤ 192 →
        f3.mem.read64 (S0 e.state + BitVec.ofNat 64 c) = w.mem.read64 (S0 e.state + BitVec.ofNat 64 c) :=
      fun c h1 h2 => by
        rw [m3]; exact read64_congr fun j hj => R.frame _ (by unfold Within; bv_omega)
    have kk : ∀ j : BitVec 5, j = 22#5 ∨ j = 25#5 → f3.readReg64 (.gpr j) = w.readReg64 (.gpr j) := fun j hj => by
      rw [k3 j (by rcases hj with rfl | rfl <;> decide)]
      exact R.kept j (kept_of (by rcases hj with rfl | rfl <;> decide))
    refine next f3 _ st'' core3 (by simp only [List.length_append, List.length_cons, List.length_nil] at hl1 ⊢; omega)
      j3.pc ⟨p.hF, by omega, ?_, ?_, hpe, by rw [kk _ (Or.inl rfl)]; exact pw.x22,
        by rw [kk _ (Or.inr rfl)]; exact pw.x25, ?_, by rw [l 184 (by omega) (by omega)]; exact pw.l184,
        by rw [l 168 (by omega) (by omega)]; exact pw.l168, ?_, cur''.mem_eq m3, so''⟩
    · rw [pass_succ hkl p.pass, if_neg hfv', hR]
    · rw [hpos, p.pos, sum_succ _ hkl]; omega
    · rw [j3.regs, r2.val, j1.regs, R.kept _ (kept_of (by decide)), pw.x28]
      have h2 : fa m a (k + 1) = fa m a k + 32 := by
        unfold fa Ssz.Layout.Descriptor.fieldAddr; simp only [Ssz.Layout.fieldStride]; omega
      rw [h2]; apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [l 176 (by omega) (by omega), pw.l176, fv_succ hkl, if_neg (fun h => hfv' h.2)]

/-- Pass 1: from 2360 after `k` fields to `Done`, by the fields left. -/
theorem pass1_loop (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (he : entry m a) (A : Adm e m a)
    (fend : fa m a (nd m a).length < 2 ^ 64) (callF : CallF e m a) (j44 : J44 stB e m a) {v : Nat} {stf : DState} :
    ∀ n k st u evs, (nd m a).length - k = n → Core e m a u evs → evs.length ≤ 128 + k * (Cb m a + 64) →
      u.pc = e.base + BitVec.ofNat 64 2360 → PS e m a v stf k st u → Done e m a stB
  | 0, k, st, u, evs, hn, core, hl, pc, p => by
    have hk : k = (nd m a).length := by have := p.hk; omega
    subst hk
    exact exit41 he A j44 core hl pc p
  | n + 1, k, st, u, evs, hn, core, hl, pc, p => by
    have hkl : k < (fsl m a).length := by rw [fsl_len]; omega
    by_cases hv : fieldVariable (fsl m a)[k] = true
    · exact iter_var hB he A fend core hl pc p hkl hv fun w evs' cw hl' pcw pw =>
        pass1_loop hB he A fend callF j44 n (k + 1) _ w evs' (by omega) cw hl' pcw pw
    · exact iter_fix hB he A fend callF core hl pc p hkl (by simpa using hv) fun w evs' st' cw hl' pcw pw =>
        pass1_loop hB he A fend callF j44 n (k + 1) st' w evs' (by omega) cw hl' pcw pw

theorem pass1 (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (he : entry m a) (A : Adm e m a)
    (fend : fa m a (nd m a).length < 2 ^ 64) (callF : CallF e m a) (j44 : J44 stB e m a) : J41 stB e m a := by
  intro u evs v stf k st core hl pc hF hk hpass hpos hpe x22 x25 x28 l184 l168 l176 cur so
  exact pass1_loop hB he A fend callF j44 _ k st u evs rfl core hl pc
    ⟨hF, hk, hpass, hpos, hpe, x22, x25, x28, l184, l168, l176, cur, so⟩

end

end Ssz.ARM64.ssz_decode_value
