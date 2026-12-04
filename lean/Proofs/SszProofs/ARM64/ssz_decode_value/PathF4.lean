import SszProofs.ARM64.ssz_decode_value.PathF3

/-!
Group (f), pass 1, a variable field (2360 to 2416, 2492, 2496): 4 offset bytes within
`ctx.end` (else `TRUNCATED`), `cursor.pos` past them, the first variable field's record
noted at `S0 + 176`.

- `cur_wr`, `cur_pos_store`: the store of `cursor.pos`.
- `fl_lt`, `bud`: the step budget of a container call.
- `head41`: 2360 to 2376 for a field `k < length` (the loop test and the flag test).
- `var_tail`: 2392 to 2496; `iter_var`: 2360 to 2496.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem cur_wr (he : entry m a) (A : Adm e m a) {u : State} {F : Nat → Bool} {W : BitVec 64 → Prop}
    (c : Ctx e.base e.sha (T0 e) F W u) : u.mem.canWrite (BitVec.ofNat 64 a.cursor + 0#64) 8 = true := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have h : ∀ k, k < 16 → u.mem.canWrite (BitVec.ofNat 64 a.cursor + 0#64 + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    rw [(c.keep _).2, (enter_regs e.state 192).2.2.2.2.2, enter_canWrite, BitVec.add_zero]
    apply (A.writePerm _ (Or.inl _)).2
    unfold Ssz.Layout.Within; bv_omega
  simpa using canWrite_range _ _ 16 0 8 (by omega) h

theorem cur_ws (he : entry m a) : ∀ p, Within (BitVec.ofNat 64 a.cursor + 0#64) 8 p → WS e m a p := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  intro p hp
  exact Or.inl (Or.inl (by unfold Ssz.Layout.Within; unfold Within at hp; bv_omega))

/-- The store of `cursor.pos`. -/
theorem cur_pos_store (he : entry m a) {t u : State} {st : DState} {x : Nat} (hx : x < 2 ^ 64)
    (cur : CurAt m a t st) (so : StoresIn m a st)
    (hm : u.mem = t.mem.write64 (BitVec.ofNat 64 a.cursor + 0#64) (BitVec.ofNat 64 x)) :
    CurAt m a u { st with pos := x } := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have out : ∀ p, ¬Ssz.Layout.Within a.cursor 8 p → u.mem.read8 p = t.mem.read8 p := fun p hp => by
    rw [hm, read8_write64_out]
    intro hw; apply hp; unfold Ssz.Layout.Within; unfold Within at hw; bv_omega
  refine ⟨?_, ?_, fun hw => ?_⟩
  · rw [u64At_read64 _ u.mem (fun _ => rfl), hm, BitVec.add_zero, read64_write64_same, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx]
  · rw [← cur.next]
    exact u64At_congr fun i hi => out _ (by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  · intro p y hl
    rw [← cur.stores hw p y hl]
    simp only [Ssz.Layout.byteAt, Ssz.Layout.addr]
    rw [out _ (fun h => (Ssz.Proofs.Reference.DecodeRequests.region_apart m a he hw _ (so hw p y hl).2).1
      (by unfold Ssz.Layout.Within at h ⊢; omega))]

/-- A container has fewer than 2^59 fields. -/
theorem fl_lt (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) : (nd m a).length ≤ 2 ^ 59 := by
  obtain ⟨h1, h2⟩ := fa_fit he hk (k := (nd m a).length) (Nat.le_refl _)
  have := fa_ge he (nd m a).length
  omega

/-- The step budget of a container call. -/
theorem bud (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) :
    1024 + 4 * ((nd m a).length * (Cb m a + 64)) + 16 * ((nd m a).length * (nd m a).length) ≤ stB m a := by
  have hL := fl_lt he hk
  have hC : 2 ^ 72 ≤ Cb m a := by
    unfold Cb; exact Nat.pow_le_pow_right (by decide) (by have := rank_pos m a; omega)
  have h1 : (nd m a).length * (Cb m a + 64) ≤ 2 ^ 59 * (Cb m a + 64) := Nat.mul_le_mul_right _ hL
  have h2 : (nd m a).length * (nd m a).length ≤ 2 ^ 59 * 2 ^ 59 := Nat.mul_le_mul hL hL
  have h3 := hB m a
  omega

/-- The end word of the `Ctx`. -/
theorem end_word (he : entry m a) (A : Adm e m a) (o : Nat) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 a.ctx + 24#64) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 a.ctx + 24#64) = BitVec.ofNat 64 (endAddr m a) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.ctx + 24#64)] := by
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have r : ∀ q, Ssz.Layout.Within (a.ctx + 24) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  rw [show BitVec.ofNat 64 a.ctx + 24#64 = BitVec.ofNat 64 (a.ctx + 24) from ofNat_add _ _]
  exact ⟨rdok he A (by omega) r, by rw [rd_val0 A (by omega) r]; rfl, good_rd A (by omega) r o⟩

theorem e63 (he : entry m a) : endAddr m a ≤ 2 ^ 63 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h

/-- 2360 to 2376 for field `k < length`: at 2380 (variable) or 2420 (fixed), X10 = flags. -/
theorem head41 (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k n : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 2360) (p : PSx e m a v stf k st n u) (hkl : k < (nd m a).length) :
    ∃ w, Core e m a w (evs ++ [aev e.base 2360 (T0 e).sp false (S0 e.state + BitVec.ofNat 64 184),
        pev e.base 2364 (T0 e).sp, pev e.base 2368 (T0 e).sp,
        aev e.base 2372 (T0 e).sp false (BitVec.ofNat 64 (fa m a k) + BitVec.ofNat 64 24),
        pev e.base 2376 (T0 e).sp]) ∧
      w.pc = e.base + BitVec.ofNat 64 (if fieldVariable ((fsl m a)[k]'(by rw [fsl_len]; exact hkl)) then 2380 else 2420) ∧
      w.mem = u.mem ∧ (∀ j, j ≠ 10#5 → w.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  have hk := p.hF.1
  have hlt := fa_lt_end he hk hkl
  obtain ⟨u1, s1, c1, r1⟩ := ld_loc A core.ctx pc (by decide) i2360 rfl (by decide) (k := 184) (by omega)
  obtain ⟨u2, s2, c2, f2⟩ := step_cmp (ret := ret e) c1 r1.pc (by decide) i2364
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next (ret := ret e) c2 f2.pc (by decide) i2368
    (by rw [f2.pstate, cs_iffF, r1.val, r1.other _ (by decide), p.x28, p.l184, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt fend, Nat.mod_eq_of_lt (by omega)]
        simp only [decide_eq_false_iff_not]; omega)
  obtain ⟨ok, val, g⟩ := frec he A hk hkl (c := 24) (by omega) 2372
  rw [← ofNat_add] at ok val g
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret e) c3 j3.pc (by decide) i2372 rfl (by decide)
    (by rw [j3.regs, f2.regs, r1.other _ (by decide)]; exact p.x28) ok
  have hkl' : k < (fsl m a).length := by rw [fsl_len]; exact hkl
  have hflag : u64At m (fa m a k + 24) = ((fsl m a)[k]'hkl').flags := by rw [fsl_get]; rfl
  have k4 : ∀ j, j ≠ 10#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r4.other _ hj, j3.regs, f2.regs, r1.other _ hj]
  have m4 : u4.mem = u.mem := by rw [r4.mem, j3.mem, f2.mem, r1.mem]
  have lsb : (u4.readReg64 (.gpr 10#5)).getLsbD 0 = fieldVariable ((fsl m a)[k]'hkl') := by
    rw [r4.val, val, hflag, BitVec.getLsbD_ofNat]
    simp [Nat.testBit_zero, fieldVariable]
  have g5 := (good_loc A (c := 184) (by omega) 2360 false).append ((good_pev1 A 2364).append ((good_pev1 A 2368).append
    (g.append (good_pev1 A 2376))))
  by_cases hv : fieldVariable ((fsl m a)[k]'hkl') = true
  · obtain ⟨u5, s5, c5, j5⟩ := step_tbz_next (ret := ret e) c4 r4.pc (by decide) i2376 (by rw [lsb]; exact hv)
    refine ⟨u5, ?_, by rw [j5.pc, if_pos hv], by rw [j5.mem, m4], fun j hj => by rw [j5.regs, k4 j hj]⟩
    have := core.ext (s1.trans (s2.trans (s3.trans (s4.trans s5)))) c5 g5
      (fun j hj => by rw [j5.regs, k4 j (by rcases hj with rfl | rfl | rfl <;> decide)])
      (fun q _ => by rw [j5.mem, m4])
    simpa using this
  · obtain ⟨u5, s5, c5, j5⟩ := step_tbz_taken (ret := ret e) (d := 2420) c4 r4.pc (by decide) i2376 (by decide)
      (by rw [lsb]; simpa using hv)
    refine ⟨u5, ?_, by rw [j5.pc, if_neg hv], by rw [j5.mem, m4], fun j hj => by rw [j5.regs, k4 j hj]⟩
    have := core.ext (s1.trans (s2.trans (s3.trans (s4.trans s5)))) c5 g5
      (fun j hj => by rw [j5.regs, k4 j (by rcases hj with rfl | rfl | rfl <;> decide)])
      (fun q _ => by rw [j5.mem, m4])
    simpa using this

end

end Ssz.ARM64.ssz_decode_value
