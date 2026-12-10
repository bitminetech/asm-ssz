import SszProofs.ARM64.ssz_progressive_root.Fold

/-!
The second loop of `ssz_progressive_root` (2036 to 2124) against `spineFold`: from the last
level with data `mm` down to the first level `k`, the turn of `fold_iter` and the step down.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep keep_write64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The cost of one level: its own events, the subtree root call and the hash call. -/
abbrev lvC (m : Bytes) (a : ProgressiveRoot.Args) : Nat := 20 + subStepsP cst K (progLv m a) + 6293

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem fold_loop (he : ProgressiveRoot.entry m a) (A : Adm e m a) (ih : IHSub m a) {s1 : State}
    (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1) {k : Nat} (hk : dp m a = 2 * k) :
    ∀ n mm lo' d' acc t, mm - k = n → k ≤ mm → mm ≤ 32 → d' = 2 * mm → lo' = spineLo mm → lo' < cnt m a →
      FS e m a s1 t 2036 lo' d' acc →
      ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
        FS e m a s1 u 2124 (spineLo k) (2 * k) (spineFold (leafR m a) (cnt m a) (dp m a) lo' d' acc) ∧
        Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a) evs ∧
        evs.length ≤ (n + 1) * lvC m a := by
  intro n
  induction n with
  | zero =>
    intro mm lo' d' acc t hn hkm hm32 hd hlo hlt S
    have hmk : mm = k := by omega
    subst hmk
    obtain ⟨g, evs, sg, F, G, L, -⟩ := fold_iter he A ih c1 so S ⟨mm, hm32, hd, hlo⟩ hlt
    have R := regs_of so F.ctx
    obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) F.ctx F.pc (by decide) i2088
    rw [F.x22, R.x25] at r1
    have hd0 := dpv_lt m a
    have hdle : d' ≤ dp m a := by omega
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 2124) c1' r1.pc (by decide)
      i2092 (by decide) (by
        rw [r1.pstate, ls_ofNat (by omega) hd0]; simpa using hdle)
    have hmem : u2.mem = g.mem := by rw [j2.mem, r1.mem]
    refine ⟨u2, evs ++ itC e.base (S0 e.state), ?_, ⟨c2, j2.pc, c2.sp.trans so.sp, ?_, ?_,
      ⟨by rw [hmem]; exact F.inv.walk, by rw [hmem]; exact F.inv.wsz⟩, ?_⟩, ?_, ?_⟩
    · have h := sg.trans (s1'.trans s2)
      rw [so.sp] at h
      simpa only [itC, List.singleton_append, List.cons_append, Nat.reduceAdd, List.nil_append] using h
    · rw [j2.regs, r1.regs, F.x21, hlo]
    · rw [j2.regs, r1.regs, F.x22, hd]
    · rw [hmem, F.out, spineFold, if_pos hdle]
    · refine G.append (good_pev_list he A (evs := itC e.base (S0 e.state)) ?_)
      intro ev hev
      simp only [itC, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl <;> exact ⟨_, rfl⟩
    · simp only [List.length_append, itC, List.length_cons, List.length_nil, lvC]
      omega
  | succ n ihn =>
    intro mm lo' d' acc t hn hkm hm32 hd hlo hlt S
    obtain ⟨j, rfl⟩ : ∃ j, mm = j + 1 := ⟨mm - 1, by omega⟩
    subst hd hlo
    obtain ⟨g, evs, sg, F, G, L, -⟩ := fold_iter he A ih c1 so S ⟨j + 1, hm32, rfl, rfl⟩ hlt
    have R := regs_of so F.ctx
    have hc := cnt_lt m a
    have hd0 := dpv_lt m a
    have hsl := spineLo_succ j
    have h4 : 0 < 4 ^ j := Nat.pow_pos (by omega)
    have hp2 : 2 ^ (2 * (j + 1) - 2) = 4 ^ j := by
      rw [show 2 * (j + 1) - 2 = 2 * j by omega, two_pow_two_mul]
    have hlo'' : spineLo (j + 1) - 2 ^ (2 * (j + 1) - 2) = spineLo j := by rw [hp2]; omega
    have hlt'' : spineLo j < cnt m a := by omega
    have hd64 : 2 * (j + 1) < 2 ^ 64 := by
      have : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      omega
    have hdgt : ¬(2 * (j + 1) ≤ dp m a) := by omega
    obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) F.ctx F.pc (by decide) i2088
    rw [F.x22, R.x25] at r1
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i2092
      (by rw [r1.pstate, ls_ofNat (by omega) hd0]; simpa using hdgt)
    obtain ⟨u3, s3, c3, r3⟩ := step_subi (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i2096 (by decide)
      (by decide)
    obtain ⟨u4, s4, c4, r4⟩ := step_movz (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i2100 (by decide)
      (by decide)
    obtain ⟨u5, s5, c5, r5⟩ := step_lslv (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i2104 (by decide)
      (by decide)
    obtain ⟨u6, s6, c6, r6⟩ := step_subr (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i2108 (by decide)
      (by decide)
    obtain ⟨u7, s7, c7, j7⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 2036) c6 r6.pc (by decide) i2112
      (by decide)
    have x22n : u3.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (2 * j) := by
      rw [r3.val, j2.regs, r1.regs, F.x22, e2, sub_ofNat hd64 (by omega), show 2 * (j + 1) - 2 = 2 * j by omega]
    have x9n : u5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (4 ^ j) := by
      rw [r5.val, r4.val, r4.other _ (by decide), x22n, toNat_ofNat_lt (by omega),
        Nat.mod_eq_of_lt (by omega : 2 * j < 64), one_shl (by omega), ← two_pow_two_mul]
    have x21n : u6.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (spineLo j) := by
      rw [r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), j2.regs, r1.regs, F.x21,
        x9n, sub_ofNat (by omega) (by omega)]
      congr 1
      omega
    have hmem7 : u7.mem = g.mem := by
      rw [j7.mem, r6.mem, r5.mem, r4.mem, r3.mem, j2.mem, r1.mem]
    have S' : FS e m a s1 u7 2036 (spineLo j) (2 * j)
        (hashPair (subtreeWith (leafR m a) (cnt m a) (spineLo (j + 1)) (2 * (j + 1))) acc) :=
      ⟨c7, j7.pc, c7.sp.trans so.sp, by rw [j7.regs, x21n], by
        rw [j7.regs, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), x22n],
        ⟨by rw [hmem7]; exact F.inv.walk, by rw [hmem7]; exact F.inv.wsz⟩, by rw [hmem7]; exact F.out⟩
    obtain ⟨u, evsR, sgR, FR, GR, LR⟩ := ihn j (spineLo j) (2 * j) _ u7 (by omega) (by omega) (by omega) rfl rfl hlt'' S'
    refine ⟨u, evs ++ (itC e.base (S0 e.state) ++ (itD e.base (S0 e.state) ++ evsR)), ?_, ?_, ?_, ?_⟩
    · have h := sg.trans (s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans sgR)))))))
      rw [so.sp] at h
      simpa only [itC, itD, List.singleton_append, List.cons_append, Nat.reduceAdd, List.nil_append,
        List.append_assoc] using h
    · have e1 : spineFold (leafR m a) (cnt m a) (dp m a) (spineLo (j + 1)) (2 * (j + 1))
          acc = spineFold (leafR m a) (cnt m a) (dp m a) (spineLo j) (2 * j)
          (hashPair (subtreeWith (leafR m a) (cnt m a) (spineLo (j + 1)) (2 * (j + 1))) acc) := by
        rw [spineFold, if_neg hdgt, hlo'', show 2 * (j + 1) - 2 = 2 * j by omega]
      rw [e1]; exact FR
    · refine G.append ((good_pev_list he A (evs := itC e.base (S0 e.state)) ?_).append
        ((good_pev_list he A (evs := itD e.base (S0 e.state)) ?_).append GR))
      · intro ev hev
        simp only [itC, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with rfl | rfl <;> exact ⟨_, rfl⟩
      · intro ev hev
        simp only [itD, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · simp only [List.length_append, itC, itD, List.length_cons, List.length_nil, lvC] at L LR ⊢
      have : (n + 1 + 1) * (20 + subStepsP cst K (progLv m a) + 6293) =
          (n + 1) * (20 + subStepsP cst K (progLv m a) + 6293) + (20 + subStepsP cst K (progLv m a) + 6293) := by ring
      omega

end

end Ssz.ARM64.ssz_progressive_root
