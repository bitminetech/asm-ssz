import SszProofs.ARM64.ssz_verify_merkle_proof.Main

/-!
The depth check, the branch length check and the success path of
`ssz_verify_merkle_proof`, and `run_all`, the whole call by path.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha : BitVec 64} {s : State}

theorem imm16 (n : Nat) (h : n < 65536) : (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- From the entry to the CBZ of the depth at 3312. -/
theorem pre_depth (E : MEntry base sha s) (hg : gOf s ≠ 0#64) :
    ∃ t, Seg base sha (s.readReg64 (x 30)) s t
        (preTrace base s.sp (argG s) ++ [plainEv base 3300 s.sp, plainEv base 3304 s.sp, plainEv base 3308 s.sp]) ∧
      Ctx base sha s (fun _ => False) t ∧ t.pc = base + BitVec.ofNat 64 3312 ∧
      t.readReg64 (x 10) = BitVec.ofNat 64 (depthOf s) ∧ t.readReg64 (x 21) = gOf s ∧
      ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 21#5 → j ≠ 29#5 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  obtain ⟨-, c1, c2, c3, c4, -⟩ := check_code
  obtain ⟨t1, s1, k1, pc1, x21_1, regs1⟩ := pre_run E
  obtain ⟨t2, s2, k2, j2⟩ := step_cbz_next k1 pc1 (by decide) c1 (by rw [x21_1]; exact hg)
  obtain ⟨t3, s3, k3, r3⟩ := step_clz k2 j2.pc (by decide) c2 (by decide) (by decide)
  obtain ⟨t4, s4, k4, r4⟩ := step_movz k3 r3.pc (by decide) c3 (by decide) (by decide)
  obtain ⟨t5, s5, k5, r5⟩ := step_subr k4 r4.pc (by decide) c4 (by decide) (by decide)
  have x21_2 : t2.readReg64 (.gpr 21#5) = gOf s := by rw [j2.regs]; exact x21_1
  refine ⟨t5, ?_, k5, r5.pc, ?_, ?_, ?_⟩
  · have h := (((s1.trans s2).trans s3).trans s4).trans s5
    simpa only [preTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  · rw [x, r5.val]
    simp only [x]
    rw [r4.val, r4.other _ (by decide), r3.val, imm16 63 (by omega), show t2.readReg64 (x 21) = gOf s from x21_2]
    exact depth_eq _ hg
  · rw [x, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), x21_2]
  · intro j h9 h10 h21 h29
    rw [r5.other j h10, r4.other j h10, r3.other j h9, j2.regs, regs1 j h21 h29]

theorem ofNat_depth_zero (s : State) : BitVec.ofNat 64 (depthOf s) = 0#64 ↔ depthOf s = 0 := by
  have := depth_lt s
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rw [Bridge.toNat_ofNat_lt (by omega)] at e
    simpa using e
  · intro h; rw [h]

theorem path_root (E : MEntry base sha s) (hg : gOf s ≠ 0#64) (hd : depthOf s = 0) :
    PathRun base sha s (preTrace base s.sp (argG s) ++ depthTrace base s.sp ++
      [plainEv base 3588 s.sp, plainEv base 3592 s.sp] ++ leaveTrace base 3600 (frameOf s.sp) 224) 0
      (fun f => Done s f 29#64 (fun _ => False)) := by
  obtain ⟨-, -, -, -, -, c5, -⟩ := check_code
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, f18, f19, -⟩ := final_code
  obtain ⟨t1, s1, k1, pc1, x10_1, -, -⟩ := pre_depth E hg
  obtain ⟨t2, s2, k2, j2⟩ := step_cbz_taken (d := 3588) k1 pc1 (by decide) c5 (by decide)
    (by rw [x10_1]; exact (ofNat_depth_zero s).mpr hd)
  obtain ⟨f, walk, done⟩ := exit_b (o := 3588) E k2 j2.pc (by decide) (by decide) f18 f19 (by decide)
  refine ⟨f, _, (s1.trans s2).walk walk, ?_, ?_, done⟩
  · simp only [depthTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  · simp only [depthTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      Nat.zero_mul, Nat.add_zero]

/-- From the entry to the B.NE at 3324. -/
theorem pre_count (E : MEntry base sha s) (hg : gOf s ≠ 0#64) (hd : depthOf s ≠ 0) :
    ∃ t, Seg base sha (s.readReg64 (x 30)) s t
        (preTrace base s.sp (argG s) ++ depthTrace base s.sp ++
          [oneEv base 3316 s.sp false (argB s + 16#64), plainEv base 3320 s.sp]) ∧
      Ctx base sha s (fun _ => False) t ∧ t.pc = base + BitVec.ofNat 64 3324 ∧
      t.pstate.z = decide (cntOf s = BitVec.ofNat 64 (depthOf s)) ∧
      t.readReg64 (x 20) = cntOf s ∧ t.readReg64 (x 21) = gOf s ∧
      ∀ j : BitVec 5, j.toNat < 5 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  obtain ⟨-, -, -, -, -, c5, c6, c7, -⟩ := check_code
  obtain ⟨t1, s1, k1, pc1, x10_1, x21_1, regs1⟩ := pre_depth E hg
  obtain ⟨t2, s2, k2, j2⟩ := step_cbz_next k1 pc1 (by decide) c5
    (by rw [x10_1]; exact fun h => hd ((ofNat_depth_zero s).mp h))
  have x1 : t2.readReg64 (.gpr 1#5) = argB s := by
    rw [j2.regs, regs1 _ (by decide) (by decide) (by decide) (by decide)]; rfl
  obtain ⟨t3, s3, k3, r3⟩ := step_ldr k2 j2.pc (by decide) c6 (by decide) (by decide)
    (by rw [x1]; exact read_ok k2 _ E.cntRead)
  obtain ⟨t4, s4, k4, f4⟩ := step_cmp k3 r3.pc (by decide) c7
  have x20 : t3.readReg64 (x 20) = cntOf s := by
    rw [x, r3.val, x1, read_out k2 _ (hdr_out E 16 (by omega))]; rfl
  refine ⟨t4, ?_, k4, f4.pc, ?_, ?_, ?_, ?_⟩
  · have h := ((s1.trans s2).trans s3).trans s4
    rw [x1] at h
    simpa only [depthTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  · rw [f4.pstate, flags_z, x20]
    rw [x, r3.other _ (by decide), j2.regs, ← x, x10_1]
  · rw [x, f4.regs, ← x]; exact x20
  · rw [x, f4.regs, r3.other _ (by decide), j2.regs, ← x]; exact x21_1
  · intro j hj
    have n9 : j ≠ 9#5 := by intro h; subst h; simp at hj
    have n10 : j ≠ 10#5 := by intro h; subst h; simp at hj
    have n20 : j ≠ 20#5 := by intro h; subst h; simp at hj
    have n21 : j ≠ 21#5 := by intro h; subst h; simp at hj
    have n29 : j ≠ 29#5 := by intro h; subst h; simp at hj
    rw [f4.regs, r3.other j n20, j2.regs, regs1 j n9 n10 n21 n29]

theorem path_len (E : MEntry base sha s) (hg : gOf s ≠ 0#64) (hd : depthOf s ≠ 0)
    (hc : cntOf s ≠ BitVec.ofNat 64 (depthOf s)) :
    PathRun base sha s (preTrace base s.sp (argG s) ++ depthTrace base s.sp ++ countTrace base s.sp (argB s) ++
      [plainEv base 3596 s.sp] ++ leaveTrace base 3600 (frameOf s.sp) 224) 0
      (fun f => Done s f 30#64 (fun _ => False)) := by
  obtain ⟨-, -, -, -, -, -, -, -, c8⟩ := check_code
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, f20⟩ := final_code
  obtain ⟨t1, s1, k1, pc1, z1, -⟩ := pre_count E hg hd
  obtain ⟨t2, s2, k2, j2⟩ := step_bcond_taken (d := 3596) k1 pc1 (by decide) c8 (by decide)
    (by rw [ConditionHolds, z1, decide_eq_false hc]; rfl)
  obtain ⟨f, walk, done⟩ := exit_fall E k2 j2.pc f20
  refine ⟨f, _, (s1.trans s2).walk walk, ?_, ?_, done⟩
  · simp only [countTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  · simp only [countTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      Nat.zero_mul, Nat.add_zero]

theorem path_ok (E : MEntry base sha s) (hg : gOf s ≠ 0#64) (hd : depthOf s ≠ 0)
    (hc : cntOf s = BitVec.ofNat 64 (depthOf s)) :
    PathRun base sha s (preTrace base s.sp (argG s) ++ depthTrace base s.sp ++ countTrace base s.sp (argB s) ++
      setupTrace base s.sp (argL s) (argB s) ++
      loopTrace base sha s.sp (argB s) (offOf s) (gOf s) 0 (cntOf s).toNat ++ finalTrace base s.sp (argR s) (argV s))
      (cntOf s).toNat
      (fun f => Done s f 0#64 (fun p => Within (argV s + 0#64) 8 p) ∧
        f.mem.read64 (argV s + 0#64) = if nodeOf s (cntOf s).toNat = rootOf s then 1#64 else 0#64) := by
  obtain ⟨-, -, -, -, -, -, -, -, c8⟩ := check_code
  have hn : (cntOf s).toNat < 64 := by
    rw [hc, Bridge.toNat_ofNat_lt (by have := depth_lt s; omega)]; exact depth_lt s
  obtain ⟨t1, s1, k1, pc1, z1, x20, x21, args⟩ := pre_count E hg hd
  obtain ⟨t2, s2, k2, j2⟩ := step_bcond_next k1 pc1 (by decide) c8
    (by rw [ConditionHolds, z1, decide_eq_true hc]; rfl)
  obtain ⟨t3, s3, inv3⟩ := setup_run E k2 j2.pc (by rw [x, j2.regs, ← x]; exact x20)
    (by rw [x, j2.regs, ← x]; exact x21) (fun j hj => by rw [j2.regs]; exact args j hj)
  obtain ⟨t4, evs, s4, inv4, filt, len⟩ := loop_run E hn (cntOf s).toNat 0 t3 (by omega) inv3
  obtain ⟨f, walk, sp, pcF, regs, x18, x0, same, valid⟩ := final_run E inv4
  have w : Walk base sha (s.readReg64 (x 30)) s f
      (preTrace base s.sp (argG s) ++ depthTrace base s.sp ++ countTrace base s.sp (argB s) ++
        setupTrace base s.sp (argL s) (argB s) ++ evs ++ finalTrace base s.sp (argR s) (argV s)) := by
    have w0 := (((s1.trans s2).trans s3).trans s4).walk walk
    simpa only [countTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using w0
  refine ⟨f, _, w, ?_, ?_, ⟨⟨sp, pcF, regs, x18, x0, same⟩, valid⟩⟩
  · simp only [List.filter_append, filt]
  · simp only [List.length_append, len]
    omega

/-- The whole call by path. -/
theorem run_all (E : MEntry base sha s) :
    PathRun base sha s (ownTrace base sha s) (callsOf s) (Outcome s) := by
  by_cases hg : gOf s = 0#64
  · rw [ownTrace, ownTraceOf, if_pos hg]
    have hc : callsOf s = 0 := by simp only [callsOf, callsOfV, if_pos hg]
    have hO : Outcome s = fun f => Done s f 24#64 (fun _ => False) := by
      funext f; simp only [Outcome, if_pos hg]
    rw [hc, hO]; exact path_zero E hg
  by_cases hd : depthOf s = 0
  · have hd2 : Nat.log2 (gOf s).toNat = 0 := hd
    rw [ownTrace, ownTraceOf, if_neg hg, if_pos hd2]
    have hc : callsOf s = 0 := by simp only [callsOf, callsOfV, if_neg hg, if_pos hd2]
    have hO : Outcome s = fun f => Done s f 29#64 (fun _ => False) := by
      funext f; simp only [Outcome, if_neg hg, if_pos hd]
    rw [hc, hO]; exact path_root E hg hd
  have hd2 : ¬Nat.log2 (gOf s).toNat = 0 := hd
  by_cases hc0 : cntOf s ≠ BitVec.ofNat 64 (depthOf s)
  · have hc2 : cntOf s ≠ BitVec.ofNat 64 (Nat.log2 (gOf s).toNat) := hc0
    rw [ownTrace, ownTraceOf, if_neg hg, if_neg hd2, if_pos hc2]
    have hc : callsOf s = 0 := by simp only [callsOf, callsOfV, if_neg hg, if_neg hd2, if_pos hc2]
    have hO : Outcome s = fun f => Done s f 30#64 (fun _ => False) := by
      funext f; simp only [Outcome, if_neg hg, if_neg hd, if_pos hc0]
    rw [hc, hO]; exact path_len E hg hd hc0
  · have hc2 : ¬cntOf s ≠ BitVec.ofNat 64 (Nat.log2 (gOf s).toNat) := hc0
    rw [ownTrace, ownTraceOf, if_neg hg, if_neg hd2, if_neg hc2]
    have hc : callsOf s = (cntOf s).toNat := by simp only [callsOf, callsOfV, if_neg hg, if_neg hd2, if_neg hc2]
    have hO : Outcome s = fun f => Done s f 0#64 (fun p => Within (argV s + 0#64) 8 p) ∧
        f.mem.read64 (argV s + 0#64) = if nodeOf s (cntOf s).toNat = rootOf s then 1#64 else 0#64 := by
      funext f; simp only [Outcome, if_neg hg, if_neg hd, if_neg hc0]
    rw [hc, hO]; exact path_ok E hg hd (not_not.mp hc0)

end Ssz.ARM64.ssz_verify_merkle_proof
