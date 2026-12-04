import SszProofs.ARM64.ssz_value_level.Top

/-!
The whole call of `ssz_value_level` from its entry state: `vrun` gives the
call (`Walk`), its events `trOf` and the state at return (`VOut` with the
`Level` fields `GV`).
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha : BitVec 64} {s : State}

theorem vrun (linked : Linked base sha s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 4832) (perm : LvPerm s) (ok : Ok s) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) s f (trOf base s) ∧ VOut base sha s f (GV s) := by
  obtain ⟨t, pre, ct, pct, lt, h9, h10, h11, h12⟩ := pro (Ctx.start linked running) pc perm ok
  unfold trOf trV GV
  by_cases hf : vForm s = 0#64
  · rw [if_neg (not_not.mpr hf), if_neg (not_not.mpr hf)]
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (d := 4920) ct pct (by decide) i4896 (by decide) (by rw [h11, hf])
    obtain ⟨u2, s2, c2, r2⟩ := step_ld c1 j1.pc (by decide) i4920 rfl (by decide) (c1.regs 1#5 rfl) ok.n24
    have a9 : u2.readReg64 (.gpr 9#5) = vP s := by rw [r2.other _ (by decide), j1.regs, h9]
    have a10 : u2.readReg64 (.gpr 10#5) = vB s := by rw [r2.other _ (by decide), j1.regs, h10]
    have a12 : u2.readReg64 (.gpr 12#5) = vKind s := by rw [r2.other _ (by decide), j1.regs, h12]
    have l2 := r2.mem ▸ j1.mem ▸ lt
    by_cases hz : vSsz s = 0#64
    · rw [if_pos hz, if_pos hz]
      obtain ⟨u3, s3, c3, j3⟩ := step_cbz_taken (d := 4968) c2 r2.pc (by decide) i4924 (by decide)
        (by rw [r2.val]; exact hz)
      obtain ⟨f, w, out⟩ := b20 c3 j3.pc perm (j3.mem ▸ l2) (by rw [j3.regs, a9]) (by rw [j3.regs, a10])
        (by rw [j3.regs, a12])
        ⟨(ok.partP hf hz).1, (ok.partP hf hz).2, fun h => ok.n8,
          fun h9k h4 h6 => ok23 ok (ok.elem.2 (fun _ => hz) h9k h4 h6)⟩
      exact ⟨f, (pre.trans (s1.trans (s2.trans s3))).walk w, out⟩
    rw [if_neg hz, if_neg hz]
    obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next c2 r2.pc (by decide) i4924 (by rw [r2.val]; exact hz)
    obtain ⟨u4, s4, c4, f4⟩ := step_cmpi c3 j3.pc (by decide) i4928
    have k3 : u3.readReg64 (.gpr 12#5) = vKind s := by rw [j3.regs, a12]
    have b9 : u4.readReg64 (.gpr 9#5) = vP s := by rw [f4.regs, j3.regs, a9]
    have l4 := f4.mem ▸ j3.mem ▸ l2
    by_cases h9k : vKind s = 9#64
    · rw [if_pos h9k, if_pos h9k]
      obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (d := 5172) c4 f4.pc (by decide) i4932 (by decide)
        (by rw [cond_eq f4.pstate k3, h9k]; rfl)
      obtain ⟨f, w, out⟩ := b40 c5 j5.pc perm (j5.mem ▸ l4) (by rw [j5.regs, b9]) ok.n8
      exact ⟨f, (pre.trans (s1.trans (s2.trans (s3.trans (s4.trans s5))))).walk w, out⟩
    rw [if_neg h9k, if_neg h9k]
    obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next c4 f4.pc (by decide) i4932
      (by rw [cond_eq f4.pstate k3]; exact decide_eq_false h9k)
    obtain ⟨u6, s6, c6, f6⟩ := step_cmpi c5 j5.pc (by decide) i4936
    have k5 : u5.readReg64 (.gpr 12#5) = vKind s := by rw [j5.regs, f4.regs, k3]
    have l6 := f6.mem ▸ j5.mem ▸ l4
    have pre6 := pre.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))))
    by_cases h7k : vKind s = 7#64
    · rw [if_pos h7k, if_pos h7k]
      obtain ⟨u7, s7, c7, j7⟩ := step_bcond_next c6 f6.pc (by decide) i4940
        (by rw [cond_ne f6.pstate k5, h7k]; rfl)
      obtain ⟨u8, s8, c8, r8⟩ := step_ld c7 j7.pc (by decide) i4944 rfl (by decide) (c7.regs 1#5 rfl) ok.n16
      obtain ⟨u9, s9, c9, r9⟩ := step_ld c8 r8.pc (by decide) i4948 rfl (by decide) (c8.regs 0#5 rfl) ok.c0
      obtain ⟨u10, s10, c10, r10⟩ := step_movz c9 r9.pc (by decide) i4952 rfl (by decide)
      obtain ⟨u11, s11, c11, r11⟩ := step_madd c10 r10.pc (by decide) i4956 rfl (by decide)
      obtain ⟨u12, s12, c12, r12⟩ := step_ld c11 r11.pc (by decide) i4960 rfl (by decide) (c11.regs 1#5 rfl) ok.n8
      obtain ⟨u13, s13, c13, j13⟩ := step_b (d := 5084) c12 r12.pc (by decide) i4964 (by decide)
      have e15 : u13.readReg64 (.gpr 15#5) = EA s := by
        rw [j13.regs, r12.other _ (by decide), r11.val, r10.val, r10.other _ (by decide),
          r10.other _ (by decide), r9.val, r9.other _ (by decide), r8.val]
        rfl
      obtain ⟨f, w, out⟩ := b30 c13 j13.pc perm (j13.mem ▸ r12.mem ▸ r11.mem ▸ r10.mem ▸ r9.mem ▸ r8.mem ▸ j7.mem ▸ l6)
        (by rw [j13.regs, r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide),
          r9.other _ (by decide), r8.other _ (by decide), j7.regs, f6.regs, j5.regs, b9])
        (by rw [j13.regs, r12.val]) e15 (ok.elem.1 hf hz h7k)
      exact ⟨f, (pre6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans s13))))))).walk w,
        out⟩
    rw [if_neg h7k, if_neg h7k]
    obtain ⟨u7, s7, c7, j7⟩ := step_bcond_taken (d := 5200) c6 f6.pc (by decide) i4940 (by decide)
      (by rw [cond_ne f6.pstate k5]; simp only [Bool.not_eq_true']; exact decide_eq_false h7k)
    obtain ⟨f, w, out⟩ := b50 c7 j7.pc perm (j7.mem ▸ l6) (by rw [j7.regs, f6.regs, j5.regs, b9])
      (by rw [j7.regs, f6.regs, j5.regs, f4.regs, j3.regs, r2.val])
    exact ⟨f, (pre6.trans s7).walk w, out⟩
  · rw [if_pos hf, if_pos hf]
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next ct pct (by decide) i4896 (by rw [h11]; exact hf)
    obtain ⟨u2, s2, c2, f2⟩ := step_cmpi c1 j1.pc (by decide) i4900
    have k1 : u1.readReg64 (.gpr 12#5) = vKind s := by rw [j1.regs, h12]
    have a9 : u2.readReg64 (.gpr 9#5) = vP s := by rw [f2.regs, j1.regs, h9]
    have l2 := f2.mem ▸ j1.mem ▸ lt
    by_cases h9k : vKind s = 9#64
    · rw [if_pos h9k, if_pos h9k]
      obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (d := 5172) c2 f2.pc (by decide) i4904 (by decide)
        (by rw [cond_eq f2.pstate k1, h9k]; rfl)
      obtain ⟨f, w, out⟩ := b40 c3 j3.pc perm (j3.mem ▸ l2) (by rw [j3.regs, a9]) ok.n8
      exact ⟨f, (pre.trans (s1.trans (s2.trans s3))).walk w, out⟩
    rw [if_neg h9k, if_neg h9k]
    obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next c2 f2.pc (by decide) i4904
      (by rw [cond_eq f2.pstate k1]; exact decide_eq_false h9k)
    obtain ⟨u4, s4, c4, r4⟩ := step_mov c3 j3.pc (by decide) i4908 rfl (by decide)
    obtain ⟨u5, s5, c5, r5⟩ := step_addi c4 r4.pc (by decide) i4912 rfl (by decide)
    obtain ⟨u6, s6, c6, j6⟩ := step_b (d := 4968) c5 r5.pc (by decide) i4916 (by decide)
    have e9 : u6.readReg64 (.gpr 9#5) = vP s + 8#64 := by
      rw [j6.regs, r5.val, r4.other _ (by decide), j3.regs, a9]; rfl
    have e10 : u6.readReg64 (.gpr 10#5) = vP s := by
      rw [j6.regs, r5.other _ (by decide), r4.val, j3.regs, a9]
    have e12 : u6.readReg64 (.gpr 12#5) = vKind s := by
      rw [j6.regs, r5.other _ (by decide), r4.other _ (by decide), j3.regs, f2.regs, k1]
    obtain ⟨f, w, out⟩ := b20 c6 j6.pc perm (j6.mem ▸ r5.mem ▸ r4.mem ▸ j3.mem ▸ l2) e9 e10 e12
      ⟨(ok.partN hf h9k).1, (ok.partN hf h9k).2, fun h => absurd h h9k,
        fun _ h4 h6 => ok23 ok (ok.elem.2 (fun h => absurd h hf) h9k h4 h6)⟩
    exact ⟨f, (pre.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))))).walk w, out⟩

end Ssz.ARM64.ssz_value_level
