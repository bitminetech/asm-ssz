import SszProofs.ARM64.ssz_encode_value.Cont2

/-!
The end of `ssz_encode_value`: label 90 (888, `mov x0, #0`), `LEAVE 48` and RET (892 to
916), from a `Ctx` whose start is the state after `ENTER` (`enterState s0 144`) and
whose write set leaves the 96 bytes of saved registers alone. `tail` gives the walk to
the caller's return address and the ABI at return.

Also `p2_off`: 572 to 592 of label 40 (the offset of a variable field in pass 2).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut slots_of_frame)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The frame base after `ENTER 48`. -/
abbrev S0 (s0 : State) : BitVec 64 := s0.sp + (0 - BitVec.ofNat 64 144)

theorem tail {s0 u : State} (c : Ctx base sha (enterState s0 144) F W u) (pc : u.pc = base + BitVec.ofNat 64 5808)
    (f0 : F 0 = false) (f18 : F 18 = true)
    (frameOut : ∀ p, Within (S0 s0) 96 p → ¬W p)
    (frameRd : ∀ k, k < 96 → s0.mem.canRead (S0 s0 + BitVec.ofNat 64 k) 1 = true)
    (al : (S0 s0).toNat % 16 = 0) :
    ∃ fin, Walk base sha (s0.readReg64 (x 30)) u fin (pev base 5808 (S0 s0) :: pev base 5812 (S0 s0) :: leaveTrace base 5828 (S0 s0) 144) ∧
      fin.mem = u.mem ∧ fin.sp = s0.sp ∧ fin.pc = s0.readReg64 (x 30) ∧
      (∀ n, 19 ≤ n → n ≤ 30 → fin.readReg64 (x n) = s0.readReg64 (x n)) ∧
      fin.readReg64 (x 18) = s0.readReg64 (x 18) ∧ fin.readReg64 (x 0) = 0#64 := by
  obtain ⟨esp, _, _, _, ereg, emem⟩ := enter_regs s0 144
  obtain ⟨u0, s0', c0, r0⟩ := step_movz (ret := s0.readReg64 (x 30)) c pc (by decide) i5808 f0 (by decide)
  obtain ⟨u1, s1, c1, j1⟩ := step_b (d := 5828) (ret := s0.readReg64 (x 30)) c0 r0.pc (by decide) i5812 (by decide)
  have sp1 : u1.sp = S0 s0 := by rw [c1.sp, esp]
  have frame : ∀ p, Within (S0 s0) 96 p → u1.mem.read8 p = (enterState s0 144).mem.read8 p := fun p hp =>
    c1.same p (frameOut p hp)
  have slots0 : SlotsHold (enterState s0 144).mem (S0 s0) (fun n => s0.readReg64 (x n)) := by
    rw [emem]; exact enter_slots _ _ _
  have slots : SlotsHold u1.mem (S0 s0) (fun n => s0.readReg64 (x n)) := slots_of_frame frame slots0
  have ready : LeaveReady base sha 5828 u1 := by
    refine ⟨c1.linked, c1.running, j1.pc, by rw [sp1]; exact al, ?_⟩
    intro k hk
    rw [sp1]
    apply (c1.keep _).1
    have h := enter_canRead s0.mem (S0 s0) (fun n => s0.readReg64 (x n)) (S0 s0 + BitVec.ofNat 64 k) 1 (frameRd k hk)
    rw [← emem] at h; exact h
  have walk := leave_walk (ret := s0.readReg64 (x 30)) leave_code ready (by rw [sp1]; exact slots.2.1)
  obtain ⟨_, lmem, _⟩ := leave_run leave_code ready
  obtain ⟨spF, pcF, regsF⟩ := frame_restores s0 u1 144 sp1 slots
  obtain ⟨_, _, _, low⟩ := leave_regs u1 144
  refine ⟨leaveState u1 144, ?_, by rw [lmem, j1.mem, r0.mem], spF, pcF, regsF, ?_, ?_⟩
  · have h := s0'.walk (s1.walk walk)
    rw [esp, sp1] at h
    simpa only [List.cons_append, List.nil_append] using h
  · rw [x, low 18#5 (by decide), j1.regs, r0.other _ (by decide), c.regs 18#5 f18, ereg 18#5 (by decide)]
  · rw [x, low 0#5 (by decide), j1.regs, r0.val]; rfl

variable {s : State}

/-- The events of the offset of a variable field in pass 2: the offset in both modes (5464 to
5476), then `ctx.write` (5480, 5484) and in write mode the store (5488, 5492). -/
def off2Tr (base S X K T R wr : BitVec 64) (so : BitVec 64) : List Event :=
  [aev base 5464 S false (K + 0#64), pev base 5468 S, pev base 5472 S, pev base 5476 S,
    aev base 5480 S false (X + 16#64), pev base 5484 S] ++
    (if wr = 0#64 then [] else [aev base 5488 S false (R + 16#64), bev base 5492 S true (T + (so <<< 0)) 4])

/-- 5464 to 5496: the offset `cursor.out - X27` of the variable field at record X24 = `R` is below
2^32 (no refusal); in write mode it is stored as 4 bytes at X27 + `ssz_offset`. -/
theorem p2_off {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5464)
    (f11 : F 11 = false) (f12 : F 12 = false) (f13 : F 13 = false) {K X wr C R : BitVec 64}
    (h21 : t.readReg64 (.gpr 21#5) = K) (h19 : t.readReg64 (.gpr 19#5) = X) (h24 : t.readReg64 (.gpr 24#5) = R)
    (cs : CurS s W K X) (hwr : s.mem.read64 (X + 16#64) = wr) (hC : t.mem.read64 (K + 0#64) = C)
    (hfit : (C - t.readReg64 (.gpr 27#5)) >>> 32 = 0#64)
    (okO : RdOk s W (R + 16#64))
    (dst : wr ≠ 0#64 →
      (∀ i, i < 4 → s.mem.canWrite (t.readReg64 (.gpr 27#5) + (s.mem.read64 (R + 16#64) <<< 0) + BitVec.ofNat 64 i) 1 = true) ∧
      ∀ p, Within (t.readReg64 (.gpr 27#5) + (s.mem.read64 (R + 16#64) <<< 0)) 4 p → W p) :
    ∃ u, Seg base sha ret t u (off2Tr base s.sp X K (t.readReg64 (.gpr 27#5)) R wr (s.mem.read64 (R + 16#64))) ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 5496 ∧
      u.mem = (if wr = 0#64 then t.mem else t.mem.write32 (t.readReg64 (.gpr 27#5) + (s.mem.read64 (R + 16#64) <<< 0))
        ((C - t.readReg64 (.gpr 27#5)).truncate 32)) ∧
      (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have cur := cs.cur c
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret) c pc (by decide) i5464 f12 (by decide)
    (by rw [h21]; exact cur.1)
  rw [h21] at s1 r1
  rw [hC] at r1
  have e27 : u1.readReg64 (.gpr 27#5) = t.readReg64 (.gpr 27#5) := r1.other _ (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_subr (ret := ret) c1 r1.pc (by decide) i5468 f12 (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_lsr (ret := ret) c2 r2.pc (by decide) i5472 (by decide) f13 (by decide)
  have e13 : u3.readReg64 (.gpr 13#5) = 0#64 := by
    rw [r3.val, r2.val, r1.val, e27]; exact hfit
  obtain ⟨u4, s4, c4, j4⟩ := step_cbnz_next (ret := ret) c3 r3.pc (by decide) i5476 e13
  have m4 : u4.mem = t.mem := by rw [j4.mem, r3.mem, r2.mem, r1.mem]
  have g4 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 13#5 → u4.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j a b => by
    rw [j4.regs, r3.other _ b, r2.other _ a, r1.other _ a]
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret) c4 j4.pc (by decide) i5480 f11 (by decide)
    (by rw [g4 _ (by decide) (by decide), h19]) cs.okX
  rw [hwr] at r5
  by_cases hw : wr = 0#64
  · obtain ⟨u6, s6, c6, j6⟩ := step_cbz_taken (d := 5496) (ret := ret) c5 r5.pc (by decide) i5484 (by decide)
      (by rw [r5.val, hw])
    refine ⟨u6, ?_, c6, j6.pc, by rw [if_pos hw, j6.mem, r5.mem, m4], fun j a b d => ?_⟩
    · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
      simpa only [off2Tr, if_pos hw, List.append_nil, List.cons_append, List.nil_append] using h
    · rw [j6.regs, r5.other _ a, g4 j b d]
  · obtain ⟨u6, s6, c6, j6⟩ := step_cbz_next (ret := ret) c5 r5.pc (by decide) i5484 (by rw [r5.val]; exact hw)
    have m6 : u6.mem = t.mem := by rw [j6.mem, r5.mem, m4]
    have e24 : u6.readReg64 (.gpr 24#5) = R := by
      rw [j6.regs, r5.other _ (by decide), g4 _ (by decide) (by decide), h24]
    obtain ⟨u7, s7, c7, r7⟩ := step_ld (ret := ret) c6 j6.pc (by decide) i5488 f13 (by decide) e24 okO
    have e27' : u7.readReg64 (.gpr 27#5) = t.readReg64 (.gpr 27#5) := by
      rw [r7.other _ (by decide), j6.regs, r5.other _ (by decide), g4 _ (by decide) (by decide)]
    have e12' : u7.readReg64 (.gpr 12#5) = C - t.readReg64 (.gpr 27#5) := by
      rw [r7.other _ (by decide), j6.regs, r5.other _ (by decide), j4.regs, r3.other _ (by decide), r2.val, r1.val,
        e27]
    obtain ⟨dw, dW⟩ := dst hw
    obtain ⟨u8, s8, c8, pc8, m8, g8, _⟩ := step_str_w_reg (ret := ret) c7 r7.pc (by decide) i5492
      (by rw [e27', r7.val, r7.mem, m6]
          exact caller_write_of_bytes _ _ _ fun i hi => by rw [(c.keep _).2]; exact dw i hi)
      (by rw [e27', r7.val]; exact dW)
    rw [e27', r7.val] at s8 m8
    refine ⟨u8, ?_, c8, pc8, ?_, fun j a b d => ?_⟩
    · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
      simpa only [off2Tr, if_neg hw, List.cons_append, List.nil_append] using h
    · rw [if_neg hw, m8, r7.mem, m6, e12']
    · rw [g8, r7.other _ d, j6.regs, r5.other _ a, g4 j b d]

end Ssz.ARM64.ssz_encode_value
