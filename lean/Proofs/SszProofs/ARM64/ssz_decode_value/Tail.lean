import SszProofs.ARM64.ssz_decode_value.Frame

/-!
The two ends of `ssz_decode_value`, from a `Ctx` whose start is the state after `ENTER`
(`enterState s0 192`) and whose write set leaves the 96 bytes of saved registers alone.

- `leave_tail`: `LEAVE 96` and RET (8468 to 8492): the walk to the caller's return
  address, X0 kept.
- `tail_ok`: label 289 (8336 `mov x0, #0`, 8340 `b 299`), then LEAVE: X0 = 0.
- `tail_err`: label 280 (8460 `ldp x9, x10, [sp, #128]`, 8464 `stp x9, x10, [x21]`: the
  cursor at entry back in place), then LEAVE: X0 kept (the refusal code).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut slots_of_frame)
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.ARM64.MerkleRec (pairEv)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem leave_tail {s0 u : State} (c : Ctx base sha (enterState s0 192) F W u)
    (pc : u.pc = base + BitVec.ofNat 64 8468) (f18 : F 18 = true)
    (frameOut : ∀ p, Within (S0 s0) 96 p → ¬W p)
    (frameRd : ∀ k, k < 96 → s0.mem.canRead (S0 s0 + BitVec.ofNat 64 k) 1 = true)
    (al : (S0 s0).toNat % 16 = 0) :
    ∃ fin, Walk base sha (s0.readReg64 (x 30)) u fin (leaveTrace base 8468 (S0 s0) 192) ∧
      fin.mem = u.mem ∧ fin.sp = s0.sp ∧ fin.pc = s0.readReg64 (x 30) ∧
      (∀ n, 19 ≤ n → n ≤ 30 → fin.readReg64 (x n) = s0.readReg64 (x n)) ∧
      fin.readReg64 (x 18) = s0.readReg64 (x 18) ∧ fin.readReg64 (x 0) = u.readReg64 (x 0) := by
  obtain ⟨esp, _, _, _, ereg, emem⟩ := enter_regs s0 192
  have sp1 : u.sp = S0 s0 := by rw [c.sp, esp]
  have frame : ∀ p, Within (S0 s0) 96 p → u.mem.read8 p = (enterState s0 192).mem.read8 p := fun p hp =>
    c.same p (frameOut p hp)
  have slots0 : SlotsHold (enterState s0 192).mem (S0 s0) (fun n => s0.readReg64 (x n)) := by
    rw [emem]; exact enter_slots _ _ _
  have slots : SlotsHold u.mem (S0 s0) (fun n => s0.readReg64 (x n)) := slots_of_frame frame slots0
  have ready : LeaveReady base sha 8468 u := by
    refine ⟨c.linked, c.running, pc, by rw [sp1]; exact al, ?_⟩
    intro k hk
    rw [sp1]
    apply (c.keep _).1
    have h := enter_canRead s0.mem (S0 s0) (fun n => s0.readReg64 (x n)) (S0 s0 + BitVec.ofNat 64 k) 1 (frameRd k hk)
    rw [← emem] at h; exact h
  have walk := leave_walk (ret := s0.readReg64 (x 30)) leave_code ready (by rw [sp1]; exact slots.2.1)
  obtain ⟨_, lmem, _⟩ := leave_run leave_code ready
  obtain ⟨spF, pcF, regsF⟩ := frame_restores s0 u 192 sp1 slots
  obtain ⟨_, _, _, low⟩ := leave_regs u 192
  refine ⟨leaveState u 192, by rw [sp1] at walk; exact walk, lmem, spF, pcF, regsF, ?_, ?_⟩
  · rw [x, low 18#5 (by decide), c.regs 18#5 f18, ereg 18#5 (by decide)]
  · rw [x, low 0#5 (by decide)]

theorem tail_ok {s0 u : State} (c : Ctx base sha (enterState s0 192) F W u)
    (pc : u.pc = base + BitVec.ofNat 64 8336) (f0 : F 0 = false) (f18 : F 18 = true)
    (frameOut : ∀ p, Within (S0 s0) 96 p → ¬W p)
    (frameRd : ∀ k, k < 96 → s0.mem.canRead (S0 s0 + BitVec.ofNat 64 k) 1 = true)
    (al : (S0 s0).toNat % 16 = 0) :
    ∃ fin, Walk base sha (s0.readReg64 (x 30)) u fin
        (pev base 8336 (S0 s0) :: pev base 8340 (S0 s0) :: leaveTrace base 8468 (S0 s0) 192) ∧
      fin.mem = u.mem ∧ fin.sp = s0.sp ∧ fin.pc = s0.readReg64 (x 30) ∧
      (∀ n, 19 ≤ n → n ≤ 30 → fin.readReg64 (x n) = s0.readReg64 (x n)) ∧
      fin.readReg64 (x 18) = s0.readReg64 (x 18) ∧ fin.readReg64 (x 0) = 0#64 := by
  obtain ⟨esp, _⟩ := enter_regs s0 192
  obtain ⟨u1, s1, c1, r1⟩ := step_movz (ret := s0.readReg64 (x 30)) c pc (by decide) i8336 f0 (by decide)
  obtain ⟨u2, s2, c2, j2⟩ := step_b (ret := s0.readReg64 (x 30)) (d := 8468) c1 r1.pc (by decide) i8340 (by decide)
  obtain ⟨fin, w, fmem, fsp, fpc, fregs, f18', f0'⟩ := leave_tail c2 j2.pc f18 frameOut frameRd al
  refine ⟨fin, ?_, by rw [fmem, j2.mem, r1.mem], fsp, fpc, fregs, f18', ?_⟩
  · have h := s1.walk (s2.walk w)
    rw [esp] at h
    simpa only [List.cons_append, List.nil_append] using h
  · rw [f0', x, j2.regs, r1.val]; rfl

theorem tail_err {s0 u : State} (c : Ctx base sha (enterState s0 192) F W u)
    (pc : u.pc = base + BitVec.ofNat 64 8460) (f9 : F 9 = false) (f10 : F 10 = false) (f18 : F 18 = true)
    (frameOut : ∀ p, Within (S0 s0) 96 p → ¬W p)
    (frameRd : ∀ k, k < 96 → s0.mem.canRead (S0 s0 + BitVec.ofNat 64 k) 1 = true)
    (al : (S0 s0).toNat % 16 = 0) {K : BitVec 64} (h21 : u.readReg64 (.gpr 21#5) = K)
    (lr1 : u.mem.canRead (S0 s0 + 128#64) 8 = true) (lr2 : u.mem.canRead (S0 s0 + 128#64 + 8#64) 8 = true)
    (cw1 : u.mem.canWrite (K + 0#64) 8 = true) (cw2 : u.mem.canWrite (K + 0#64 + 8#64) 8 = true)
    (cW : ∀ p, Within (K + 0#64) 8 p ∨ Within (K + 0#64 + 8#64) 8 p → W p) :
    ∃ fin, Walk base sha (s0.readReg64 (x 30)) u fin
        (pairEv base 8460 (S0 s0) false (S0 s0 + 128#64) :: pairEv base 8464 (S0 s0) true (K + 0#64) ::
          leaveTrace base 8468 (S0 s0) 192) ∧
      fin.mem = (u.mem.write64 (K + 0#64) (u.mem.read64 (S0 s0 + 128#64))).write64 (K + 0#64 + 8#64)
        (u.mem.read64 (S0 s0 + 128#64 + 8#64)) ∧
      fin.sp = s0.sp ∧ fin.pc = s0.readReg64 (x 30) ∧
      (∀ n, 19 ≤ n → n ≤ 30 → fin.readReg64 (x n) = s0.readReg64 (x n)) ∧
      fin.readReg64 (x 18) = s0.readReg64 (x 18) ∧ fin.readReg64 (x 0) = u.readReg64 (x 0) := by
  obtain ⟨esp, _⟩ := enter_regs s0 192
  have sp1 : u.sp = S0 s0 := by rw [c.sp, esp]
  have spr : u.readReg64 .sp = S0 s0 := by rw [readReg64_sp, sp1]
  obtain ⟨u1, s1, c1, pc1, mem1, v9, v10, oth1, sp1', _⟩ := step_ldp (ret := s0.readReg64 (x 30))
    (r1 := 9#5) (r2 := 10#5) c pc (by decide) i8460
    (spAligned_of_toNat u (by rw [sp1]; exact al)) f9 f10 (by decide) (by decide) (by decide)
    (by rw [spr]; exact lr1) (by rw [spr]; exact lr2)
  have k21 : u1.readReg64 (.gpr 21#5) = K := by rw [oth1 _ (by decide) (by decide), h21]
  obtain ⟨u2, s2, c2, pc2, mem2, regs2, _, _⟩ := step_stp (ret := s0.readReg64 (x 30)) (b := .gpr 21#5)
    c1 pc1 (by decide) i8464 rfl
    (by rw [k21, mem1]; exact cw1) (by rw [k21, mem1]; exact cw2) (by rw [k21]; exact cW)
  obtain ⟨fin, w, fmem, fsp, fpc, fregs, f18', f0'⟩ := leave_tail c2 pc2 f18 frameOut frameRd al
  refine ⟨fin, ?_, ?_, fsp, fpc, fregs, f18', ?_⟩
  · have h := s1.walk (s2.walk w)
    rw [esp, spr, k21] at h
    simpa only [List.cons_append, List.nil_append] using h
  · rw [fmem, mem2, k21, mem1, v9, v10, spr]
  · rw [f0', x, regs2, oth1 _ (by decide) (by decide)]

end Ssz.ARM64.ssz_decode_value
