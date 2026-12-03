import SszProofs.ARM64.ssz_verify_merkle_proof.StepCall

/-!
ENTER 128 at offset 7968 and LEAVE 128 with RET at offset 8304 of
`ssz_verify_merkle_proof`, in terms of `Ctx`.

`enter_start`: from the entry state, the seven ENTER words reach offset 7996
with `Ctx` (nothing written outside the frame record). `leave_end`: from
`Ctx` at offset 8304, LEAVE and RET return to the caller with SP, X18 and X19
to X30 as at entry, X0 and memory as before LEAVE.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem frame_inStack {S p : BitVec 64} (room : 640 ≤ S.toNat) (h : Within (frameOf S) 96 p) : InStack S p := by
  have hS := S.isLt
  rw [within_iff_nat (by rw [frame_toNat room]; omega), frame_toNat room] at h
  rw [inStack_iff room]; omega

theorem enter_start (F : Frame sha s) (linked : Linked base sha s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 7968) :
    Seg base sha ret s (enterState s 224) (enterTrace base 7968 s.sp 224) ∧
      Ctx base sha s W (enterState s 224) ∧ (enterState s 224).pc = base + BitVec.ofNat 64 7996 ∧
      ∀ j : BitVec 5, j ≠ 29#5 → (enterState s 224).readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  have room := F.room
  have frameW : ∀ k, k < 96 → s.mem.canWrite (frameOf s.sp + BitVec.ofNat 64 k) 1 = true := fun k hk =>
    (F.stackPerm _ (frame_inStack room (within_offset _ k 96 hk (by omega)))).2
  have ready : EnterReady base sha 7968 224 s :=
    ⟨linked, running, pc, F.spAligned, by decide, by decide, by omega, frameW⟩
  have seg := enter_seg (ret := ret) enter_code ready
  obtain ⟨_, l7, st7⟩ := enter_run enter_code ready
  obtain ⟨sp7, pc7, _, _, regs7, mem7⟩ := enter_regs s 224
  refine ⟨seg, ?_, ?_, regs7⟩
  · refine ⟨l7, st7, sp7, regs7 18#5 (by decide), ?_, ?_, ?_⟩
    · rw [mem7]; exact enter_slots _ _ _
    · rw [mem7]
      simp only [enterMem]
      repeat first
        | exact Keep.refl _
        | refine Keep.trans ?_ (keep_write64 _ _ _)
    · intro p h1 _
      rw [mem7]
      apply enter_outside
      intro h
      exact h1 (frame_inStack room h)
  · rw [pc7, pc]; simp only [pc_next]

theorem leave_end {t : State} (F : Frame sha s) (c : Ctx base sha s W t)
    (pc : t.pc = base + BitVec.ofNat 64 8304) :
    Walk base sha (s.readReg64 (x 30)) t (leaveState t 224) (leaveTrace base 8304 (frameOf s.sp) 224) ∧
      (leaveState t 224).sp = s.sp ∧ (leaveState t 224).pc = s.readReg64 (x 30) ∧
      (∀ n, 19 ≤ n → n ≤ 30 → (leaveState t 224).readReg64 (x n) = s.readReg64 (x n)) ∧
      (leaveState t 224).readReg64 (x 18) = s.readReg64 (x 18) ∧
      (leaveState t 224).readReg64 (x 0) = t.readReg64 (x 0) ∧ (leaveState t 224).mem = t.mem := by
  have room := F.room
  have ready : LeaveReady base sha 8304 t := by
    refine ⟨c.linked, c.running, pc, by rw [c.sp]; exact frame_aligned F.spAligned room, ?_⟩
    intro k hk
    rw [c.sp]
    exact (c.keep _).1 (F.stackPerm _ (frame_inStack room (within_offset _ k 96 hk (by omega)))).1
  have walk := leave_walk (ret := s.readReg64 (x 30)) leave_code ready (by rw [c.sp]; exact c.slots.2.1)
  obtain ⟨_, mem, _⟩ := leave_run leave_code ready
  obtain ⟨spF, pcF, regsF⟩ := frame_restores s t 224 c.sp c.slots
  obtain ⟨_, _, _, low⟩ := leave_regs t 224
  rw [c.sp] at walk
  refine ⟨walk, spF, pcF, regsF, ?_, ?_, mem⟩
  · rw [x, low 18#5 (by decide)]; exact c.x18
  · rw [x, low 0#5 (by decide)]

end Ssz.ARM64.ssz_verify_merkle_proof
