import SszProofs.ARM64.MerkleRecStep2

/-!
LEAVE and RET at the end of a stretch of `Ctx` that started after ENTER: the
frame record is untouched, so the caller's X19 to X30 and SP come back, and the
RET returns to the entry X30.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (slots_of_frame)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem leave_ctx {o size : Nat} {u : State} (code : LeaveCode o size)
    (c : Ctx base sha (enterState s size) F W u) (pc : u.pc = base + BitVec.ofNat 64 o)
    (al : (enterState s size).sp.toNat % 16 = 0)
    (frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 size)) 96 p → ¬W p)
    (perm : ∀ k, k < 96 → s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 size) + BitVec.ofNat 64 k) 1 = true)
    (h18 : F 18 = true) :
    Walk base sha (s.readReg64 (x 30)) u (leaveState u size) (leaveTrace base o (enterState s size).sp size) ∧
      (leaveState u size).sp = s.sp ∧
      (∀ n, 19 ≤ n → n ≤ 30 → (leaveState u size).readReg64 (x n) = s.readReg64 (x n)) ∧
      (leaveState u size).readReg64 (x 18) = s.readReg64 (x 18) ∧
      (leaveState u size).readReg64 (x 0) = u.readReg64 (x 0) ∧
      (leaveState u size).mem = u.mem := by
  have spE : (enterState s size).sp = s.sp + (0 - BitVec.ofNat 64 size) := (enter_regs s size).1
  have m0 : (enterState s size).mem = enterMem s.mem (s.sp + (0 - BitVec.ofNat 64 size)) (fun n => s.readReg64 (x n)) :=
    (enter_regs s size).2.2.2.2.2
  have usp : u.sp = s.sp + (0 - BitVec.ofNat 64 size) := by rw [c.sp, spE]
  have frame : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 size)) 96 p →
      u.mem.read8 p = (enterState s size).mem.read8 p := fun p hp => c.same p (frameOut p hp)
  have slots0 : SlotsHold (enterState s size).mem (s.sp + (0 - BitVec.ofNat 64 size)) (fun n => s.readReg64 (x n)) := by
    rw [m0]; exact enter_slots _ _ _
  have slots : SlotsHold u.mem (s.sp + (0 - BitVec.ofNat 64 size)) (fun n => s.readReg64 (x n)) :=
    slots_of_frame frame slots0
  have ready : LeaveReady base sha o u := by
    refine ⟨c.linked, c.running, pc, by rw [c.sp]; exact al, ?_⟩
    intro k hk
    rw [usp]
    apply (c.keep _).1
    rw [m0]
    exact enter_canRead _ _ _ _ 1 (perm k hk)
  have walk := leave_walk (ret := s.readReg64 (x 30)) code ready (by rw [usp]; exact slots.2.1)
  obtain ⟨_, lmem, _⟩ := leave_run code ready
  obtain ⟨spF, _, regsF⟩ := frame_restores s u size usp slots
  obtain ⟨_, _, _, low⟩ := leave_regs u size
  refine ⟨by rw [c.sp] at walk; exact walk, spF, regsF, ?_, ?_, lmem⟩
  · show (leaveState u size).readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
    rw [low 18#5 (by decide), c.regs 18#5 h18]
    exact (enter_regs s size).2.2.2.2.1 18#5 (by decide)
  · show (leaveState u size).readReg64 (.gpr 0#5) = u.readReg64 (.gpr 0#5)
    exact low 0#5 (by decide)

end Ssz.ARM64.MerkleRec
