import SszProofs.ARM64.ssz_encode_value.Tail

/-! The encoder's refusal exits restore `cursor.out` before LEAVE. -/
namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_value_level (Ctx pev aev)
open Ssz.ARM64.ssz_verify_merkle_proof (slots_of_frame)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha : BitVec 64} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem refusal_tail {s u : State} {K saved : BitVec 64}
    (C : Ctx base sha (enterState s 144) F W u) (pc : u.pc = base + BitVec.ofNat 64 5820)
    (f9 : F 9 = false) (f18 : F 18 = true) (cursor : u.readReg64 (x 21) = K)
    (saved_out : u.mem.read64 (S0 s + 136#64) = saved)
    (saved_read : u.mem.canRead (S0 s + 136#64) 8 = true)
    (cursor_write : u.mem.canWrite K 8 = true) (cursor_region : ∀ p, Within K 8 p → W p)
    (frameOut : ∀ p, Within (S0 s) 96 p → ¬W p)
    (frameRd : ∀ k, k < 96 → s.mem.canRead (S0 s + BitVec.ofNat 64 k) 1 = true)
    (aligned : (S0 s).toNat % 16 = 0) :
    ∃ fin, Walk base sha (s.readReg64 (x 30)) u fin
        (aev base 5820 (S0 s) false (S0 s + 136#64) ::
          aev base 5824 (S0 s) true K :: leaveTrace base 5828 (S0 s) 144) ∧
      fin.mem = u.mem.write64 K saved ∧ fin.sp = s.sp ∧ fin.pc = s.readReg64 (x 30) ∧
      (∀ n, 19 ≤ n → n ≤ 30 → fin.readReg64 (x n) = s.readReg64 (x n)) ∧
      fin.readReg64 (x 18) = s.readReg64 (x 18) ∧ fin.readReg64 (x 0) = u.readReg64 (x 0) := by
  obtain ⟨enterSp, _, _, _, enterReg, enterMem⟩ := enter_regs s 144
  have sp : u.sp = S0 s := by rw [C.sp, enterSp]
  have spReg : u.readReg64 .sp = u.sp := rfl
  have rd := exec_ldr_off (program base sha) u (.gpr 9#5) .sp 136#64 (spAligned_of_toNat u (by rw [sp]; exact aligned))
    (by rw [spReg, sp]; exact saved_read)
  obtain ⟨v, load, Cv, L⟩ := step_reg (ret := s.readReg64 (x 30)) C pc (by decide) i5820 rfl rd f9 (by decide)
  have eventEq : mkEvent sha (.ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 136#64)) u =
      aev base 5820 (S0 s) false (S0 s + 136#64) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, aev, pc, sp, spReg]
  rw [eventEq] at load
  have keepCursor : v.readReg64 (.gpr 21#5) = K := (L.other _ (by decide)).trans cursor
  have save : v.readReg64 (.gpr 9#5) = saved := by rw [L.val, spReg, sp, saved_out]
  obtain ⟨w, store, Cw, wp, wm, wr, _⟩ := step_str (ret := s.readReg64 (x 30)) Cv L.pc (by decide) i5824
    (by rw [keepCursor, BitVec.add_zero, L.mem]; exact cursor_write)
    (by rw [keepCursor, BitVec.add_zero]; exact cursor_region)
  rw [keepCursor, BitVec.add_zero] at store wm
  have wsp : w.sp = S0 s := Cw.sp.trans enterSp
  have initSlots : SlotsHold (enterState s 144).mem (S0 s) (fun n => s.readReg64 (x n)) := by
    rw [enterMem]; exact enter_slots _ _ _
  have slots : SlotsHold w.mem (S0 s) (fun n => s.readReg64 (x n)) :=
    slots_of_frame (fun p hp => Cw.same p (frameOut p hp)) initSlots
  have ready : LeaveReady base sha 5828 w := by
    refine ⟨Cw.linked, Cw.running, wp, by rw [wsp]; exact aligned, ?_⟩
    intro k hk
    rw [wsp]
    apply (Cw.keep _).1
    rw [enterMem]
    exact enter_canRead s.mem (S0 s) (fun n => s.readReg64 (x n)) (S0 s + BitVec.ofNat 64 k) 1 (frameRd k hk)
  have exit := leave_walk (ret := s.readReg64 (x 30)) leave_code ready (by rw [wsp]; exact slots.2.1)
  obtain ⟨_, finalMem, _⟩ := leave_run leave_code ready
  obtain ⟨finalSp, finalPC, finalRegs⟩ := frame_restores s w 144 wsp slots
  obtain ⟨_, _, _, low⟩ := leave_regs w 144
  refine ⟨leaveState w 144, ?_, by rw [finalMem, wm, L.mem, save], finalSp, finalPC, finalRegs, ?_, ?_⟩
  · rw [wsp] at exit
    rw [enterSp] at store
    exact load.walk (store.walk exit)
  · rw [x, low 18#5 (by decide), Cw.regs 18#5 f18, enterReg 18#5 (by decide)]
  · rw [x, low 0#5 (by decide), wr, L.other _ (by decide)]

end Ssz.ARM64.ssz_encode_value
