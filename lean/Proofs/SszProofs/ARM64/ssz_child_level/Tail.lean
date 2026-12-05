import SszProofs.ARM64.ssz_child_level.Head
import SszProofs.ARM64.ssz_verify_merkle_proof.Step

/-!
`ssz_child_level` from the BL (792) to its return: the BL and the whole call of
`ssz_value_level` (`bl_run`), `mov x0, #0` (796), LEAVE and RET (800 to
824). `from_bl` gives the walk, the callee's `VOut`, and the ABI at return.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut slots_of_frame pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State}

theorem callState_reg (u : State) (off : BitVec 64) (j : BitVec 5) (hj : j ≠ 30#5) :
    (callState u off).readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
  simp only [callState, setPC_read]
  exact read_write_ne _ 30#5 j _ (by decide) hj

/-- `Ctx` across a local call: the callee keeps the registers of `F` (not X30)
and writes inside `W`. -/
theorem call_ctx {s' u f : State} {F : Nat → Bool} {W W' : BitVec 64 → Prop} {off : BitVec 64}
    (c : Ctx base sha s' F W u) (k : Ctx base sha (callState u off) frzR W' f)
    (hF : ∀ n, F n = true → frzR n = true ∧ n ≠ 30) (hW : ∀ p, W' p → W p) : Ctx base sha s' F W f where
  linked := k.linked
  running := k.running
  sp := by rw [k.sp]; simp only [callState, setPC_sp]; rw [sp_writeReg64_gpr]; exact c.sp
  regs := fun j hj => by
    rw [k.regs j (hF _ hj).1, callState_reg u off j (fun h => (hF _ hj).2 (by rw [h]; rfl))]
    exact c.regs j hj
  keep := by
    have : (callState u off).mem = u.mem := by simp only [callState, setPC_mem, mem_writeReg64]
    exact c.keep.trans (this ▸ k.keep)
  same := fun p hp => by
    rw [k.same p (fun h => hp (hW p h))]
    simp only [callState, setPC_mem, mem_writeReg64]
    exact c.same p hp

theorem S0_eq (s : State) : S0 s = s.sp + (0 - BitVec.ofNat 64 128) := s0_sp s

theorem m0_eq (s : State) :
    m0 s = enterMem s.mem (s.sp + (0 - BitVec.ofNat 64 128)) (fun n => s.readReg64 (x n)) :=
  (enter_regs s 128).2.2.2.2.2

theorem frame_notW (E : MEntry base sha s) (p : BitVec 64) (h : Within (S0 s) 96 p) : ¬W s p := by
  rw [S0_eq] at h; exact E.frameOut p h

/-- From the BL to the return. -/
theorem from_bl {u : State} (E : MEntry base sha s) (c : Ctx base sha (s0 s) F18 (W s) u)
    (pc : u.pc = base + BitVec.ofNat 64 792) (h3 : u.readReg64 (.gpr 3#5) = cH s)
    (hsha : base + BitVec.ofNat 64 128 ≠ sha) (perm : LvPerm (callState u blOff))
    (ok : Ok (callState u blOff)) :
    ∃ f fin, Walk base sha (s.readReg64 (.gpr 30#5)) u fin
        (blEv base 792 (S0 s) :: trOf base (callState u blOff) ++ pev base 796 (S0 s) ::
          leaveTrace base 800 (S0 s) 128) ∧
      VOut base sha (callState u blOff) f (GV (callState u blOff)) ∧ fin.mem = f.mem ∧
      fin.sp = s.sp ∧ fin.pc = s.readReg64 (.gpr 30#5) ∧
      (∀ n, 19 ≤ n → n ≤ 30 → fin.readReg64 (x n) = s.readReg64 (x n)) ∧
      fin.readReg64 (x 18) = s.readReg64 (x 18) ∧ fin.readReg64 (x 0) = 0#64 := by
  obtain ⟨f, sg, out, _⟩ := bl_run (ret := s.readReg64 (.gpr 30#5)) c pc hsha perm ok
  have cf : Ctx base sha (s0 s) F18 (W s) f := call_ctx c out.ctx
    (fun n hn => by simp [F18] at hn; subst hn; decide)
    (fun p hp => by
      unfold WL at hp; rw [Lv, callState_reg _ _ _ (by decide), h3] at hp; exact Or.inl (Or.inr hp))
  have fpc : f.pc = base + BitVec.ofNat 64 796 := by
    rw [out.pc]; simp only [callState, setPC_read]
    rw [read_write_eq _ _ _ (by decide), pc, pc_next]
  obtain ⟨f1, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) cf fpc (by decide) i796 (by decide)
    (by decide)
  have sp1 : f1.sp = S0 s := c1.sp
  have frame : ∀ p, Within (S0 s) 96 p → f1.mem.read8 p = (m0 s).read8 p := fun p hp =>
    c1.same p (frame_notW E p hp)
  have slots0 : SlotsHold (m0 s) (S0 s) (fun n => s.readReg64 (x n)) := by
    rw [m0_eq, S0_eq]
    exact enter_slots s.mem (s.sp + (0 - BitVec.ofNat 64 128)) (fun n => s.readReg64 (x n))
  have slots : SlotsHold f1.mem (S0 s) (fun n => s.readReg64 (x n)) := slots_of_frame frame slots0
  have ready : LeaveReady base sha 800 f1 := by
    refine ⟨c1.linked, c1.running, r1.pc, ?_, ?_⟩
    · rw [sp1]; exact (slot_room E).aligned
    · intro k hk
      rw [sp1]
      apply (c1.keep _).1
      have h := enter_canRead s.mem (s.sp + (0 - BitVec.ofNat 64 128)) (fun n => s.readReg64 (x n))
        (S0 s + BitVec.ofNat 64 k) 1 (by rw [S0_eq]; exact (E.stackPerm k (by omega)).1)
      rw [← m0_eq] at h; exact h
  have walk := leave_walk (ret := s.readReg64 (.gpr 30#5)) leave_code ready (by rw [sp1]; exact slots.2.1)
  obtain ⟨_, lmem, _⟩ := leave_run leave_code ready
  obtain ⟨spF, pcF, regsF⟩ := frame_restores s f1 128 (by rw [sp1, S0_eq]) (by rw [← S0_eq]; exact slots)
  obtain ⟨_, _, _, low⟩ := leave_regs f1 128
  refine ⟨f, leaveState f1 128, ?_, out, by rw [lmem, r1.mem], spF, pcF, regsF, ?_, ?_⟩
  · have h := sg.walk (s1.walk walk)
    rw [c.sp, sp1] at h
    simp only [List.cons_append, List.append_assoc, List.nil_append] at h
    exact h
  · rw [x, low 18#5 (by decide), r1.other _ (by decide)]
    rw [cf.regs 18#5 rfl, s0_reg s 18#5 (by decide)]
  · rw [x, low 0#5 (by decide), r1.val]; rfl

end Ssz.ARM64.ssz_child_level
