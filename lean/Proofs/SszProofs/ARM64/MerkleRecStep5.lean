import SszProofs.ARM64.MerkleRecStep4
import SszProofs.ARM64.ssz_verify_merkle_proof.Exec

/-!
Traced steps of `ssz_subtree_root` under `MerkleRec.Ctx`: LSLV, LSRV, TBZ on bit 0
(both ways) and LDP of two doublewords at a register plus an offset (the COPY32 loads).
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut JumpOut pc_next pc_jump exec_tbz0 exec_lsrv)

set_option maxRecDepth 100000

section
variable (prog : Program) (s : State)

theorem exec_lslv (rd rn rm : Reg) :
    prog.evalInst (.dataProc2 .W64 .LSLV rd rn rm) s =
      (s.writeReg64 rd (s.readReg64 rn <<< ((s.readReg64 rm).toNat % 64))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64]

end

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem step_lslv {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc2 .W64 .LSLV (.gpr rd) rn rm)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn <<< ((t.readReg64 rm).toNat % 64)) :=
  step_plainReg c pc ho code rfl (exec_lslv _ _ _ _ _) rfl hF h31

theorem step_lsrv {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc2 .W64 .LSRV (.gpr rd) rn rm)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn >>> ((t.readReg64 rm).toNat % 64)) :=
  step_plainReg c pc ho code rfl (exec_lsrv _ _ _ _ _) rfl hF h31

theorem step_tbz_taken {t : State} {o d : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.tbz w false rt 0 off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (clear : (t.readReg64 rt).getLsbD 0 = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.tbz w false rt 0 off) t = t.setPC (t.pc + off) := by
    rw [exec_tbz0, if_pos clear]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_tbz_next {t : State} {o : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.tbz w false rt 0 off)) (set : (t.readReg64 rt).getLsbD 0 = true) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.tbz w false rt 0 off) t = t.advancePC := by
    rw [exec_tbz0, if_neg (by rw [set]; decide)]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

/-- `ldp x16, x17, [b, #off]` (the COPY32 loads; X16 and X17 are free in `F`). -/
theorem step_ldp {t : State} {o : Nat} {b : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr b) off)))
    (h16 : F 16 = false) (h17 : F 17 = false)
    (r1 : t.mem.canRead (t.readReg64 (.gpr b) + off) 8 = true)
    (r2 : t.mem.canRead (t.readReg64 (.gpr b) + off + 8#64) 8 = true) :
    ∃ u, Seg base sha ret t u [pairEv base o s.sp false (t.readReg64 (.gpr b) + off)] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr 16#5) = t.mem.read64 (t.readReg64 (.gpr b) + off) ∧
      u.readReg64 (.gpr 17#5) = t.mem.read64 (t.readReg64 (.gpr b) + off + 8#64) ∧
      (∀ j, j ≠ 16#5 → j ≠ 17#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_ldp_off _ _ _ _ _ _ rfl r1 r2] at h
  have ev : mkEvent sha (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr b) off)) t =
      pairEv base o s.sp false (t.readReg64 (.gpr b) + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, pairEv, pc, c.sp, MemWidth.bytes,
      Bool.false_eq_true, ite_false]
  rw [ev] at h
  have c1 := ctx_write c 16#5 (t.mem.read64 (t.readReg64 (.gpr b) + off)) h16 (by decide)
  have c2 := ctx_write (s := s) (t := (t.writeReg64 (.gpr 16#5) (t.mem.read64 (t.readReg64 (.gpr b) + off))).advancePC)
    c1 17#5 (t.mem.read64 (t.readReg64 (.gpr b) + off + 8#64)) h17 (by decide)
  refine ⟨_, h, ?_, ?_, by simp only [advance_mem, mem_writeReg64], ?_, ?_, ?_, rfl⟩
  · exact c2.regsOnly (by simp only [advance_mem, mem_writeReg64]) (by simp only [advance_status, status_writeReg64])
      (by simp only [advance_sp, sp_writeReg64_gpr]) (fun j _ => by cases t; rfl)
  · rw [advance_pc, pc_writeReg64, pc_writeReg64, pc, pc_next]
  · rw [advance_read, read_write_ne _ _ _ _ (by decide) (by decide), read_write_eq _ _ _ (by decide)]
  · rw [advance_read, read_write_eq _ _ _ (by decide)]
  · intro j h1 h2
    rw [advance_read, read_write_ne _ _ _ _ (by decide) h2, read_write_ne _ _ _ _ (by decide) h1]

end Ssz.ARM64.MerkleRec
