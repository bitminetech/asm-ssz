import SszProofs.ARM64.ssz_deserialize.Paths6

/-!
`ssz_deserialize`: the steps of the zero fill (8092 to 8124) that no earlier file had:
`str xzr, [x11], #8` (a 64-bit store with post index) and `strb wzr, [x11], #1`, both for any
source register `rt` (the zero register), with their events and `Ctx` after.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write64 keep_write8 pc_next)

set_option maxRecDepth 100000

section
variable (prog : Program) (s : State)

theorem exec_str_post64 (rt : Reg) (n : BitVec 5) (w : s.mem.canWrite (s.readReg64 (.gpr n)) 8 = true) :
    prog.evalInst (.str .X64 rt (.PostIndex (.gpr n) 8#64)) s =
      ((s.setMem (s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 rt))).writeReg64 (.gpr n)
        (s.readReg64 (.gpr n) + 8#64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, w, Bool.not_true, Bool.false_eq_true, ite_false, Memory.writeSized, checkRegSPAligned]

theorem exec_strb_post_r (rt : Reg) (n : BitVec 5) (w : s.mem.canWrite (s.readReg64 (.gpr n)) 1 = true) :
    prog.evalInst (.str .B8 rt (.PostIndex (.gpr n) 1#64)) s =
      ((s.setMem (s.mem.write8 (s.readReg64 (.gpr n)) ((s.readReg64 rt).truncate 8))).writeReg64 (.gpr n)
        (s.readReg64 (.gpr n) + 1#64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, w, Bool.not_true, Bool.false_eq_true, ite_false, Memory.writeSized, checkRegSPAligned]

end

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- `str rt, [xn], #8`. -/
theorem qstep_str_post64 {t : State} {o : Nat} {rt : Reg} {n : BitVec 5}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.str .X64 rt (.PostIndex (.gpr n) 8#64))) (hFn : F n.toNat = false)
    (hn : n ≠ 31#5) (writable : t.mem.canWrite (t.readReg64 (.gpr n)) 8 = true)
    (region : ∀ p, Within (t.readReg64 (.gpr n)) 8 p → W p) :
    ∃ u, Seg base sha ret t u [aev base o s.sp true (t.readReg64 (.gpr n))] ∧ Ctx base sha s F W u ∧
      u.mem = t.mem.write64 (t.readReg64 (.gpr n)) (t.readReg64 rt) ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧ u.readReg64 (.gpr n) = t.readReg64 (.gpr n) + 8#64 ∧
      (∀ j, j ≠ n → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := qseg_one (ret := ret) c pc ho code rfl
  rw [exec_str_post64 _ _ _ _ writable] at h
  have ev : mkEvent sha (.str .X64 rt (.PostIndex (.gpr n) 8#64)) t =
      aev base o s.sp true (t.readReg64 (.gpr n)) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, aev, pc, c.sp, MemWidth.bytes]
  rw [ev] at h
  have c1 : Ctx base sha s F W ((t.setMem (t.mem.write64 (t.readReg64 (.gpr n)) (t.readReg64 rt))).advancePC) := by
    refine ⟨?_, c.running, c.sp, fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
    · rw [advance_mem, setMem_mem]; exact linked_write64 c.linked _ _ writable
    · rw [advance_mem, setMem_mem]; exact c.keep.trans (keep_write64 _ _ _)
    · intro p hp
      rw [advance_mem, setMem_mem, read8_write64_out _ _ _ _ (fun hw => hp (region p hw))]
      exact c.same p hp
  have c2 := ctx_write (s := s) (t := (t.setMem (t.mem.write64 (t.readReg64 (.gpr n)) (t.readReg64 rt))).advancePC)
    c1 n (t.readReg64 (.gpr n) + 8#64) hFn hn
  refine ⟨_, h, ?_, by simp only [advance_mem, mem_writeReg64, setMem_mem], ?_⟩
  · exact c2.regsOnly (by simp only [advance_mem, mem_writeReg64, setMem_mem])
      (by simp only [advance_status, status_writeReg64, setMem_status])
      (by simp only [advance_sp, sp_writeReg64_gpr, setMem_sp]) (fun j _ => by cases t; rfl)
  · refine ⟨by rw [advance_pc, pc_writeReg64, setMem_pc, pc, pc_next], ?_, ?_, rfl⟩
    · rw [advance_read, read_write_eq _ _ _ hn]
    · intro j hj
      rw [advance_read, read_write_ne _ _ _ _ hn hj, setMem_read]

/-- `strb wzr, [xn], #1` (any source register). -/
theorem qstep_strb_post_r {t : State} {o : Nat} {rt : Reg} {n : BitVec 5}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.str .B8 rt (.PostIndex (.gpr n) 1#64))) (hFn : F n.toNat = false)
    (hn : n ≠ 31#5) (writable : t.mem.canWrite (t.readReg64 (.gpr n)) 1 = true) (region : W (t.readReg64 (.gpr n))) :
    ∃ u, Seg base sha ret t u [bev base o s.sp true (t.readReg64 (.gpr n)) 1] ∧ Ctx base sha s F W u ∧
      u.mem = t.mem.write8 (t.readReg64 (.gpr n)) ((t.readReg64 rt).truncate 8) ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧ u.readReg64 (.gpr n) = t.readReg64 (.gpr n) + 1#64 ∧
      (∀ j, j ≠ n → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := qseg_one (ret := ret) c pc ho code rfl
  rw [exec_strb_post_r _ _ _ _ writable] at h
  have ev : mkEvent sha (.str .B8 rt (.PostIndex (.gpr n) 1#64)) t =
      bev base o s.sp true (t.readReg64 (.gpr n)) 1 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, bev, pc, c.sp, MemWidth.bytes]
  rw [ev] at h
  have c1 := ctx_store8 c (t.readReg64 (.gpr n)) (t.readReg64 rt) writable region
  have c2 := ctx_write c1 n (t.readReg64 (.gpr n) + 1#64) hFn hn
  refine ⟨_, h, ?_, by simp only [advance_mem, mem_writeReg64, setMem_mem], ?_⟩
  · exact c2.regsOnly (by simp only [advance_mem, mem_writeReg64, setMem_mem])
      (by simp only [advance_status, status_writeReg64, setMem_status])
      (by simp only [advance_sp, sp_writeReg64_gpr, setMem_sp]) (fun j _ => by cases t; rfl)
  · refine ⟨by rw [advance_pc, pc_writeReg64, setMem_pc, pc, pc_next], ?_, ?_, rfl⟩
    · rw [advance_read, read_write_eq _ _ _ hn]
    · intro j hj
      rw [advance_read, read_write_ne _ _ _ _ hn hj, setMem_read]

end Ssz.ARM64.MerkleRec
