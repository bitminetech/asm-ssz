import SszProofs.ARM64.Memory

/-!
The result of each instruction form that the frame macros, COPY32 and the
call sequences use, under the unchanged imported semantics. Each lemma states
the successor state exactly when its access is aligned and permitted.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

variable (prog : Program) (s : State)

theorem exec_stp_pre_sp (r1 r2 : Reg) (off : BitVec 64) (aligned : s.spAligned = true)
    (w1 : s.mem.canWrite (s.sp + off) 8 = true) (w2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    prog.evalInst (.stp .W64 r1 r2 (.PreIndex .sp off)) s =
      ((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 r1)).write64 (s.sp + off + 8#64)
        (s.readReg64 r2))).writeReg64 .sp (s.sp + off)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, aligned, evalAddrMode, State.readReg64, w1, w2, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ite_false, MemWidth.bytes, Memory.writeSized]

theorem exec_stp_off (r1 r2 b : Reg) (off : BitVec 64) (aligned : checkRegSPAligned s b = true)
    (w1 : s.mem.canWrite (s.readReg64 b + off) 8 = true)
    (w2 : s.mem.canWrite (s.readReg64 b + off + 8#64) 8 = true) :
    prog.evalInst (.stp .W64 r1 r2 (.Offset b off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 b + off) (s.readReg64 r1)).write64
        (s.readReg64 b + off + 8#64) (s.readReg64 r2))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, AddrMode.baseReg,
    aligned, evalAddrMode, w1, w2, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ite_false, MemWidth.bytes, Memory.writeSized]

theorem exec_ldp_off (r1 r2 b : Reg) (off : BitVec 64) (aligned : checkRegSPAligned s b = true)
    (r1' : s.mem.canRead (s.readReg64 b + off) 8 = true)
    (r2' : s.mem.canRead (s.readReg64 b + off + 8#64) 8 = true) :
    prog.evalInst (.ldp .W64 false r1 r2 (.Offset b off)) s =
      ((s.writeReg64 r1 (s.mem.read64 (s.readReg64 b + off))).writeReg64 r2
        (s.mem.read64 (s.readReg64 b + off + 8#64))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, AddrMode.baseReg,
    aligned, evalAddrMode, r1', r2', Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
    MemWidth.bytes, Memory.readSized, State.writeReg, Bool.false_eq_true]

theorem exec_ldp_post_sp (r1 r2 : Reg) (off : BitVec 64) (aligned : s.spAligned = true)
    (r1' : s.mem.canRead s.sp 8 = true) (r2' : s.mem.canRead (s.sp + 8#64) 8 = true) :
    prog.evalInst (.ldp .W64 false r1 r2 (.PostIndex .sp off)) s =
      (((s.writeReg64 .sp (s.sp + off)).writeReg64 r1 (s.mem.read64 s.sp)).writeReg64 r2
        (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, aligned, evalAddrMode, State.readReg64, r1', r2', Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ite_false, MemWidth.bytes, Memory.readSized, State.writeReg]

theorem exec_ldr_off (rt b : Reg) (off : BitVec 64) (aligned : checkRegSPAligned s b = true)
    (readable : s.mem.canRead (s.readReg64 b + off) 8 = true) :
    prog.evalInst (.ldr .W64 .X64 false rt (.Offset b off)) s =
      (s.writeReg64 rt (s.mem.read64 (s.readReg64 b + off))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg,
    aligned, evalAddrMode, readable, Bool.not_true, Bool.false_eq_true, ite_false, MemWidth.bytes,
    Memory.readSized, State.writeReg]

theorem exec_add_imm (rd rn : Reg) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .ADD rd rn imm false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm.zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, addWithCarry64_add, Bool.false_eq_true, ite_false]

theorem exec_mov_reg (rd rm : Reg) :
    prog.evalInst (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rm)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg]

theorem exec_movz (rd : Reg) (imm : BitVec 16) :
    prog.evalInst (.moveWide .W64 .MOVZ rd imm 0) s =
      (s.writeReg64 rd (imm.zeroExtend 64)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg]

theorem exec_bl (off : BitVec 64) :
    prog.evalInst (.bl off) s = (s.writeReg64 Reg.lr (s.pc + 4#64)).setPC (s.pc + off) := by
  simp only [Program.evalInst, execInstWithSvc]

theorem exec_ret (rn : Reg) : prog.evalInst (.ret rn) s = s.setPC (s.readReg64 rn) := by
  simp only [Program.evalInst, execInstWithSvc]

end Ssz.ARM64
