import SszProofs.ARM64.Instructions

/-!
The result of each further instruction form that `ssz_verify_merkle_proof`
uses, under the unchanged imported semantics: CBZ, TBZ, B, B.cond, CLZ, LSRV,
register ADD and SUB, CMP (register and immediate), EOR and ORR (register),
CSINC and STR. Each lemma states the successor state exactly.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

variable (prog : Program) (s : State)

theorem exec_cbz (rt : Reg) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 false rt off) s =
      if s.readReg64 rt = 0#64 then s.setPC (s.pc + off) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc, State.readReg, Bool.false_eq_true, ite_false]
  by_cases h : s.readReg64 rt = 0#64 <;> simp [h]

theorem exec_tbz0 (w : RegWidth) (rt : Reg) (off : BitVec 64) :
    prog.evalInst (.tbz w false rt 0 off) s =
      if (s.readReg64 rt).getLsbD 0 = false then s.setPC (s.pc + off) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc]
  by_cases h : (s.readReg64 rt).getLsbD 0 = false <;> simp [h]

theorem exec_b (off : BitVec 64) : prog.evalInst (.b off) s = s.setPC (s.pc + off) := by
  simp only [Program.evalInst, execInstWithSvc]

theorem exec_bcond (c : CondCode) (off : BitVec 64) :
    prog.evalInst (.bCond c off) s =
      if ConditionHolds c s.pstate = true then s.setPC (s.pc + off) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc]

theorem exec_clz (rd rn : Reg) :
    prog.evalInst (.dataProc1 .W64 .CLZ rd rn) s =
      (s.writeReg64 rd (BitVec.ofNat 64 (countLeadingZeros (s.readReg64 rn)))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc1, State.readReg, State.writeReg]

theorem exec_lsrv (rd rn rm : Reg) :
    prog.evalInst (.dataProc2 .W64 .LSRV rd rn rm) s =
      (s.writeReg64 rd (s.readReg64 rn >>> ((s.readReg64 rm).toNat % 64))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64]

theorem exec_add_reg (rd rn rm : Reg) :
    prog.evalInst (.addSubShift .W64 .ADD rd rn rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rn + s.readReg64 rm)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, addWithCarry64_add]

theorem exec_sub_reg (rd rn rm : Reg) :
    prog.evalInst (.addSubShift .W64 .SUB rd rn rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rn - s.readReg64 rm)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, addWithCarry64_sub]

/-- The flags of `cmp x, y`. -/
def subFlags (a b : BitVec 64) : PState := (AddWithCarry64 a (~~~b) true).2

theorem exec_cmp_reg (rn rm : Reg) :
    prog.evalInst (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0) s =
      ((s.writeReg64 .xzr (s.readReg64 rn - s.readReg64 rm)).setPState
        (subFlags (s.readReg64 rn) (s.readReg64 rm))).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, addWithCarry64_sub, subFlags]

theorem exec_cmp_imm0 (rn : Reg) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr rn 0#12 false) s =
      ((s.writeReg64 .xzr (s.readReg64 rn - 0#64)).setPState (subFlags (s.readReg64 rn) 0#64)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, addWithCarry64_sub, subFlags]

theorem exec_eor (rd rn rm : Reg) :
    prog.evalInst (.logicalShift .W64 .EOR rd rn rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rn ^^^ s.readReg64 rm)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg]

theorem exec_orr (rd rn rm : Reg) :
    prog.evalInst (.logicalShift .W64 .ORR rd rn rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rn ||| s.readReg64 rm)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg]

theorem exec_cset_eq (rd : Reg) :
    prog.evalInst (.condSelect .W64 .CSINC rd .xzr .xzr .NE) s =
      (s.writeReg64 rd (if s.pstate.z = true then 1#64 else 0#64)).advancePC := by
  by_cases h : s.pstate.z = true <;>
    simp [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, State.readReg, State.writeReg,
      State.readReg64, h]

theorem exec_str_off (rt b : Reg) (off : BitVec 64) (aligned : checkRegSPAligned s b = true)
    (w : s.mem.canWrite (s.readReg64 b + off) 8 = true) :
    prog.evalInst (.str .X64 rt (.Offset b off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 b + off) (s.readReg64 rt))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg,
    aligned, evalAddrMode, w, Bool.not_true, Bool.false_eq_true, ite_false, MemWidth.bytes,
    Memory.writeSized]

end Ssz.ARM64.ssz_verify_merkle_proof
