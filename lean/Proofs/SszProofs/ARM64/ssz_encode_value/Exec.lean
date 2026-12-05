import SszProofs.ARM64.ssz_value_level.Exec

/-!
The result of each further instruction form that `ssz_encode_value` uses, under
the unchanged imported semantics: LDRB and STRB with post-index (the byte loop
of `COPY_OUT`), STRB at an offset, LDURB and STURB (the `BitList` delimiter),
SUB by an immediate, MOVZ, LSLV and ORR at 32 bits, ANDS by an immediate, and
STR of 32 bits at a register offset. Each lemma states the successor state.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

variable (prog : Program) (s : State)

theorem exec_cbnz (rt : Reg) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 true rt off) s =
      if s.readReg64 rt = 0#64 then s.advancePC else s.setPC (s.pc + off) := by
  simp only [Program.evalInst, execInstWithSvc, State.readReg, ite_true]
  by_cases h : s.readReg64 rt = 0#64 <;> simp [h]

theorem trunc32_byte (b : BitVec 8) : (((b.zeroExtend 64).truncate 32).zeroExtend 64 : BitVec 64) = b.zeroExtend 64 := by
  bv_omega

theorem exec_ldrb_post (rt n : BitVec 5) (r : s.mem.canRead (s.readReg64 (.gpr n)) 1 = true) :
    prog.evalInst (.ldr .W32 .B8 false (.gpr rt) (.PostIndex (.gpr n) 1#64)) s =
      ((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + 1#64)).writeReg64 (.gpr rt)
        ((s.mem.read8 (s.readReg64 (.gpr n))).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, r, Bool.not_true, Bool.false_eq_true, ite_false, Memory.readSized, State.writeReg,
    checkRegSPAligned, trunc32_byte]

theorem exec_strb_post (rt n : BitVec 5) (w : s.mem.canWrite (s.readReg64 (.gpr n)) 1 = true) :
    prog.evalInst (.str .B8 (.gpr rt) (.PostIndex (.gpr n) 1#64)) s =
      ((s.setMem (s.mem.write8 (s.readReg64 (.gpr n)) ((s.readReg64 (.gpr rt)).truncate 8))).writeReg64 (.gpr n)
        (s.readReg64 (.gpr n) + 1#64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, w, Bool.not_true, Bool.false_eq_true, ite_false, Memory.writeSized, checkRegSPAligned]

theorem exec_strb_off (rt n : BitVec 5) (off : BitVec 64) (w : s.mem.canWrite (s.readReg64 (.gpr n) + off) 1 = true) :
    prog.evalInst (.str .B8 (.gpr rt) (.Offset (.gpr n) off)) s =
      (s.setMem (s.mem.write8 (s.readReg64 (.gpr n) + off) ((s.readReg64 (.gpr rt)).truncate 8))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, w, Bool.not_true, Bool.false_eq_true, ite_false, Memory.writeSized, checkRegSPAligned]

theorem exec_sturb (rt n : BitVec 5) (off : BitVec 64) (w : s.mem.canWrite (s.readReg64 (.gpr n) + off) 1 = true) :
    prog.evalInst (.str .B8 (.gpr rt) (.UnscaledOffset (.gpr n) off)) s =
      (s.setMem (s.mem.write8 (s.readReg64 (.gpr n) + off) ((s.readReg64 (.gpr rt)).truncate 8))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, w, Bool.not_true, Bool.false_eq_true, ite_false, Memory.writeSized, checkRegSPAligned]

theorem exec_ldurb (rt n : BitVec 5) (off : BitVec 64) (r : s.mem.canRead (s.readReg64 (.gpr n) + off) 1 = true) :
    prog.evalInst (.ldr .W32 .B8 false (.gpr rt) (.UnscaledOffset (.gpr n) off)) s =
      (s.writeReg64 (.gpr rt) ((s.mem.read8 (s.readReg64 (.gpr n) + off)).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, r, Bool.not_true, Bool.false_eq_true, ite_false, Memory.readSized, State.writeReg,
    checkRegSPAligned, trunc32_byte]

theorem exec_sub_imm (rd rn : Reg) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUB rd rn imm false) s =
      (s.writeReg64 rd (s.readReg64 rn - imm.zeroExtend 64)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, addWithCarry64_sub]

theorem exec_str_w_reg (rt n k : BitVec 5) (amount : Nat)
    (w : s.mem.canWrite (s.readReg64 (.gpr n) + (s.readReg64 (.gpr k) <<< amount)) 4 = true) :
    prog.evalInst (.str .W32 (.gpr rt) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)) s =
      (s.setMem (s.mem.write32 (s.readReg64 (.gpr n) + (s.readReg64 (.gpr k) <<< amount))
        ((s.readReg64 (.gpr rt)).truncate 32))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    extendVal, MemWidth.bytes, w, Bool.not_true, Bool.false_eq_true, ite_false, Memory.writeSized,
    checkRegSPAligned]

theorem exec_ands_imm (rd rn : Reg) (mask : BitVec 64) :
    prog.evalInst (.logicalImm .W64 .ANDS rd rn mask) s =
      ((s.writeReg64 rd (s.readReg64 rn &&& mask)).setPState
        { n := (s.readReg64 rn &&& mask).msb, z := (s.readReg64 rn &&& mask) == 0#64, c := false, v := false }).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg, if_true]

theorem exec_movz32 (rd : Reg) (imm : BitVec 16) :
    prog.evalInst (.moveWide .W32 .MOVZ rd imm 0) s =
      (s.writeReg64 rd (((imm.zeroExtend 64 <<< 0 : BitVec 64).truncate 32).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg]

theorem exec_lslv32 (rd rn rm : Reg) :
    prog.evalInst (.dataProc2 .W32 .LSLV rd rn rm) s =
      (s.writeReg .W32 rd ((shift32 ((s.readReg .W32 rn).truncate 32) .LSL ((s.readReg .W32 rm).truncate 32).toNat).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc2]

theorem exec_orr32 (rd rn rm : Reg) :
    prog.evalInst (.logicalShift .W32 .ORR rd rn rm .LSL 0) s =
      (s.writeReg .W32 rd (evalLogical .W32 .ORR (s.readReg .W32 rn) (shiftVal .W32 (s.readReg .W32 rm) .LSL 0) s.pstate).1).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLogicalShift]
  rfl

end Ssz.ARM64.ssz_encode_value
