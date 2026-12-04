import SszProofs.ARM64.ssz_verify_merkle_proof.Bits

/-!
The result of each further instruction form that `ssz_value_level` and
`ssz_child_level` use, under the unchanged imported semantics: SUBS and CMP
with an immediate, CMN with an immediate (ADDS), SUB with an immediate, CSEL on
CC, MADD, LSR by an immediate (UBFM), and ADD of a register shifted left. Each
lemma states the successor state exactly.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)

set_option maxRecDepth 100000

variable (prog : Program) (s : State)

theorem exec_subs_imm (rd rn : Reg) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUBS rd rn imm false) s =
      ((s.writeReg64 rd (s.readReg64 rn - imm.zeroExtend 64)).setPState
        (subFlags (s.readReg64 rn) (imm.zeroExtend 64))).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, addWithCarry64_sub, subFlags]

/-- The flags of `cmn x, #imm` (ADDS into XZR). -/
def addFlags (a b : BitVec 64) : PState := (AddWithCarry64 a b false).2

theorem exec_cmn_imm (rd rn : Reg) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .ADDS rd rn imm false) s =
      ((s.writeReg64 rd (s.readReg64 rn + imm.zeroExtend 64)).setPState
        (addFlags (s.readReg64 rn) (imm.zeroExtend 64))).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, addWithCarry64_add, addFlags]

theorem exec_sub_imm (rd rn : Reg) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUB rd rn imm false) s =
      (s.writeReg64 rd (s.readReg64 rn - imm.zeroExtend 64)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, addWithCarry64_sub]

theorem addFlags_z (a b : BitVec 64) : (addFlags a b).z = decide (a + b = 0#64) := by
  have e : (addFlags a b).z = ((AddWithCarry64 a b false).1 == 0#64) := rfl
  rw [e, addWithCarry64_add]
  by_cases h : a + b = 0#64 <;> simp [h]

/-- `cmn x, #1` sets EQ exactly when `x` is all ones. -/
theorem eq_cmn1 (a : BitVec 64) :
    ConditionHolds .EQ (addFlags a ((1#12).zeroExtend 64)) = decide (a = 0xffffffffffffffff#64) := by
  simp only [ConditionHolds, addFlags_z]
  have h1 : ((1#12).zeroExtend 64 : BitVec 64) = 1#64 := by decide
  rw [h1]
  by_cases h : a = 0xffffffffffffffff#64
  · subst h; decide
  · have : a + 1#64 ≠ 0#64 := fun h' => h (by bv_omega)
    simp [this, h]

theorem ne_cmn1 (a : BitVec 64) :
    ConditionHolds .NE (addFlags a ((1#12).zeroExtend 64)) = !decide (a = 0xffffffffffffffff#64) := by
  simp only [ConditionHolds, addFlags_z]
  have h1 : ((1#12).zeroExtend 64 : BitVec 64) = 1#64 := by decide
  rw [h1]
  by_cases h : a = 0xffffffffffffffff#64
  · subst h; decide
  · have : a + 1#64 ≠ 0#64 := fun h' => h (by bv_omega)
    simp [this, h]

theorem exec_csel_cc (rd rn : Reg) :
    prog.evalInst (.condSelect .W64 .CSEL rd .xzr rn .CC) s =
      (s.writeReg64 rd (if s.pstate.c = false then 0#64 else s.readReg64 rn)).advancePC := by
  by_cases h : s.pstate.c = false <;>
    simp [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, State.readReg, State.writeReg,
      State.readReg64, h]

theorem exec_madd (rd rn rm ra : Reg) :
    prog.evalInst (.dataProc3 .W64 .MADD rd rn rm ra) s =
      (s.writeReg64 rd (s.readReg64 ra + s.readReg64 rn * s.readReg64 rm)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg]

theorem exec_lsr (rd rn : Reg) (k : Nat) (hk : k < 63) :
    prog.evalInst (.bitfield .W64 .UBFM rd rn k 63) s =
      (s.writeReg64 rd (s.readReg64 rn >>> k)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execBitfield, evalBitfield,
    State.readReg, State.writeReg, Nat.mod_eq_of_lt (show k < 64 by omega)]

theorem exec_add_lsl (rd rn rm : Reg) (k : Nat) (hk : k < 64) :
    prog.evalInst (.addSubShift .W64 .ADD rd rn rm .LSL k) s =
      (s.writeReg64 rd (s.readReg64 rn + (s.readReg64 rm <<< k))).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, addWithCarry64_add, Nat.mod_eq_of_lt hk]

end Ssz.ARM64.ssz_value_level
