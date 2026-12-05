import SszProofs.ARM64.MerkleRecStep2

/-!
Step lemmas of `ssz_level_leaf`: CBNZ, LSL #5 (UBFM), CSEL of two registers,
SUB immediate.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut pc_next pc_jump)

set_option maxRecDepth 100000

section
variable (prog : Program) (s : State)

theorem exec_cbnz (rt : Reg) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 true rt off) s =
      if s.readReg64 rt = 0#64 then s.advancePC else s.setPC (s.pc + off) := by
  simp only [Program.evalInst, execInstWithSvc, State.readReg]
  by_cases h : s.readReg64 rt = 0#64 <;> simp [h]

theorem exec_lsl5 (rd rn : Reg) :
    prog.evalInst (.bitfield .W64 .UBFM rd rn 59 58) s = (s.writeReg64 rd (s.readReg64 rn <<< 5)).advancePC := by
  have h : ∀ d v : BitVec 64, evalBitfield .W64 .UBFM d v 59 58 = v <<< 5 := fun _ _ => rfl
  simp only [Program.evalInst, execInstWithSvc, execBitfield, State.readReg, State.writeReg, h]

theorem exec_csel_rr (rd rn rm : Reg) :
    prog.evalInst (.condSelect .W64 .CSEL rd rn rm .CC) s =
      (s.writeReg64 rd (if s.pstate.c = false then s.readReg64 rn else s.readReg64 rm)).advancePC := by
  by_cases h : s.pstate.c = false <;>
    simp [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, State.readReg, State.writeReg, h]

theorem exec_sub_imm (rd rn : Reg) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUB rd rn imm false) s =
      (s.writeReg64 rd (s.readReg64 rn - imm.zeroExtend 64)).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, addWithCarry64_sub]

end

end Ssz.ARM64.MerkleRec
