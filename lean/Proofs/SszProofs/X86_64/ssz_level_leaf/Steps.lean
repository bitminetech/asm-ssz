import SszProofs.X86_64.ssz_level_leaf.Entry
import SszProofs.X86_64.ssz_child_level.Steps
import SszProofs.X86_64.ssz_get_generalized_index.Steps

/-! Step lemmas for the forms of `ssz_level_leaf` the shared files do not cover: `sub` and
`cmp` of two registers, `cmovb`. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem subRR_step (a b : GPR) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg a) (.reg b), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a - s.regs.get b), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.subResult, and_mask_q]

theorem cmpRR_step (a b : GPR) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.reg b), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

theorem cmovb_step (d r : GPR) (len : Nat) :
    X86.step ⟨.cmov .b .q d (.reg r), len⟩ s = {s with
      regs := s.regs.set d (if s.flags.cf then s.regs.get r else s.regs.get d),
      rip := s.rip + BitVec.ofNat 64 len} := by
  by_cases c : s.flags.cf <;>
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Op.lockIllegal, and_mask_q, Cc.eval, c]

end

end Ssz.X86_64.ssz_level_leaf
