import SszProofs.X86_64.Step

/-! The meaning under `X86.step` of conditional and unconditional relative jumps,
and of the compare and test forms that set their flags. For the functions with
branches and loops. -/
namespace Ssz.X86_64
open X86

variable (s : Cpu) (live : s.ms = none)
include live

theorem jcc_taken (c : Cc) (d : Val) (len : Nat) (holds : c.eval s.flags = true)
    (valid : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    X86.step ⟨.jcc c d, len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len + d} := by
  simp [X86.step, Cpu.stopped, live, holds, Cpu.setRipChecked, valid, Op.lockIllegal]

theorem jcc_not (c : Cc) (d : Val) (len : Nat) (holds : c.eval s.flags = false) :
    X86.step ⟨.jcc c d, len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, holds, Cpu.setRip, Op.lockIllegal]

theorem jmp_step (d : Val) (len : Nat) (valid : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    X86.step ⟨.jmp (.rel d), len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len + d} := by
  simp [X86.step, Cpu.stopped, live, Cpu.setRipChecked, valid, Op.lockIllegal]

theorem cmpRegReg_step (a b : GPR) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.reg b), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len, flags := Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

theorem cmpRegImm_step (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len, flags := Flags.sub .q (s.regs.get a) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

end Ssz.X86_64
