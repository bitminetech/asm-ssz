import SszProofs.X86_64.ssz_active_fields_word.Code
import SszProofs.X86_64.ssz_value_level.Steps2

/-! Step lemmas for the instruction forms of `ssz_active_fields_word` that the earlier
folders do not cover: a 32-bit immediate move and `and` of any register, `shl` of a 32-bit
register by `%cl`, `or` of a register into a byte at `base + index`, and their data accesses.
Each lemma gives the registers, memory, RIP and machine state after the step. -/
namespace Ssz.X86_64
open X86

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem movImmDr_facts (a : GPR) (v : Val) (len : Nat) :
    (X86.step ⟨.mov .d (.reg a) (.imm v), len⟩ s).regs = s.regs.set a (v &&& Size.d.mask &&& Size.d.mask) ∧
    (X86.step ⟨.mov .d (.reg a) (.imm v), len⟩ s).mem = s.mem ∧
    (X86.step ⟨.mov .d (.reg a) (.imm v), len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.mov .d (.reg a) (.imm v), len⟩ s).ms = none := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, wellFormed2, Operand.isMem]

theorem andDI_facts (a : GPR) (v : Val) (len : Nat) :
    (X86.step ⟨.bin .and .d (.reg a) (.imm v), len⟩ s).regs =
      s.regs.set a (s.regs.get a &&& Size.d.mask &&& (v &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask) ∧
    (X86.step ⟨.bin .and .d (.reg a) (.imm v), len⟩ s).mem = s.mem ∧
    (X86.step ⟨.bin .and .d (.reg a) (.imm v), len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.bin .and .d (.reg a) (.imm v), len⟩ s).ms = none := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal,
    Cpu.undefBit]

theorem shlClD_facts (a : GPR) (len : Nat) :
    (X86.step ⟨.shift .shl .d (.reg a) .cl, len⟩ s).regs =
      s.regs.set a ((s.regs.get a &&& Size.d.mask) <<<
        Flags.shiftCount .d (BitVec.setWidth 8 (s.regs.get .rcx) &&& BitVec.setWidth 8 Size.b.mask) &&&
          Size.d.mask &&& Size.d.mask) ∧
    (X86.step ⟨.shift .shl .d (.reg a) .cl, len⟩ s).mem = s.mem ∧
    (X86.step ⟨.shift .shl .d (.reg a) .cl, len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.shift .shl .d (.reg a) .cl, len⟩ s).ms = none := by
  simp only [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
    Value.writeView, Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, wellFormed2, Operand.isMem]
  by_cases h0 : Flags.shiftCount .d (BitVec.setWidth 8 (s.regs.get .rcx) &&& BitVec.setWidth 8 Size.b.mask) = 0
  · simp [h0, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, live]
  · simp [h0, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, live, Cpu.undefBit]

theorem orB_facts (b i src : GPR) (len : Nat) :
    (X86.step ⟨.bin .or .b (.mem {base := some b, index := some i}) (.reg src), len⟩ s).regs = s.regs ∧
    (X86.step ⟨.bin .or .b (.mem {base := some b, index := some i}) (.reg src), len⟩ s).mem =
      s.mem.writeSize .b (s.regs.get b + s.regs.get i)
        ((s.mem.readSize .b (s.regs.get b + s.regs.get i) ||| s.regs.get src &&& Size.b.mask) &&& Size.b.mask) ∧
    (X86.step ⟨.bin .or .b (.mem {base := some b, index := some i}) (.reg src), len⟩ s).rip =
      s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.bin .or .b (.mem {base := some b, index := some i}) (.reg src), len⟩ s).ms = none := by
  have hs : Scale.s1.toVal = 1 := rfl
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
    Value.writeView, Value.trunc, Op.lockIllegal, Cpu.undefBit, hs]

end

/-! ## Data accesses -/

namespace Machine
variable (s : Cpu) (len : Nat)

theorem accessOf_andD (a : GPR) (v : Val) :
    accessOf ⟨.bin .and .d (.reg a) (.imm v), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_movImmDr (a : GPR) (v : Val) :
    accessOf ⟨.mov .d (.reg a) (.imm v), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_shlCl (a : GPR) :
    accessOf ⟨.shift .shl .d (.reg a) .cl, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_orB (b i src : GPR) :
    accessOf ⟨.bin .or .b (.mem {base := some b, index := some i}) (.reg src), len⟩ s =
      [⟨false, s.regs.get b + s.regs.get i, 1⟩, ⟨true, s.regs.get b + s.regs.get i, 1⟩] := by
  have hs : Scale.s1.toVal = 1 := rfl
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes, hs]

end Machine

end Ssz.X86_64
