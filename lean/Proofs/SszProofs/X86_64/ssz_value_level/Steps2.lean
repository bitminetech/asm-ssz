import SszProofs.X86_64.ssz_value_level.Steps

/-! Step lemmas for the instruction forms of the progressive container branch of
`ssz_value_level` (label 41) that `Steps.lean` does not cover: `add` of a memory word at
any displacement, `cmp` of a memory word at any displacement with an immediate, `shl` by
an immediate and `dec`, with their data accesses. -/
namespace Ssz.X86_64
open X86

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem addRMd_step (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + s.mem.readSize .q (s.regs.get b + d)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b + d)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

theorem cmpMd_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get b + d)) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

theorem shlRI_step (a : GPR) (k : BitVec 8) (len : Nat) (nz : k.toNat % 64 ≠ 0) :
    X86.step ⟨.shift .shl .q (.reg a) (.imm8 k), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a <<< (k.toNat % 64)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.shiftFlags .shl .q (s.regs.get a) (s.regs.get a <<< (k.toNat % 64)) (k.toNat % 64)
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal, and_mask_q, Flags.shiftCount, nz, Cpu.undefBit]

theorem dec_step (a : GPR) (len : Nat) :
    X86.step ⟨.un .dec .q (.reg a), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a - 1#64), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.dec .q (s.regs.get a) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Flags.subResult]

end

namespace Machine
variable (s : Cpu) (len : Nat)

theorem accessOf_addRMd (a b : GPR) (d : Val) :
    accessOf ⟨.bin .add .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_cmpMd (b : GPR) (d imm : Val) :
    accessOf ⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_shl (a : GPR) (k : BitVec 8) :
    accessOf ⟨.shift .shl .q (.reg a) (.imm8 k), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_dec (a : GPR) : accessOf ⟨.un .dec .q (.reg a), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

end Machine

end Ssz.X86_64
