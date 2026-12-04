import SszProofs.X86_64.ssz_child_level.Steps
import SszProofs.X86_64.ssz_get_generalized_index.Steps

/-! Two step lemmas shared by `ssz_hash_tree_root` and `ssz_build_proof`: 32-bit `and` of a
register with an immediate, and `cmp` of a register with a memory word. -/
namespace Ssz.X86_64.MerkleSteps
open X86 Ssz.X86_64

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem andRId_step (r : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .and .d (.reg r) (.imm imm), len⟩ s = {s with
      regs := s.regs.set r (s.regs.get r &&& Size.d.mask &&& (imm &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .d (s.regs.get r &&& Size.d.mask &&& (imm &&& Size.d.mask) &&& Size.d.mask)
        (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal, Cpu.undefBit]

theorem cmpRM_step (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b + d)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

end

end Ssz.X86_64.MerkleSteps
