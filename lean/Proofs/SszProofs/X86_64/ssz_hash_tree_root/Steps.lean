import SszProofs.X86_64.ssz_hash_tree_root.Code
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps
import SszProofs.X86_64.ssz_child_level.Steps
import SszProofs.X86_64.ssz_get_generalized_index.Steps
import SszProofs.X86_64.ssz_encode_value.Steps

/-! Step lemmas of `ssz_hash_tree_root` that no other folder has: the RIP-relative `lea`
and the 32-bit `shl $1, %eax`, and the form value TOP_SLOT computes. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine MerkleRec

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem leaZ_step :
    X86.step leaZ s = {s with regs := s.regs.set .rax (s.rip + BitVec.ofNat 64 7 + 0x764), rip := s.rip + BitVec.ofNat 64 7} := by
  simp [leaZ, X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal]

theorem shiftCount_d1 : Flags.shiftCount Size.d 1#8 = 1 := by decide

theorem shlD_step :
    X86.step shlD s = {s with
      regs := s.regs.set .rax ((s.regs.get .rax &&& Size.d.mask) <<< 1 &&& Size.d.mask &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 2,
      flags := Flags.shiftFlags .shl .d (s.regs.get .rax &&& Size.d.mask)
        ((s.regs.get .rax &&& Size.d.mask) <<< 1 &&& Size.d.mask) 1
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2} := by
  simp only [shlD, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
    Value.writeView, Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, wellFormed2, Operand.isMem]
  generalize hc : Flags.shiftCount Size.d _ = c
  have c1 : c = 1 := by rw [← hc]; decide
  subst c1
  simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, live, Cpu.undefBit]

/-- `shl $1, %eax`. -/
theorem shlD_facts :
    (X86.step shlD s).regs = s.regs.set .rax ((s.regs.get .rax &&& Size.d.mask) <<< 1 &&& Size.d.mask &&& Size.d.mask) ∧
    (X86.step shlD s).rip = s.rip + BitVec.ofNat 64 2 ∧ (X86.step shlD s).mem = s.mem ∧
    (X86.step shlD s).ms = none ∧ (X86.step shlD s).flags.df = s.flags.df := by
  simp only [shlD, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
    Value.writeView, Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, wellFormed2, Operand.isMem]
  generalize hc : Flags.shiftCount Size.d _ = c
  have c1 : c = 1 := by rw [← hc]; decide
  subst c1
  simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, live, df_shift]

end

end Ssz.X86_64.ssz_hash_tree_root
