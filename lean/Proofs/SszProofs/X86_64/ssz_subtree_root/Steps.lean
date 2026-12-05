import SszProofs.X86_64.ssz_subtree_root.Entry
import SszProofs.X86_64.ssz_get_generalized_index.Steps
import SszProofs.X86_64.ssz_get_generalized_index.Arith
import SszProofs.X86_64.ssz_level_leaf.Steps

/-! Step lemmas for the forms of `ssz_subtree_root` the shared files do not cover. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem testAl_step (len : Nat) :
    X86.step ⟨.bin .test .b (.reg .rax) (.imm 1), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .b (s.regs.get .rax &&& Size.b.mask &&& (1#64 &&& Size.b.mask) &&& Size.b.mask)
        (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, Cpu.undefBit]

theorem cmova_step (len : Nat) :
    X86.step ⟨.cmov .a .q .rax (.reg .rdx), len⟩ s = {s with
      regs := s.regs.set .rax (if Cc.a.eval s.flags then s.regs.get .rdx else s.regs.get .rax),
      rip := s.rip + BitVec.ofNat 64 len} := by
  by_cases c : Cc.a.eval s.flags = true <;>
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Op.lockIllegal, and_mask_q, c]

theorem incM_step' (b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.un .inc .q (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.inc .q (s.mem.readSize .q (s.regs.get b + d)) s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) + 1#64)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2, Operand.isMem, Ea.addr,
    Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.writeView, Op.lockIllegal,
    Value.trunc, and_mask_q, Flags.addResult, Size.bytes]

theorem cmpRM_step' (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b + d)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

end

theorem and255 (x : Val) : x &&& 255#64 &&& (1#64 &&& 255#64) &&& 255#64 &&& 255#64 = x &&& 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.and_assoc, Nat.and_assoc, Nat.and_assoc]
  simp

theorem and1_zero (x : Val) : (x &&& 1#64 = 0#64) ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp [Nat.and_one_is_mod] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [Nat.and_one_is_mod]
    omega

theorem testAl_e (x : Val) (af : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .b (x &&& Size.b.mask &&& (1#64 &&& Size.b.mask) &&& Size.b.mask) af f) =
      decide (x.toNat % 2 = 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc]
  have m : (Size.b.mask : Val) = 255#64 := rfl
  rw [m, and255, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact and1_zero x

theorem df_testAl (x : Val) (af : Bool) (f : Flags) :
    (Flags.logic .b (x &&& Size.b.mask &&& (1#64 &&& Size.b.mask) &&& Size.b.mask) af f).df = f.df :=
  df_logic _ _ _ _

end Ssz.X86_64.ssz_subtree_root
