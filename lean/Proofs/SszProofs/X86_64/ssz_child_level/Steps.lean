import SszProofs.X86_64.ssz_child_level.Code
import SszProofs.X86_64.ssz_value_level.Steps

/-! Step lemmas for the instruction forms of `ssz_child_level` that the shared files
and the earlier functions do not cover: `add` of a memory word at any displacement and
`shl` by an immediate, with their data accesses; the direction flag after each flag
update. -/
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

theorem shlRI_step (a : GPR) (k : BitVec 8) (len : Nat) (nz : k.toNat % 64 ≠ 0) :
    X86.step ⟨.shift .shl .q (.reg a) (.imm8 k), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a <<< (k.toNat % 64)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.shiftFlags .shl .q (s.regs.get a) (s.regs.get a <<< (k.toNat % 64)) (k.toNat % 64)
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal, and_mask_q, Flags.shiftCount, nz, Cpu.undefBit]

theorem imul2_step (d r : GPR) (len : Nat) :
    X86.step ⟨.imulr .q d (.reg r) none, len⟩ s = {s with
      regs := s.regs.set d (s.regs.get d * s.regs.get r), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.mulFlags (Value.imulOverflow .q (s.regs.get d) (s.regs.get r)) (s.oracle.bits s.oracle.cursor)
        (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2.draw.2} := by
  have enc : imulrEncodable .q = true := rfl
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.setReg,
    Value.writeView, Op.lockIllegal, Cpu.undefBit, enc, Value.trunc, and_mask_q, ssz_value_level.imul_eq]

theorem imul3_step (d r : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.imulr .q d (.reg r) (some imm), len⟩ s = {s with
      regs := s.regs.set d (s.regs.get r * imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.mulFlags (Value.imulOverflow .q (s.regs.get r) imm) (s.oracle.bits s.oracle.cursor)
        (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2.draw.2} := by
  have enc : imulrEncodable .q = true := rfl
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.setReg,
    Value.writeView, Op.lockIllegal, Cpu.undefBit, enc, Value.trunc, and_mask_q, ssz_value_level.imul_eq]

end

theorem df_sub (sz : Size) (a b : Val) (f : Flags) : (Flags.sub sz a b f).df = f.df := by
  simp only [Flags.sub, Flags.fromResult]
theorem df_add (sz : Size) (a b : Val) (f : Flags) : (Flags.add sz a b f).df = f.df := by
  simp only [Flags.add, Flags.fromResult]
theorem df_logic (sz : Size) (v : Val) (af : Bool) (f : Flags) : (Flags.logic sz v af f).df = f.df := by
  simp only [Flags.logic, Flags.fromResult]
theorem df_shift (k : ShiftKind) (sz : Size) (a r : Val) (c : Nat) (b1 b2 b3 : Bool) (f : Flags) :
    (Flags.shiftFlags k sz a r c b1 b2 b3 f).df = f.df := by
  delta Flags.shiftFlags
  dsimp only
  simp only [Flags.fromResult]
theorem df_mul (o b1 b2 b3 b4 : Bool) (f : Flags) : (Flags.mulFlags o b1 b2 b3 b4 f).df = f.df := by
  simp only [Flags.mulFlags]
theorem df_inc (sz : Size) (a : Val) (f : Flags) : (Flags.inc sz a f).df = f.df := by
  simp only [Flags.inc, Flags.fromResult]

namespace Machine
variable (s : Cpu) (len : Nat)

theorem accessOf_addRMd (a b : GPR) (d : Val) :
    accessOf ⟨.bin .add .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_shl (a : GPR) (k : BitVec 8) :
    accessOf ⟨.shift .shl .q (.reg a) (.imm8 k), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_cmpRR (a b : GPR) :
    accessOf ⟨.bin .cmp .q (.reg a) (.reg b), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_cmpRI (a : GPR) (v : Val) :
    accessOf ⟨.bin .cmp .q (.reg a) (.imm v), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

end Machine

end Ssz.X86_64
