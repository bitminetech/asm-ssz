import SszProofs.X86_64.Branch
import SszProofs.X86_64.Access

/-! Step lemmas for the instruction forms of `ssz_verify_merkle_proof` that the
shared files do not cover: `test`, `bsr`, `bt`, `inc`, `add` of a register or an
immediate, a 64-bit immediate store, `xor` with memory, `or`, `xor` of a 32-bit
register with itself, `sete`, `movzbl`, a 32-bit immediate move; their data
accesses; and the bit index that `bsr` returns. -/
namespace Ssz.X86_64
open X86

/-- The flags after `bt`: CF is the bit; PF, AF, SF, OF are oracle bits. -/
def btFlags (s : Cpu) (bit : Bool) : Flags :=
  ⟨bit, s.oracle.bits s.oracle.cursor, s.oracle.bits (s.oracle.cursor + 1), s.flags.zf,
    s.oracle.bits (s.oracle.cursor + 1 + 1), s.oracle.bits (s.oracle.cursor + 1 + 1 + 1), s.flags.df⟩

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem testRR_step (a : GPR) (len : Nat) :
    X86.step ⟨.bin .test .q (.reg a) (.reg a), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.regs.get a) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q, Cpu.undefBit]

theorem bsr_step (d r : GPR) (len : Nat) (nz : s.regs.get r ≠ 0) :
    X86.step ⟨.bitcnt .bsr .q d (.reg r), len⟩ s = {s with
      regs := s.regs.set d (BitVec.ofNat 64 (Value.bitScanReverse .q (s.regs.get r))),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.bitScan .q (s.regs.get r) (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2.draw.2.draw.2} := by
  have hz : Value.isZero .q (s.regs.get r) = false := by
    simp [Value.isZero, Value.trunc, and_mask_q]; exact nz
  have enc : (Size.q != Size.b) = true := rfl
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, bitcntEncodable, bitScanStep,
    Cpu.setRip, Cpu.setFlags, Cpu.setReg, Value.writeView, Op.lockIllegal, Cpu.undefBit, hz, enc]

theorem bt_step (a b : GPR) (len : Nat) :
    X86.step ⟨.bit .bt .q (.reg a) (.reg b), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := btFlags s ((s.regs.get a).getLsbD ((s.regs.get b).toNat % 64)),
      oracle := s.oracle.draw.2.draw.2.draw.2.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Cpu.undefBit, Value.trunc, and_mask_q, btFlags]

theorem inc_step (a : GPR) (len : Nat) :
    X86.step ⟨.un .inc .q (.reg a), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + 1#64), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.inc .q (s.regs.get a) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Flags.addResult]

theorem addRR_step (a b : GPR) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg a) (.reg b), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + s.regs.get b), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get a) (s.regs.get b) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

theorem addRI_step (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg a) (.imm imm), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get a) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

theorem stImm_step (b : GPR) (d v : Val) (len : Nat) :
    X86.step ⟨.mov .q (.mem {base := some b, disp := d}) (.imm v), len⟩ s = {s with
      mem := s.mem.writeSize .q (s.regs.get b + d) v, rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc,
    Op.lockIllegal, and_mask_q]

theorem xorRM_step (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .xor .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a ^^^ s.mem.readSize .q (s.regs.get b + d)),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.regs.get a ^^^ s.mem.readSize .q (s.regs.get b + d)) (s.oracle.bits s.oracle.cursor)
        s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Value.writeView, Cpu.setRip, Cpu.setFlags,
    Value.trunc, Op.lockIllegal, and_mask_q, Cpu.undefBit]

theorem orRR_step (a b : GPR) (len : Nat) :
    X86.step ⟨.bin .or .q (.reg a) (.reg b), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a ||| s.regs.get b),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.regs.get a ||| s.regs.get b) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.writeOperand, Cpu.setReg, Value.writeView, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal,
    and_mask_q, Cpu.undefBit]

theorem zeroD_step (r : GPR) (len : Nat) :
    X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s = {s with
      regs := s.regs.set r 0, rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags, oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Cpu.undefBit]

theorem sete_step (len : Nat) :
    X86.step ⟨.setcc .e (.reg .rax), len⟩ s = {s with
      regs := s.regs.set .rax
        (s.regs.get .rax &&& ~~~Size.b.mask ||| (if s.flags.zf = true then 1#64 else 0#64) &&& Size.b.mask),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, Cc.eval] <;> rfl

theorem movzbl_step (len : Nat) :
    X86.step ⟨.movx .zero .d .b .rax (.reg .rax), len⟩ s = {s with
      regs := s.regs.set .rax (s.regs.get .rax &&& Size.b.mask &&& Size.b.mask &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, Value.zext]

theorem movImmD_step (v : Val) (len : Nat) :
    X86.step ⟨.mov .d (.reg .rax) (.imm v), len⟩ s = {s with
      regs := s.regs.set .rax (v &&& Size.d.mask &&& Size.d.mask), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, wellFormed2, Operand.isMem]

end

/-! ## Data accesses -/

namespace Machine
open Crypto.ARM64.Imported (DataAccess)
variable (s : Cpu) (len : Nat)

theorem accessOf_jcc (c : Cc) (d : Val) : accessOf ⟨.jcc c d, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem accessOf_jmp (d : Val) : accessOf ⟨.jmp (.rel d), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem accessOf_bsr (d r : GPR) : accessOf ⟨.bitcnt .bsr .q d (.reg r), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_bt (a b : GPR) : accessOf ⟨.bit .bt .q (.reg a) (.reg b), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_inc (a : GPR) : accessOf ⟨.un .inc .q (.reg a), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_stImm (b : GPR) (d v : Val) :
    accessOf ⟨.mov .q (.mem {base := some b, disp := d}) (.imm v), len⟩ s = [⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_xorRM (a b : GPR) (d : Val) :
    accessOf ⟨.bin .xor .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_sete : accessOf ⟨.setcc .e (.reg .rax), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_movzbl : accessOf ⟨.movx .zero .d .b .rax (.reg .rax), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_movImmD (v : Val) : accessOf ⟨.mov .d (.reg .rax) (.imm v), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

end Machine

/-! ## The bit index of `bsr` -/

theorem clzN_eq (v : Val) : ∀ n, v.toNat < 2 ^ n → v.toNat ≠ 0 → Value.clzN v n = n - 1 - Nat.log2 v.toNat
  | 0, h, nz => by simp at h; omega
  | n + 1, h, nz => by
    simp only [Value.clzN]
    by_cases hb : 2 ^ n ≤ v.toNat
    · have bit : v.getLsbD n = true := by
        have h1 : 1 ≤ v.toNat / 2 ^ n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega)
        have h2 : v.toNat / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr (by rw [Nat.pow_succ] at h; omega)
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, show v.toNat / 2 ^ n = 1 by omega]
        rfl
      have : Nat.log2 v.toNat = n := by
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.log2_lt nz).mpr h)
        · exact (Nat.le_log2 nz).mpr hb
      simp [bit, this]
    · have bit : v.getLsbD n = false := by
        rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by omega)
      have ih := clzN_eq v n (by omega) nz
      have hl : Nat.log2 v.toNat < n := (Nat.log2_lt nz).mpr (by omega)
      simp only [bit, Bool.false_eq_true, if_false, ih]
      omega

theorem bsr_index (v : Val) (nz : v ≠ 0) : Value.bitScanReverse .q v = Nat.log2 v.toNat := by
  have nz' : v.toNat ≠ 0 := by intro h; exact nz (BitVec.eq_of_toNat_eq (by simpa using h))
  have tr : Value.trunc .q v = v := and_mask_q v
  have hl : Nat.log2 v.toNat < 64 := (Nat.log2_lt nz').mpr v.isLt
  simp only [Value.bitScanReverse, Value.clz, tr]
  rw [show Size.q.bits = 64 from rfl]
  rw [clzN_eq v 64 v.isLt nz']
  show 64 - 1 - (64 - 1 - Nat.log2 v.toNat) = _
  omega

end Ssz.X86_64
