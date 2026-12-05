import SszProofs.X86_64.ssz_value_level.Code
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps

/-! Step lemmas for the instruction forms of `ssz_value_level` that the shared files
and `ssz_verify_merkle_proof/Steps.lean` do not cover: `sub` of an immediate from any
register, `add` of a memory word, three- and two-operand `imul`, `cmp` of a memory word
with an immediate, `shr` by an immediate; their data accesses; and the flag
conditions the jumps read. -/
namespace Ssz.X86_64
open X86

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem subRI_step (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg a) (.imm imm), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a - imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.subResult, and_mask_q]

theorem addRM_step (a b : GPR) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg a) (.mem {base := some b, disp := 0}), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + s.mem.readSize .q (s.regs.get b)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

theorem cmpMI_step (b : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.mem {base := some b, disp := 0}) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get b)) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

theorem shrRI_step (a : GPR) (k : BitVec 8) (len : Nat) (nz : k.toNat % 64 ≠ 0) :
    X86.step ⟨.shift .shr .q (.reg a) (.imm8 k), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a >>> (k.toNat % 64)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.shiftFlags .shr .q (s.regs.get a) (s.regs.get a >>> (k.toNat % 64)) (k.toNat % 64)
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal, and_mask_q, Flags.shiftCount, nz, Cpu.undefBit]

end

/-! ## Data accesses -/

namespace Machine
open Crypto.ARM64.Imported (DataAccess)
variable (s : Cpu) (len : Nat)

theorem accessOf_addRM (a b : GPR) :
    accessOf ⟨.bin .add .q (.reg a) (.mem {base := some b, disp := 0}), len⟩ s = [⟨false, s.regs.get b + 0, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_cmpMI (b : GPR) (imm : Val) :
    accessOf ⟨.bin .cmp .q (.mem {base := some b, disp := 0}) (.imm imm), len⟩ s = [⟨false, s.regs.get b + 0, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_imulr (d r : GPR) (imm : Option Val) :
    accessOf ⟨.imulr .q d (.reg r) imm, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_shift (a : GPR) (k : BitVec 8) :
    accessOf ⟨.shift .shr .q (.reg a) (.imm8 k), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

end Machine

end Ssz.X86_64

namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64

/-! ## Flags the jumps read -/

theorem sub_cf (a b : Val) (f : Flags) : (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, and_mask_q]

theorem sub_zf (a b : Val) (f : Flags) : (Flags.sub .q a b f).zf = decide (a = b) := by
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, and_mask_q]
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; bv_omega
  · intro h; subst h; simp

theorem e_sub (a b : Val) (f : Flags) : Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, sub_zf]

theorem ne_sub (a b : Val) (f : Flags) : Cc.ne.eval (Flags.sub .q a b f) = !decide (a = b) := by
  simp only [Cc.eval, sub_zf]

theorem be_sub (a b : Val) (f : Flags) : Cc.be.eval (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  simp only [Cc.eval, sub_cf, sub_zf]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : a.toNat < b.toNat <;> simp [h, h2] <;> omega

theorem a_sub (a b : Val) (f : Flags) : Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval, sub_cf, sub_zf]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : a.toNat < b.toNat <;> simp [h, h2] <;> omega

theorem logic_zf (v : Val) (af : Bool) (f : Flags) : (Flags.logic .q v af f).zf = decide (v = 0) := by
  simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, and_mask_q]
  rw [Bool.eq_iff_iff]; simp

theorem e_logic (v : Val) (af : Bool) (f : Flags) : Cc.e.eval (Flags.logic .q v af f) = decide (v = 0) := by
  simp only [Cc.eval, logic_zf]

/-! ## `imul` -/

theorem imul_key (a b : Int) (x y : Nat) (ha : a % 18446744073709551616 = (x : Int) % 18446744073709551616)
    (hb : b % 18446744073709551616 = (y : Int) % 18446744073709551616) :
    ((a * b) % 340282366920938463463374607431768211456).toNat % 18446744073709551616 = x * y % 18446744073709551616 := by
  have nn : 0 ≤ (a * b) % 340282366920938463463374607431768211456 := Int.emod_nonneg _ (by decide)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg nn, Int.natCast_emod]
  push_cast
  rw [Int.emod_emod_of_dvd _ (⟨18446744073709551616, rfl⟩ :
      (18446744073709551616 : Int) ∣ 340282366920938463463374607431768211456),
    Int.mul_emod, ha, hb, ← Int.mul_emod]

theorem imul_eq (x y : Val) : (Value.imulPair .q x y).1 = x * y := by
  unfold Value.imulPair Value.sval Value.uval Value.msb
  simp only [Value.trunc, and_mask_q]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hx := x.isLt
  have hy := y.isLt
  simp only [show Size.q.bits = 64 from rfl, show (2 : Int) ^ (2 * 64) = 340282366920938463463374607431768211456 from rfl,
    Nat.mod_mod, show (2 ^ 64 : Nat) = 18446744073709551616 from rfl]
  apply imul_key <;> split <;> omega

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem imul2_facts (d r : GPR) (len : Nat) :
    (X86.step ⟨.imulr .q d (.reg r) none, len⟩ s).regs = s.regs.set d (s.regs.get d * s.regs.get r) ∧
    (X86.step ⟨.imulr .q d (.reg r) none, len⟩ s).mem = s.mem ∧
    (X86.step ⟨.imulr .q d (.reg r) none, len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.imulr .q d (.reg r) none, len⟩ s).ms = none := by
  have enc : imulrEncodable .q = true := rfl
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.setReg,
    Value.writeView, Op.lockIllegal, Cpu.undefBit, enc, Value.trunc, and_mask_q, imul_eq]

theorem imul3_facts (d r : GPR) (imm : Val) (len : Nat) :
    (X86.step ⟨.imulr .q d (.reg r) (some imm), len⟩ s).regs = s.regs.set d (s.regs.get r * imm) ∧
    (X86.step ⟨.imulr .q d (.reg r) (some imm), len⟩ s).mem = s.mem ∧
    (X86.step ⟨.imulr .q d (.reg r) (some imm), len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.imulr .q d (.reg r) (some imm), len⟩ s).ms = none := by
  have enc : imulrEncodable .q = true := rfl
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.setReg,
    Value.writeView, Op.lockIllegal, Cpu.undefBit, enc, Value.trunc, and_mask_q, imul_eq]

end

end Ssz.X86_64.ssz_value_level
