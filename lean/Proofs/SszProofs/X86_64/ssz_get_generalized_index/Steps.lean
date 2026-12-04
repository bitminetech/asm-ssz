import SszProofs.X86_64.Branch
import SszProofs.X86_64.Access

/-! Step lemmas for the instruction forms of `ssz_get_generalized_index` that the
shared files do not cover, their data accesses, and the flag conditions the
loop's jumps read. Each step lemma is an equation of the whole machine state. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem addRR_step (a b : GPR) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg a) (.reg b), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + s.regs.get b), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get a) (s.regs.get b) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

theorem subRI_step (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg a) (.imm imm), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a - imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.subResult, and_mask_q]

theorem testRR_step (a : GPR) (len : Nat) :
    X86.step ⟨.bin .test .q (.reg a) (.reg a), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.regs.get a) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q, Cpu.undefBit]

theorem zeroD_step (r : GPR) (len : Nat) :
    X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s = {s with
      regs := s.regs.set r 0, rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags, oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Cpu.undefBit]

theorem movImmD_step (r : GPR) (v : Val) (len : Nat) :
    X86.step ⟨.mov .d (.reg r) (.imm v), len⟩ s = {s with
      regs := s.regs.set r (v &&& Size.d.mask &&& Size.d.mask), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, wellFormed2, Operand.isMem]

theorem movRRd_step (d r : GPR) (len : Nat) :
    X86.step ⟨.mov .d (.reg d) (.reg r), len⟩ s = {s with
      regs := s.regs.set d (s.regs.get r &&& Size.d.mask &&& Size.d.mask), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, wellFormed2, Operand.isMem]

theorem subRRd_step (d r : GPR) (len : Nat) :
    X86.step ⟨.bin .sub .d (.reg d) (.reg r), len⟩ s = {s with
      regs := s.regs.set d (Flags.subResult .d (s.regs.get d &&& Size.d.mask) (s.regs.get r &&& Size.d.mask)
        &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .d (s.regs.get d &&& Size.d.mask) (s.regs.get r &&& Size.d.mask) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal]

theorem stImm_step (b : GPR) (d v : Val) (len : Nat) :
    X86.step ⟨.mov .q (.mem {base := some b, disp := d}) (.imm v), len⟩ s = {s with
      mem := s.mem.writeSize .q (s.regs.get b + d) v, rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc,
    Op.lockIllegal, and_mask_q]

theorem ldIdx_step (dst base idx : GPR) (len : Nat) :
    X86.step ⟨.mov .q (.reg dst) (.mem {base := some base, index := some idx, scale := Scale.s8, disp := 0}), len⟩ s =
      {s with
        regs := s.regs.set dst (s.mem.readSize .q (s.regs.get base + s.regs.get idx * 8)),
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Op.lockIllegal, Scale.toVal]

theorem leaIdx_step (dst base idx : GPR) (disp : Val) (len : Nat) :
    X86.step ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s1, disp := disp}, len⟩ s = {s with
      regs := s.regs.set dst (s.regs.get base + s.regs.get idx * 1 + disp),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView,
    Op.lockIllegal, Scale.toVal]

theorem orMR_step (b r : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .or .q (.mem {base := some b, disp := d}) (.reg r), len⟩ s = {s with
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) ||| s.regs.get r),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.mem.readSize .q (s.regs.get b + d) ||| s.regs.get r)
        (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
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

theorem cmpMI_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get b + d)) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

theorem shrI_step (r : GPR) (n : BitVec 8) (len : Nat) (nz : n.toNat % 64 ≠ 0) :
    X86.step ⟨.shift .shr .q (.reg r) (.imm8 n), len⟩ s = {s with
      regs := s.regs.set r (s.regs.get r >>> (n.toNat % 64)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.shiftFlags .shr .q (s.regs.get r) (s.regs.get r >>> (n.toNat % 64)) (n.toNat % 64)
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit, Flags.shiftCount, nz]

theorem shlI_step (r : GPR) (n : BitVec 8) (len : Nat) (nz : n.toNat % 64 ≠ 0) :
    X86.step ⟨.shift .shl .q (.reg r) (.imm8 n), len⟩ s = {s with
      regs := s.regs.set r (s.regs.get r <<< (n.toNat % 64)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.shiftFlags .shl .q (s.regs.get r) (s.regs.get r <<< (n.toNat % 64)) (n.toNat % 64)
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit, Flags.shiftCount, nz]

/-- The masked count of a shift by CL, as the model computes it. -/
def clCount (s : Cpu) : Nat := ((s.regs.get GPR.rcx).toNat % 256 &&& BitVec.toNat Size.b.mask % 256) % 64

omit live in
theorem clCount_eq (s : Cpu) : clCount s = (s.regs.get GPR.rcx).toNat % 64 := by
  have : BitVec.toNat Size.b.mask % 256 = 255 := rfl
  rw [clCount, this]
  have h := Nat.and_two_pow_sub_one_eq_mod ((s.regs.get GPR.rcx).toNat % 256) 8
  rw [show 2 ^ 8 - 1 = 255 from rfl] at h
  rw [h, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256)]

theorem shrCl_step (r : GPR) (len : Nat) :
    X86.step ⟨.shift .shr .q (.reg r) .cl, len⟩ s = {s with
      regs := s.regs.set r (s.regs.get r >>> clCount s), rip := s.rip + BitVec.ofNat 64 len,
      flags := if clCount s = 0 then s.flags else
        Flags.shiftFlags .shr .q (s.regs.get r) (s.regs.get r >>> clCount s) (clCount s)
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 1 + 1)) s.flags,
      oracle := if clCount s = 0 then s.oracle else s.oracle.draw.2.draw.2.draw.2} := by
  simp only [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
    Value.writeView, Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit,
    Flags.shiftCount]
  by_cases hc : clCount s = 0 <;> unfold clCount at hc <;> simp [hc, clCount]

theorem shlCl_step (r : GPR) (len : Nat) :
    X86.step ⟨.shift .shl .q (.reg r) .cl, len⟩ s = {s with
      regs := s.regs.set r (s.regs.get r <<< clCount s), rip := s.rip + BitVec.ofNat 64 len,
      flags := if clCount s = 0 then s.flags else
        Flags.shiftFlags .shl .q (s.regs.get r) (s.regs.get r <<< clCount s) (clCount s)
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 1 + 1)) s.flags,
      oracle := if clCount s = 0 then s.oracle else s.oracle.draw.2.draw.2.draw.2} := by
  simp only [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
    Value.writeView, Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit,
    Flags.shiftCount]
  by_cases hc : clCount s = 0 <;> unfold clCount at hc <;> simp [hc, clCount]

theorem imulRI_step (d r : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.imulr .q d (.reg r) (some imm), len⟩ s = {s with
      regs := s.regs.set d (Value.imulPair .q (s.regs.get r) imm).1, rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.mulFlags (Value.imulOverflow .q (s.regs.get r) imm) (s.oracle.bits s.oracle.cursor)
        (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2.draw.2} := by
  have enc : (Size.q != Size.b) = true := rfl
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit, imulrEncodable, enc]

theorem mul_step (r : GPR) (len : Nat) :
    X86.step ⟨.muldiv .mul .q (.reg r), len⟩ s = {s with
      regs := (s.regs.set .rax (Value.mulPair .q (s.regs.get .rax) (s.regs.get r)).1).set .rdx
        (Value.mulPair .q (s.regs.get .rax) (s.regs.get r)).2,
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.mulFlags (Value.mulOverflow .q (s.regs.get .rax) (s.regs.get r)) (s.oracle.bits s.oracle.cursor)
        (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit, Cpu.setMdPair]

theorem shrd5_step (len : Nat) :
    X86.step ⟨.dshift .shrd .q (.reg .rax) .rdx (.imm8 5), len⟩ s = {s with
      regs := s.regs.set .rax (Flags.dshiftRes .shrd .q (s.regs.get .rax) (s.regs.get .rdx) 5),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.dshiftFlags .shrd .q (s.regs.get .rax)
        (Flags.dshiftRes .shrd .q (s.regs.get .rax) (s.regs.get .rdx) 5) 5
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2} := by
  have enc : (Size.q != Size.b) = true := rfl
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit, dshiftEncodable,
    Flags.shiftCount, dshiftMemUndefined, enc, Operand.isImm]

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

theorem inc_step (a : GPR) (len : Nat) :
    X86.step ⟨.un .inc .q (.reg a), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + 1#64), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.inc .q (s.regs.get a) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Flags.addResult]

theorem subRR_step (d r : GPR) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg d) (.reg r), len⟩ s = {s with
      regs := s.regs.set d (s.regs.get d - s.regs.get r), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get d) (s.regs.get r) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.subResult, and_mask_q]

theorem addRI_step (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg a) (.imm imm), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get a) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

theorem dec_step (a : GPR) (len : Nat) :
    X86.step ⟨.un .dec .q (.reg a), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a - 1#64), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.dec .q (s.regs.get a) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Flags.subResult]

theorem setne_step (len : Nat) :
    X86.step ⟨.setcc .ne (.reg .rax), len⟩ s = {s with
      regs := s.regs.set .rax
        (s.regs.get .rax &&& ~~~Size.b.mask ||| (if s.flags.zf = false then 1#64 else 0#64) &&& Size.b.mask),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, Cc.eval]

theorem movzbl_step (len : Nat) :
    X86.step ⟨.movx .zero .d .b .rax (.reg .rax), len⟩ s = {s with
      regs := s.regs.set .rax (s.regs.get .rax &&& Size.b.mask &&& Size.b.mask &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, Value.zext]

end

/-! ## Data accesses -/

section
open Ssz.X86_64.Machine
open Crypto.ARM64.Imported (DataAccess)
variable (s : Cpu) (len : Nat)

theorem acc_jcc (c : Cc) (d : Val) : accessOf ⟨.jcc c d, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem acc_jmp (d : Val) : accessOf ⟨.jmp (.rel d), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem acc_bsr (d r : GPR) : accessOf ⟨.bitcnt .bsr .q d (.reg r), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem acc_inc (a : GPR) : accessOf ⟨.un .inc .q (.reg a), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem acc_dec (a : GPR) : accessOf ⟨.un .dec .q (.reg a), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem acc_stImm (b : GPR) (d v : Val) :
    accessOf ⟨.mov .q (.mem {base := some b, disp := d}) (.imm v), len⟩ s = [⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem acc_ldIdx (dst base idx : GPR) :
    accessOf ⟨.mov .q (.reg dst) (.mem {base := some base, index := some idx, scale := Scale.s8, disp := 0}), len⟩ s =
      [⟨false, s.regs.get base + s.regs.get idx * 8, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes,
    Scale.toVal]

theorem acc_orMR (b r : GPR) (d : Val) :
    accessOf ⟨.bin .or .q (.mem {base := some b, disp := d}) (.reg r), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem acc_cmpMI (b : GPR) (d imm : Val) :
    accessOf ⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem acc_shift (k : ShiftKind) (r : GPR) (amt : ShiftAmt) : accessOf ⟨.shift k .q (.reg r) amt, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem acc_imulRI (d r : GPR) (imm : Val) : accessOf ⟨.imulr .q d (.reg r) (some imm), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem acc_mul (r : GPR) : accessOf ⟨.muldiv .mul .q (.reg r), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem acc_shrd : accessOf ⟨.dshift .shrd .q (.reg .rax) .rdx (.imm8 5), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem acc_setne : accessOf ⟨.setcc .ne (.reg .rax), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem acc_movzbl : accessOf ⟨.movx .zero .d .b .rax (.reg .rax), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem acc_movImmD (r : GPR) (v : Val) : accessOf ⟨.mov .d (.reg r) (.imm v), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem acc_movRRd (d r : GPR) : accessOf ⟨.mov .d (.reg d) (.reg r), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

end

end Ssz.X86_64.ssz_get_generalized_index
