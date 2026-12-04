import SszProofs.X86_64.Fetch

/-! The meaning under `X86.step` of the instruction forms of the ENTER and
LEAVE frame macros, of the moves and of calls and returns. Each lemma is an
equation of the whole machine state, so frames follow by `rfl`-free rewriting. -/
namespace Ssz.X86_64
open X86

theorem and_mask_q (x : Val) : x &&& Size.q.mask = x := by
  have : Size.q.mask = BitVec.allOnes 64 := rfl
  rw [this, BitVec.and_allOnes]

variable (s : Cpu) (live : s.ms = none)
include live

theorem push_step (r : GPR) (len : Nat) :
    X86.step ⟨.push .q (.reg r), len⟩ s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (s.regs.get r),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.push,
    Cpu.writeMem, Cpu.setReg, Cpu.setRip, Size.bytes, Value.writeView, Op.lockIllegal]

theorem pop_step (r : GPR) (len : Nat) :
    X86.step ⟨.pop .q (.reg r), len⟩ s = {s with
      regs := (s.regs.set .rsp (s.regs.get .rsp + 8)).set r (s.mem.readSize .q (s.regs.get .rsp)),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.popValue, Cpu.readMem,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Size.bytes, Value.writeView, Op.lockIllegal]

theorem movLoad_step (dst base : GPR) (disp : Val) (len : Nat) :
    X86.step ⟨.mov .q (.reg dst) (.mem {base := some base, disp := disp}), len⟩ s = {s with
      regs := s.regs.set dst (s.mem.readSize .q (s.regs.get base + disp)),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Op.lockIllegal]

theorem movStore_step (src base : GPR) (disp : Val) (len : Nat) :
    X86.step ⟨.mov .q (.mem {base := some base, disp := disp}) (.reg src), len⟩ s = {s with
      mem := s.mem.writeSize .q (s.regs.get base + disp) (s.regs.get src),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc,
    Op.lockIllegal, and_mask_q]

theorem movReg_step (dst src : GPR) (len : Nat) :
    X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s = {s with
      regs := s.regs.set dst (s.regs.get src),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Op.lockIllegal, and_mask_q]

theorem lea_step (dst base : GPR) (disp : Val) (len : Nat) :
    X86.step ⟨.lea .q dst {base := some base, disp := disp}, len⟩ s = {s with
      regs := s.regs.set dst (s.regs.get base + disp),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView,
    Op.lockIllegal]

theorem call_step (disp : Val) (len : Nat) (valid : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.call (.rel disp), len⟩ s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (s.rip + BitVec.ofNat 64 len),
      rip := s.rip + BitVec.ofNat 64 len + disp} := by
  simp [X86.step, Cpu.stopped, live, valid, Cpu.push, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Size.bytes, Value.writeView, Op.lockIllegal]

theorem ret_step (len : Nat) (valid : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step ⟨.ret, len⟩ s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 8),
      rip := s.mem.readSize .q (s.regs.get .rsp)} := by
  simp [X86.step, Cpu.stopped, live, valid, Cpu.readMem, Cpu.setReg, Value.writeView, Op.lockIllegal]

end Ssz.X86_64

namespace Ssz.X86_64
open X86

/-- `sub $imm, %rsp`: only RSP, the flags and RIP change. -/
theorem subRsp_step (s : Cpu) (live : s.ms = none) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg .rsp) (.imm imm), len⟩ s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get .rsp) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.subResult, and_mask_q]

/-- `add $imm, %rsp`: only RSP, the flags and RIP change. -/
theorem addRsp_step (s : Cpu) (live : s.ms = none) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg .rsp) (.imm imm), len⟩ s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get .rsp) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

/-- `xor %eax, %eax`: RAX is zero; the flags and the undefined-bit oracle move. -/
theorem zeroEax_step (s : Cpu) (live : s.ms = none) (len : Nat) :
    X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), len⟩ s = {s with
      regs := s.regs.set .rax 0, rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags, oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Cpu.undefBit]

end Ssz.X86_64
