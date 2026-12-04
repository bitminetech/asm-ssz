import SszProofs.X86_64.ssz_encode_value.Code
import SszProofs.X86_64.ssz_child_level.Steps
import SszProofs.X86_64.ssz_get_generalized_index.Steps

/-! Step lemmas for the instruction forms of `ssz_encode_value` that the shared files and
the earlier functions do not cover: `rep movsb` (one byte per step, RIP kept until RCX is
0), the byte and dword stores, the read-modify-write forms on memory words, `test` and
`cmp` with a memory operand, `imul` by a memory word, 32-bit `and` and `shl` by CL. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64

section
variable (s : Cpu) (live : s.ms = none)
include live

/-- One iteration of `rep movsb` with RCX not 0 and DF clear: one byte moves, RSI and RDI
advance, RCX drops, RIP stays. -/
theorem movsb_step (len : Nat) (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step ⟨.repstrop .rep .movs .b, len⟩ s = {s with
      regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
        (s.regs.get .rcx - 1#64),
      mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi))} := by
  have nz' : (s.regs.get .rcx = 0#64) = False := eq_false nz
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live, stringIter, Cpu.readMem, Cpu.writeMem,
    Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal, repApplies, RepPrefix.terminates, df, nz', Size.bytes]

/-- `rep movsb` with RCX = 0: no access, RIP moves on. -/
theorem movsb_done (len : Nat) (z : s.regs.get .rcx = 0) :
    X86.step ⟨.repstrop .rep .movs .b, len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len} := by
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live, stringIter, Cpu.readMem, Cpu.writeMem,
    Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal, repApplies, RepPrefix.terminates, z, Size.bytes]

theorem andRId_step (r : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .and .d (.reg r) (.imm imm), len⟩ s = {s with
      regs := s.regs.set r (s.regs.get r &&& Size.d.mask &&& (imm &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .d (s.regs.get r &&& Size.d.mask &&& (imm &&& Size.d.mask) &&& Size.d.mask)
        (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal, Cpu.undefBit]

theorem orMRb_step (b r : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .or .b (.mem {base := some b, disp := d}) (.reg r), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .b ((s.mem.readSize .b (s.regs.get b + d) ||| s.regs.get r &&& Size.b.mask) &&& Size.b.mask)
        (s.oracle.bits s.oracle.cursor) s.flags,
      mem := s.mem.writeSize .b (s.regs.get b + d)
        ((s.mem.readSize .b (s.regs.get b + d) ||| s.regs.get r &&& Size.b.mask) &&& Size.b.mask),
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal,
    Cpu.undefBit]

theorem stImmB_step (b : GPR) (d v : Val) (len : Nat) :
    X86.step ⟨.mov .b (.mem {base := some b, disp := d}) (.imm v), len⟩ s = {s with
      mem := s.mem.writeSize .b (s.regs.get b + d) (v &&& Size.b.mask), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, wellFormed2, Operand.isMem, Ea.addr, Ea.offset,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc, Op.lockIllegal]

theorem stIdxD_step (b i r : GPR) (sc : Scale) (len : Nat) :
    X86.step ⟨.mov .d (.mem {base := some b, index := some i, scale := sc, disp := 0}) (.reg r), len⟩ s = {s with
      mem := s.mem.writeSize .d (s.regs.get b + s.regs.get i * sc.toVal) (s.regs.get r &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem, Ea.addr,
    Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc, Op.lockIllegal]

theorem testMI_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step ⟨.bin .test .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.mem.readSize .q (s.regs.get b + d) &&& imm) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q, Cpu.undefBit]

theorem addMI_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.mem.readSize .q (s.regs.get b + d)) imm s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) + imm)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2, Operand.isMem, Ea.addr,
    Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q,
    Flags.addResult]

theorem addMR_step (b r : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.mem {base := some b, disp := d}) (.reg r), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.mem.readSize .q (s.regs.get b + d)) (s.regs.get r) s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) + s.regs.get r)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal,
    and_mask_q, Flags.addResult]

theorem incM_step (b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.un .inc .q (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.inc .q (s.mem.readSize .q (s.regs.get b + d)) s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) + 1#64)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2, Operand.isMem, Ea.addr,
    Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q,
    Flags.addResult]

theorem decM_step (b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.un .dec .q (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.dec .q (s.mem.readSize .q (s.regs.get b + d)) s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) - 1#64)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2, Operand.isMem, Ea.addr,
    Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q,
    Flags.subResult]

theorem imulRM_step (dr b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.imulr .q dr (.mem {base := some b, disp := d}) none, len⟩ s = {s with
      regs := s.regs.set dr (Value.imulPair .q (s.regs.get dr) (s.mem.readSize .q (s.regs.get b + d))).1,
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.mulFlags (Value.imulOverflow .q (s.regs.get dr) (s.mem.readSize .q (s.regs.get b + d)))
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2.draw.2} := by
  have enc : imulrEncodable .q = true := rfl
  simp [X86.step, Cpu.stopped, live, enc, Cpu.readOperand, Cpu.getReg, Cpu.readMem, Operand.isMem, Ea.addr, Ea.offset,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal, and_mask_q, Cpu.undefBit]

theorem cmpRM_step (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b + d)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

end


namespace Acc
open Machine
variable (s : Cpu) (len : Nat)

theorem movsb (nz : s.regs.get .rcx ≠ 0) :
    accessOf ⟨.repstrop .rep .movs .b, len⟩ s = [⟨false, s.regs.get .rsi, 1⟩, ⟨true, s.regs.get .rdi, 1⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]
  exact nz

theorem movsb_done (z : s.regs.get .rcx = 0) : accessOf ⟨.repstrop .rep .movs .b, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes, z]

theorem andRId (r : GPR) (imm : Val) : accessOf ⟨.bin .and .d (.reg r) (.imm imm), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem orMRb (b r : GPR) (d : Val) :
    accessOf ⟨.bin .or .b (.mem {base := some b, disp := d}) (.reg r), len⟩ s =
      [⟨false, s.regs.get b + d, 1⟩, ⟨true, s.regs.get b + d, 1⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem stImmB (b : GPR) (d v : Val) :
    accessOf ⟨.mov .b (.mem {base := some b, disp := d}) (.imm v), len⟩ s = [⟨true, s.regs.get b + d, 1⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem stIdxD (b i r : GPR) (sc : Scale) :
    accessOf ⟨.mov .d (.mem {base := some b, index := some i, scale := sc, disp := 0}) (.reg r), len⟩ s =
      [⟨true, s.regs.get b + s.regs.get i * sc.toVal, 4⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem testMI (b : GPR) (d imm : Val) :
    accessOf ⟨.bin .test .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem addMI (b : GPR) (d imm : Val) :
    accessOf ⟨.bin .add .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem addMR (b r : GPR) (d : Val) :
    accessOf ⟨.bin .add .q (.mem {base := some b, disp := d}) (.reg r), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem incM (b : GPR) (d : Val) :
    accessOf ⟨.un .inc .q (.mem {base := some b, disp := d}), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem decM (b : GPR) (d : Val) :
    accessOf ⟨.un .dec .q (.mem {base := some b, disp := d}), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem imulRM (dr b : GPR) (d : Val) :
    accessOf ⟨.imulr .q dr (.mem {base := some b, disp := d}) none, len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem cmpRM (a b : GPR) (d : Val) :
    accessOf ⟨.bin .cmp .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

end Acc

end Ssz.X86_64.ssz_encode_value
