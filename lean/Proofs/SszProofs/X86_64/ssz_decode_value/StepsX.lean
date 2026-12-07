import SszProofs.X86_64.ssz_decode_value.Code
import SszProofs.X86_64.ssz_child_level.Steps
import SszProofs.X86_64.ssz_get_generalized_index.Steps

/-! Step and access lemmas for two read-modify-write forms on a memory word that group (c)
uses (`add` of a register to a word, `dec` of a word). Own copies, so that this folder does
not import `ssz_encode_value`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem addMR_step (b r : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.mem {base := some b, disp := d}) (.reg r), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.mem.readSize .q (s.regs.get b + d)) (s.regs.get r) s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) + s.regs.get r)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal,
    and_mask_q, Flags.addResult]

theorem decM_step (b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.un .dec .q (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.dec .q (s.mem.readSize .q (s.regs.get b + d)) s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) - 1#64)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2, Operand.isMem, Ea.addr,
    Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q,
    Flags.subResult]

end

namespace Acc
open Machine
variable (s : Cpu) (len : Nat)

theorem addMR (b r : GPR) (d : Val) :
    accessOf ⟨.bin .add .q (.mem {base := some b, disp := d}) (.reg r), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem decM (b : GPR) (d : Val) :
    accessOf ⟨.un .dec .q (.mem {base := some b, disp := d}), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

end Acc

end Ssz.X86_64.ssz_decode_value
