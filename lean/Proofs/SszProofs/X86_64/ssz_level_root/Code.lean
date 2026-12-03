import SszProofs.X86_64.MerkleRecPiece
import SszProofs.X86_64.MerkleRecMachines
import SszProofs.X86_64.ssz_value_level.Steps

/-! The instructions of `ssz_level_root` as decoded from the image (routine start `0x1620`
in `.text`), by straight block. Label 90 is at offset 0x80. The two calls go to
`ssz_subtree_root` (`0x16c0`) and `ssz_hash_pair` (`0x1260`). -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine MerkleRec

abbrev lr : Routine := level_root

def ld (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.reg dst) (.mem {base := some base, disp := d}), len⟩
def stR (base src : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.reg src), len⟩
def stI (base : GPR) (d v : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.imm v), len⟩
def movR (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def leaI (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.lea .q dst {base := some base, disp := d}, len⟩
def cmpMI (base : GPR) (d v : Val) (len : Nat) : Instr := ⟨.bin .cmp .q (.mem {base := some base, disp := d}) (.imm v), len⟩
def jeI : Instr := ⟨.jcc .e 0x38, 2⟩
def zeroD : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def callS : Instr := ⟨.call (.rel 0x60), 5⟩
def callH : Instr := ⟨.call (.rel 0xfffffffffffffbc0), 5⟩
def retI : Instr := ⟨.ret, 1⟩

/-- Offsets 0x0e to 0x38: the arguments, the `Range` (0, depth) at RSP, the callee arguments. -/
def preB : List Instr :=
  [movR .rbx .rdi, movR .r12 .rsi, movR .r13 .rdx, movR .r14 .rcx, stI .rsp 0 0 8, ld .rax .r12 0x28 5,
   stR .rsp .rax 8 5, movR .rdi .rbx, movR .rsi .r12, movR .rdx .rsp, movR .rcx .r13, movR .r8 .r14]
/-- Offsets 0x48 to 0x78: the mix-in bytes at RSP + 16 and the arguments of `ssz_hash_pair`. -/
def mixB : List Instr :=
  [ld .rax .r12 0x38 5, stR .rsp .rax 0x10 5, stI .rsp 0x18 0 9, stI .rsp 0x20 0 9, stI .rsp 0x28 0 9,
   movR .rdi .rbx, movR .rsi .r14, leaI .rdx .rsp 0x10 5, movR .rcx .r14]

theorem l_enter : listed lr 0 (enterCode 0x38 4) = true := by decide +kernel
theorem l_pre : listed lr 0x0e preB = true := by decide +kernel
theorem l_callS : listed lr 0x3b [callS] = true := by decide +kernel
theorem l_cmp : listed lr 0x40 [cmpMI .r12 0x30 0 6] = true := by decide +kernel
theorem l_je : listed lr 0x46 [jeI] = true := by decide +kernel
theorem l_mix : listed lr 0x48 mixB = true := by decide +kernel
theorem l_callH : listed lr 0x7b [callH] = true := by decide +kernel
theorem l_zero : listed lr 0x80 [zeroD] = true := by decide +kernel
theorem l_leave : listed lr 0x82 (leaveCode 0x38 4) = true := by decide +kernel
theorem l_ret : listed lr 0x90 [retI] = true := by decide +kernel

theorem member : lr ∈ routines := by simp [routines]

theorem size_eq : lr.bytes.size = 0x91 := by decide +kernel

abbrev pcAt (link : Link) (j : Nat) : Val := pcOf lr link j

theorem callS_target (link : Link) :
    pcAt link 0x3b + BitVec.ofNat 64 5 + 0x60 = link.base + BitVec.ofNat 64 subtree_root.offset := by
  unfold pcAt pcOf
  rw [show lr.offset = 0x1620 from rfl, show subtree_root.offset = 0x16c0 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callH_target (link : Link) :
    pcAt link 0x7b + BitVec.ofNat 64 5 + 0xfffffffffffffbc0 = link.base + BitVec.ofNat 64 hash_pair.offset := by
  unfold pcAt pcOf
  rw [show lr.offset = 0x1620 from rfl, show hash_pair.offset = 0x1260 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem je_target (link : Link) : pcAt link 0x46 + BitVec.ofNat 64 2 + 0x38 = pcAt link 0x80 :=
  pcOf_jump lr link 0x46 2 0x80 0x38 (by decide)

/-! ## Step lemmas -/

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem cmpMId_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step (cmpMI b d imm len) s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get b + d)) imm s.flags} := by
  simp [cmpMI, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

end

theorem accessOf_cmpMId (b : GPR) (d imm : Val) (len : Nat) (s : Cpu) :
    accessOf (cmpMI b d imm len) s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [cmpMI, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

end Ssz.X86_64.ssz_level_root
