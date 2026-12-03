import SszProofs.X86_64.ssz_encode_value.PartRun

/-! A `BitList` part (offsets 0xf0 to 0x11f): `ceil(count / 8)` bytes copied, then
`count mod 8` computed and `cursor.out` loaded for the delimiter. Bit lemmas for the
delimiter. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody InSpan PartAt partBody)
open Crypto.ARM64.Imported (DataAccess)

theorem and7 (c : Nat) : nv c &&& Size.d.mask &&& (7#64 &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask = nv (c % 8) := by
  have h7 : (7#64 &&& Size.d.mask) = 7#64 := by decide
  have hm : BitVec.toNat (Size.d.mask) = 2 ^ 32 - 1 := rfl
  have h7' : BitVec.toNat (7#64) = 2 ^ 3 - 1 := rfl
  rw [h7]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, hm, h7', BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem clc (k : Nat) (hk : k < 8) :
    Flags.shiftCount Size.d (BitVec.setWidth 8 (nv k) &&& BitVec.setWidth 8 Size.b.mask) = k := by
  simp [Flags.shiftCount, Size.mask]
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shv (k : Nat) (hk : k < 8) :
    (((1#64 &&& Size.d.mask &&& Size.d.mask) &&& Size.d.mask) <<< k &&& Size.d.mask &&& Size.d.mask) = nv (2 ^ k) := by
  interval_cases k <;> rfl

theorem orb (b : BitVec 8) (k : Nat) (hk : k < 8) :
    BitVec.setWidth 8 (((BitVec.setWidth 64 b ||| nv (2 ^ k) &&& Size.b.mask) &&& Size.b.mask) >>> (8 * 0)) =
      (b ||| (UInt8.ofNat 1 <<< UInt8.ofNat k).toBitVec) := by
  simp [Size.mask]
  have e : (255#8 : BitVec 8) = BitVec.allOnes 8 := rfl
  simp only [e, BitVec.and_allOnes]
  interval_cases k <;> exact congrArg (b ||| ·) (by decide)

theorem ne_logic_d (v : Val) (af : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .d v af f) = !(v &&& Size.d.mask == 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc]

theorem shr3 (c : Nat) (hc : c + 7 < 2 ^ 64) : nv (c + 7) >>> (3 % 64) = nv ((c + 7) / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hc, show (2 : Nat) ^ 3 = 8 from rfl]
  omega

section
variable (s : Cpu) (live : s.ms = none)
include live

abbrev shlV (s : Cpu) : Val := (s.regs.get .rax &&& Size.d.mask) <<<
  Flags.shiftCount Size.d (BitVec.setWidth 8 (s.regs.get .rcx) &&& BitVec.setWidth 8 Size.b.mask) &&&
    Size.d.mask &&& Size.d.mask

/-- `shl %cl, %eax`: registers, RIP, memory, DF. -/
theorem shlD_regs : (X86.step i332 s).regs = s.regs.set .rax (shlV s) := by
  by_cases hc : Flags.shiftCount Size.d (BitVec.setWidth 8 (s.regs.get .rcx) &&& BitVec.setWidth 8 Size.b.mask) = 0 <;>
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal,
      Cpu.undefBit, hc, shlV]

theorem shlD_rest : (X86.step i332 s).rip = s.rip + 2#64 ∧ (X86.step i332 s).mem = s.mem ∧
    (X86.step i332 s).ms = none ∧ (X86.step i332 s).flags.df = s.flags.df := by
  by_cases hc : Flags.shiftCount Size.d (BitVec.setWidth 8 (s.regs.get .rcx) &&& BitVec.setWidth 8 Size.b.mask) = 0 <;>
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal,
      Cpu.undefBit, hc, df_shift]

end

end Ssz.X86_64.ssz_encode_value
