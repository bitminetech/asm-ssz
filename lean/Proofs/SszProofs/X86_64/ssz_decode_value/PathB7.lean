import SszProofs.X86_64.ssz_decode_value.PathB6

/-! Group (b) on x86-64: the instruction forms of the `BitList` part (labels 33 to 36).

Step facts (`movzxB_facts`, `testD_facts`, `bsrD_facts`, `shlCl_facts`, `notD_facts`, `andB_facts`,
`lea8_facts`) and their `Bd` forms. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)

theorem readB_val (M : Mem) (p : Val) :
    M.readSize .b p &&& Size.b.mask &&& Size.d.mask = BitVec.ofNat 64 (M.read p).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hx : (M.read p).toNat < 256 := (M.read p).isLt
  simp [Mem.readSize, Mem.readN, Size.bytes, Size.mask, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft]
  generalize (M.read p).toNat = x at hx ⊢
  have h0 : x % 18446744073709551616 = x := Nat.mod_eq_of_lt (by omega)
  have h1 : x &&& 255 = x := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hx
  have h2 : x &&& 4294967295 = x := by
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h0, h1, h2]

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem movzxB_facts (dst base : GPR) (disp : Val) (len : Nat) :
    (X86.step ⟨.movx .zero .d .b dst (.mem {base := some base, disp := disp}), len⟩ s).regs =
      s.regs.set dst (BitVec.ofNat 64 (s.mem.read (s.regs.get base + disp)).toNat) ∧
    (X86.step ⟨.movx .zero .d .b dst (.mem {base := some base, disp := disp}), len⟩ s).rip =
      s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.movx .zero .d .b dst (.mem {base := some base, disp := disp}), len⟩ s).mem = s.mem ∧
    (X86.step ⟨.movx .zero .d .b dst (.mem {base := some base, disp := disp}), len⟩ s).ms = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal, Value.zext, Value.trunc,
    Size.bytes, readB_val]

theorem testD_facts (a : GPR) (len : Nat) :
    (X86.step ⟨.bin .test .d (.reg a) (.reg a), len⟩ s).flags.zf =
      decide (s.regs.get a &&& Size.d.mask = 0) ∧
    (X86.step ⟨.bin .test .d (.reg a) (.reg a), len⟩ s).regs = s.regs ∧
    (X86.step ⟨.bin .test .d (.reg a) (.reg a), len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.bin .test .d (.reg a) (.reg a), len⟩ s).mem = s.mem ∧
    (X86.step ⟨.bin .test .d (.reg a) (.reg a), len⟩ s).ms = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q, Cpu.undefBit, Flags.logic, Flags.fromResult,
    Value.isZero, BitVec.and_assoc, BitVec.and_self, beq_eq_decide]

theorem bsrD_facts (d r : GPR) (len : Nat) (hz : Value.isZero .d (Value.trunc .d (s.regs.get r)) = false) :
    (X86.step ⟨.bitcnt .bsr .d d (.reg r), len⟩ s).regs =
      s.regs.set d (Value.trunc .d (BitVec.ofNat 64 (Value.bitScanReverse .d (Value.trunc .d (s.regs.get r))))) ∧
    (X86.step ⟨.bitcnt .bsr .d d (.reg r), len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.bitcnt .bsr .d d (.reg r), len⟩ s).mem = s.mem ∧
    (X86.step ⟨.bitcnt .bsr .d d (.reg r), len⟩ s).ms = none := by
  have enc : (Size.d != Size.b) = true := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, bitcntEncodable, bitScanStep,
    Cpu.setRip, Cpu.setFlags, Cpu.setReg, Value.writeView, Op.lockIllegal, Cpu.undefBit, hz, enc]

theorem lea8_facts (dst base idx : GPR) (len : Nat) :
    (X86.step ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s8, disp := 0#64}, len⟩ s).regs =
      s.regs.set dst (s.regs.get base + s.regs.get idx * 8#64) ∧
    (X86.step ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s8, disp := 0#64}, len⟩ s).rip =
      s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s8, disp := 0#64}, len⟩ s).mem =
      s.mem ∧
    (X86.step ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s8, disp := 0#64}, len⟩ s).ms =
      none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal,
    Scale.toVal]

theorem shlCl_facts :
    (X86.step ⟨.shift .shl .d (.reg .rax) .cl, 2⟩ s).regs =
      s.regs.set .rax (((s.regs.get .rax &&& Size.d.mask) <<<
        (((s.regs.get .rcx).toNat % 256 &&& BitVec.toNat Size.b.mask % 256) % 32)) &&& Size.d.mask &&& Size.d.mask) ∧
    (X86.step ⟨.shift .shl .d (.reg .rax) .cl, 2⟩ s).rip = s.rip + 2#64 ∧
    (X86.step ⟨.shift .shl .d (.reg .rax) .cl, 2⟩ s).mem = s.mem ∧
    (X86.step ⟨.shift .shl .d (.reg .rax) .cl, 2⟩ s).ms = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  (simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit, Flags.shiftCount] <;>
    split <;> rfl)

theorem notD_facts :
    (X86.step ⟨.un .not .d (.reg .rax), 2⟩ s).regs =
      s.regs.set .rax (~~~(s.regs.get .rax &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask) ∧
    (X86.step ⟨.un .not .d (.reg .rax), 2⟩ s).rip = s.rip + 2#64 ∧
    (X86.step ⟨.un .not .d (.reg .rax), 2⟩ s).mem = s.mem ∧
    (X86.step ⟨.un .not .d (.reg .rax), 2⟩ s).ms = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit]

theorem andB_facts :
    (X86.step i812 s).mem =
      s.mem.writeSize .b (s.regs.get .r8 + s.regs.get .rdx + 18446744073709551615#64)
        (s.mem.readSize .b (s.regs.get .r8 + s.regs.get .rdx + 18446744073709551615#64) &&&
          (s.regs.get .rax &&& Size.b.mask) &&& Size.b.mask) ∧
    (X86.step i812 s).regs = s.regs ∧
    (X86.step i812 s).rip = s.rip + 5#64 ∧
    (X86.step i812 s).ms = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [i812, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal,
    Cpu.undefBit, Scale.toVal]

end

theorem acc_movzxB (s : Cpu) (len : Nat) (dst base : GPR) (disp : Val) :
    accessOf ⟨.movx .zero .d .b dst (.mem {base := some base, disp := disp}), len⟩ s =
      [⟨false, s.regs.get base + disp, 1⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem acc_nil_of (s : Cpu) (i : Instr) (h : accessOf i s = []) : SafeAcc e (Allowed m a) (accessOf i s) := by
  rw [h]; exact safeAcc_nil _ _

end Ssz.X86_64.ssz_decode_value
