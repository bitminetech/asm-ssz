import SszProofs.X86_64.ssz_decode_value.PathE0

/-! Group (e) on x86-64: step and access lemmas of the instruction forms of labels 50 to 69
that no earlier file has (own copies, shared by nothing else):
`div`, `imul` with a memory source, 32-bit loads (plain and indexed by 4), `test` of a byte with
an immediate, `inc` of a word, `and` and `add` of a register with an immediate, `lea` indexed by 4. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem divQ_step (r : GPR) (len : Nat) (hnz : s.regs.get r ≠ 0) (hhi : s.regs.get .rdx = 0) :
    X86.step ⟨.muldiv .div .q (.reg r), len⟩ s = {s with
      regs := (s.regs.set .rax (s.regs.get .rax / s.regs.get r)).set .rdx (s.regs.get .rax % s.regs.get r),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.divFlags (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1 + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1 + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2.draw.2.draw.2.draw.2} := by
  have hd : Value.divPairU .q (s.mdHi .q) (s.regs.get .rax) (s.regs.get r) =
      some (s.regs.get .rax / s.regs.get r, s.regs.get .rax % s.regs.get r) := by
    have h1 : s.mdHi .q = 0 := by simp [Cpu.mdHi, Cpu.getReg, hhi]
    rw [h1]
    have hn0 : (s.regs.get r).toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
    unfold Value.divPairU Value.dividendU
    have hlt := (s.regs.get .rax).isLt
    have hlr := (s.regs.get r).isLt
    have hq : (s.regs.get .rax).toNat / (s.regs.get r).toNat < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    have hm : ∀ x : Nat, x < 2 ^ 64 → x &&& BitVec.toNat Size.q.mask = x := by
      intro x hx
      rw [show BitVec.toNat Size.q.mask = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt hx
    simp [Value.uval, Value.trunc, Size.bits, hm _ hlt, hm _ hlr, hn0]
    refine ⟨hq, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_udiv]; exact hq
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_umod]; exact lt_of_le_of_lt (Nat.mod_le _ _) hlt
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Value.writeView, Cpu.setRip,
    Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Cpu.undefBit, Cpu.setMdPair, hd]

theorem imulM_step (b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.imulr .q .rax (.mem {base := some b, disp := d}) none, len⟩ s = {s with
      regs := s.regs.set .rax (Value.imulPair .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get b + d))).1,
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.mulFlags (Value.imulOverflow .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get b + d)))
        (s.oracle.bits s.oracle.cursor)
        (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1 + 1)) s.flags,
      oracle := s.oracle.draw.2.draw.2.draw.2.draw.2} := by
  have enc : (Size.q != Size.b) = true := rfl
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setReg, Value.writeView, Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc,
    and_mask_q, Cpu.undefBit, imulrEncodable, enc]

theorem ld32_step (dst b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.mov .d (.reg dst) (.mem {base := some b, disp := d}), len⟩ s = {s with
      regs := s.regs.set dst (s.mem.readSize .d (s.regs.get b + d) &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Op.lockIllegal, Value.trunc]

theorem ld32x_step (dst b idx : GPR) (len : Nat) :
    X86.step ⟨.mov .d (.reg dst) (.mem {base := some b, index := some idx, scale := Scale.s4, disp := 0}), len⟩ s =
      {s with
        regs := s.regs.set dst (s.mem.readSize .d (s.regs.get b + s.regs.get idx * 4) &&& Size.d.mask),
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Op.lockIllegal, Scale.toVal, Value.trunc]

theorem testBI_step (len : Nat) (imm : Val) :
    X86.step ⟨.bin .test .b (.reg .rax) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .b (s.regs.get .rax &&& Size.b.mask &&& (imm &&& Size.b.mask) &&& Size.b.mask)
        (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, Cpu.undefBit]

theorem incM_step (b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.un .inc .q (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.inc .q (s.mem.readSize .q (s.regs.get b + d)) s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) + 1#64)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2, Operand.isMem, Ea.addr,
    Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q,
    Flags.addResult]

theorem andRIq_step (r : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .and .q (.reg r) (.imm imm), len⟩ s = {s with
      regs := s.regs.set r (s.regs.get r &&& imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.regs.get r &&& imm) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal, Cpu.undefBit, and_mask_q]

theorem addRIq_step (r : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg r) (.imm imm), len⟩ s = {s with
      regs := s.regs.set r (s.regs.get r + imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get r) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Op.lockIllegal, and_mask_q, Flags.addResult]

theorem leaX4_step (dst base idx : GPR) (len : Nat) :
    X86.step ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s4, disp := 0}, len⟩ s = {s with
      regs := s.regs.set dst (s.regs.get base + s.regs.get idx * 4), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal,
    Scale.toVal]


theorem cmpRMq_step (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b + d)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

end

theorem df_div (c p af z sf o : Bool) (f : Flags) : (Flags.divFlags c p af z sf o f).df = f.df := by
  simp [Flags.divFlags, Flags.allSixUndef]

theorem df_dec (sz : Size) (a : Val) (f : Flags) : (Flags.dec sz a f).df = f.df := by
  simp only [Flags.dec, Flags.fromResult]

theorem teq (v : Val) (f : Flags) (af : Bool) : Cc.e.eval (Flags.logic .q (v &&& v) af f) = decide (v = 0) := by
  rw [Ssz.X86_64.ssz_get_generalized_index.e_logic, BitVec.and_self]

theorem tne (v : Val) (f : Flags) (af : Bool) : Cc.ne.eval (Flags.logic .q (v &&& v) af f) = !decide (v = 0) := by
  rw [Ssz.X86_64.ssz_get_generalized_index.ne_logic, BitVec.and_self]

namespace Acc2
open Machine
variable (s : Cpu) (len : Nat)

theorem divQ (r : GPR) : accessOf ⟨.muldiv .div .q (.reg r), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses]

theorem imulM (b : GPR) (d : Val) :
    accessOf ⟨.imulr .q .rax (.mem {base := some b, disp := d}) none, len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes]

theorem ld32 (dst b : GPR) (d : Val) :
    accessOf ⟨.mov .d (.reg dst) (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 4⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes]

theorem ld32x (dst b idx : GPR) :
    accessOf ⟨.mov .d (.reg dst) (.mem {base := some b, index := some idx, scale := Scale.s4, disp := 0}), len⟩ s =
      [⟨false, s.regs.get b + s.regs.get idx * 4, 4⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Scale.toVal]

theorem testBI (imm : Val) : accessOf ⟨.bin .test .b (.reg .rax) (.imm imm), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem incM (b : GPR) (d : Val) :
    accessOf ⟨.un .inc .q (.mem {base := some b, disp := d}), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes]

theorem cmpRM (a b : GPR) (d : Val) :
    accessOf ⟨.bin .cmp .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes]

end Acc2

end Ssz.X86_64.ssz_decode_value
