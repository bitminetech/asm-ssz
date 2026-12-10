import SszProofs.X86_64.ssz_build_proof.LoopBase
import SszProofs.X86_64.ssz_subtree_root.Steps
import SszProofs.X86_64.MerkleSteps
import SszProofs.X86_64.ssz_value_level.Steps2

/-! Step lemmas for the instruction forms of the level loop of `ssz_build_proof` that no
shared file covers: `dec` of a register, `xor` of an immediate, `lea` with scale 2, `sub`
of a memory word; and a `jcc` as a piece between frame states. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem decR_step (a : GPR) (len : Nat) :
    X86.step ⟨.un .dec .q (.reg a), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a - 1#64), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.dec .q (s.regs.get a) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, and_mask_q, Flags.subResult]

theorem xorRI_step (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .xor .q (.reg a) (.imm imm), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a ^^^ imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.regs.get a ^^^ imm) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Value.writeView, Cpu.setRip, Cpu.setFlags,
    Value.trunc, Op.lockIllegal, and_mask_q, Cpu.undefBit]

theorem leaS2_step (dst base idx : GPR) (disp : Val) (len : Nat) :
    X86.step ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s2, disp := disp}, len⟩ s = {s with
      regs := s.regs.set dst (s.regs.get base + s.regs.get idx * 2 + disp),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView,
    Op.lockIllegal, Scale.toVal]

theorem addRMd_step (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + s.mem.readSize .q (s.regs.get b + d)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b + d)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

theorem subRM_step (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a - s.mem.readSize .q (s.regs.get b + d)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b + d)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.subResult, and_mask_q]

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Ssz.Contract.BuildProof.Args} (h : Setup e m a)
include h

/-- One `jcc` at `j` to `t`: taken when the condition holds, else on to `j + len`. -/
theorem jcc_piece {j t len : Nat} {c : Cc} {d : Val} (l : listed bp j [⟨.jcc c d, len⟩] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 len + d = pcAt e.link t) (ht : t < 1309)
    {u : Cpu} (hu : At e j u) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ g.ms = none ∧
      g.rip = pcAt e.link (if c.eval u.flags = true then t else j + len) ∧
      g.regs = u.regs ∧ g.mem = u.mem ∧ g.flags = u.flags := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by simp [accessOf_jcc, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  by_cases hc : c.eval u.flags = true
  · have cn : canonical (u.rip + BitVec.ofNat 64 len + d) = true := by
      rw [hu.rip, tgt]; exact pcOf_canonical bp member e.link h.adm.valid t (by rw [size_eq]; exact ht)
    rw [jcc_taken u hu.live c d len hc cn] at p
    exact ⟨_, _, p, hu.live, by rw [if_pos hc]; show u.rip + _ + _ = _; rw [hu.rip, tgt], rfl, rfl, rfl⟩
  · rw [jcc_not u hu.live c d len (by simpa using hc)] at p
    exact ⟨_, _, p, hu.live, by rw [if_neg hc]; show u.rip + _ = _; rw [hu.rip, pcOf_next], rfl, rfl, rfl⟩

/-- A `cmpq $imm, d(%b)` at `j`. -/
theorem cmpM_piece {j len : Nat} {b : GPR} {d imm : Val}
    (l : listed bp j [⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩] = true)
    {u : Cpu} (hu : At e j u)
    (safe : ∀ k < 8, stack e (u.regs.get b + d + BitVec.ofNat 64 k) ∨ code e.link (u.regs.get b + d + BitVec.ofNat 64 k) ∨
      Allowed e m a false (u.regs.get b + d + BitVec.ofNat 64 k)) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ g.ms = none ∧ g.rip = pcAt e.link (j + len) ∧
      g.regs = u.regs ∧ g.mem = u.mem ∧ g.flags = Flags.sub .q (u.mem.readSize .q (u.regs.get b + d)) imm u.flags := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by
      rw [accessOf_cmpMem]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      exact safe k hk) (by rw [hu.rsp]; exact h.dsp)
  rw [cmpMem_step u hu.live] at p
  exact ⟨_, _, p, hu.live, by show u.rip + _ = _; rw [hu.rip, pcOf_next], rfl, rfl, rfl⟩

end Setup

end Ssz.X86_64.ssz_build_proof
