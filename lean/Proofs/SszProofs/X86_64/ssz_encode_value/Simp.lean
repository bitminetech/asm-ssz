import SszProofs.X86_64.ssz_encode_value.Mem

/-! The remaining step lemmas of `ssz_encode_value`, the jump pieces, and `ev_path`, the
`simp` call that unfolds `PathOk` of a path. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem leaIdx4_step (dst base idx : GPR) (len : Nat) :
    X86.step ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s4, disp := 0}, len⟩ s = {s with
      regs := s.regs.set dst (s.regs.get base + s.regs.get idx * 4 + 0),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView,
    Op.lockIllegal, Scale.toVal]

theorem subRR_step (d r : GPR) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg d) (.reg r), len⟩ s = {s with
      regs := s.regs.set d (s.regs.get d - s.regs.get r),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get d) (s.regs.get r) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, and_mask_q, Flags.subResult]

end

/-! ## Jumps -/

section
variable {e : Env} {m : Bytes} {a : Ssz.Contract.EncodeValue.Args}

theorem jcc_taken_piece (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jcc c d, len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = true) (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ e.bound)
    (valid : e.link.Valid) :
    Piece e m a s {s with rip := pcAt e.link T} [(s.rip, ⟨.jcc c d, len⟩)] 1 := by
  have tgt := pc_jump e.link j len T d target
  have st : X86.step ⟨.jcc c d, len⟩ s = {s with rip := pcAt e.link T} := by
    rw [jcc_taken s live c d len holds (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_piece (m := m) (a := a) j _ ok s pc live text rfl rfl (by simp [accessOf_jcc, safeAcc_nil]) dep
  rw [st] at p; exact p

theorem jcc_fall_piece (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jcc c d, len⟩] = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = false) (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ e.bound) :
    Piece e m a s {s with rip := pcAt e.link (j + len)} [(s.rip, ⟨.jcc c d, len⟩)] 1 := by
  have st : X86.step ⟨.jcc c d, len⟩ s = {s with rip := pcAt e.link (j + len)} := by
    rw [jcc_not s live c d len holds, pc, pc_next]
  have p := one_piece (m := m) (a := a) j _ ok s pc live text rfl rfl (by simp [accessOf_jcc, safeAcc_nil]) dep
  rw [st] at p; exact p

theorem jmp_piece (j : Nat) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jmp (.rel d), len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ e.bound) (valid : e.link.Valid) :
    Piece e m a s {s with rip := pcAt e.link T} [(s.rip, ⟨.jmp (.rel d), len⟩)] 1 := by
  have tgt := pc_jump e.link j len T d target
  have st : X86.step ⟨.jmp (.rel d), len⟩ s = {s with rip := pcAt e.link T} := by
    rw [jmp_step s live d len (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_piece (m := m) (a := a) j _ ok s pc live text rfl rfl (by simp [accessOf_jmp, safeAcc_nil]) dep
  rw [st] at p; exact p

/-- A conditional jump either way: the state after it is the state with RIP at the
target when the condition holds, else at the next instruction. -/
theorem jcc_piece (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jcc c d, len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ e.bound) (valid : e.link.Valid) :
    Piece e m a s {s with rip := pcAt e.link (if c.eval s.flags then T else j + len)} [(s.rip, ⟨.jcc c d, len⟩)] 1 := by
  cases hc : c.eval s.flags
  · exact jcc_fall_piece j c d len ok s pc live text hc dep
  · exact jcc_taken_piece j c d len ok T hT target s pc live text hc dep valid

end

/-- The offset of the instruction after the status check of a call at site `J`
(`test %rax, %rax` and `jnz` to label 280). -/
def chk : Nat → Nat
  | 913 => 10
  | _ => 14

theorem ev_offset : ev.offset = 3744 := by decide +kernel

theorem toNat_zero' : BitVec.toNat (0 : Val) = 0 := rfl

end Ssz.X86_64.ssz_encode_value

/-- Unfold `PathOk` of a path with the step and access lemmas of the routine. -/
syntax "ev_path" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ev_path $[[$hs,*]]?) => do
    let hs : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := match hs with
      | some hs => hs.getElems
      | none => #[]
    `(tactic| simp (config := {decide := true}) only [Ssz.X86_64.ssz_encode_value.PathOk,
      Ssz.X86_64.ssz_encode_value.runPath,
      Ssz.X86_64.movReg_step, Ssz.X86_64.movLoad_step, Ssz.X86_64.movStore_step, Ssz.X86_64.testRR_step,
      Ssz.X86_64.lea_step, Ssz.X86_64.cmpRegImm_step, Ssz.X86_64.cmpRegReg_step, Ssz.X86_64.addRI_step,
      Ssz.X86_64.addRR_step, Ssz.X86_64.stImm_step, Ssz.X86_64.addRMd_step, Ssz.X86_64.imul3_step,
      Ssz.X86_64.shlRI_step, Ssz.X86_64.zeroEax_step, Ssz.X86_64.movImmD_step,
      Ssz.X86_64.ssz_get_generalized_index.leaIdx_step, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step,
      Ssz.X86_64.ssz_get_generalized_index.shrI_step, Ssz.X86_64.ssz_get_generalized_index.shlCl_step,
      Ssz.X86_64.ssz_encode_value.leaIdx4_step, Ssz.X86_64.ssz_encode_value.subRR_step,
      Ssz.X86_64.ssz_encode_value.andRId_step, Ssz.X86_64.ssz_encode_value.orMRb_step,
      Ssz.X86_64.ssz_encode_value.stImmB_step, Ssz.X86_64.ssz_encode_value.stIdxD_step,
      Ssz.X86_64.ssz_encode_value.testMI_step, Ssz.X86_64.ssz_encode_value.addMI_step,
      Ssz.X86_64.ssz_encode_value.addMR_step, Ssz.X86_64.ssz_encode_value.incM_step,
      Ssz.X86_64.ssz_encode_value.decM_step, Ssz.X86_64.ssz_encode_value.imulRM_step,
      Ssz.X86_64.ssz_encode_value.cmpRM_step,
      Ssz.X86_64.ssz_encode_value.pc_next, Ssz.X86_64.ssz_encode_value.chk, Nat.reduceAdd, Regs.get_set_ne, Regs.get_set_same,
      true_and, and_true, Machine.accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, isCall, if_false, List.append_nil, List.nil_append, BitVec.add_zero,
      Ssz.X86_64.ssz_encode_value.safeAcc_nil, Ssz.X86_64.ssz_encode_value.toNat_zero', Nat.add_zero,
      Ssz.X86_64.ssz_encode_value.nv_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $hs,*])
