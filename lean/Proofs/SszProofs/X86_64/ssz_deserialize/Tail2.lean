import SszProofs.X86_64.ssz_deserialize.Tail1
import SszProofs.X86_64.ssz_deserialize.CallD

/-! The tail of `ssz_deserialize_size` (offsets 0x112 to 0x189): the state `PS` after the call,
single instruction steps on it, and the exit state `DExit` at LEAVE (0x189). -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsr jcc8 jcc32 jmp8 jmp32 cmpRI cmpRR testRR movImmD subRR fixChk
  l_end_r l_fixE_r l_fixT_r l_varE_r l_varT_r l_zero_r size_r
  curN read_of_holds MVerdict)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

theorem subRR_stepD (s : Cpu) (live : s.ms = none) (d r : GPR) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg d) (.reg r), len⟩ s = {s with
      regs := s.regs.set d (s.regs.get d - s.regs.get r), rip := s.rip + BitVec.ofNat 64 len, flags := Flags.sub .q (s.regs.get d) (s.regs.get r) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.subResult, and_mask_q]

theorem acc_cmpRM (a b : GPR) (d : Val) (len : Nat) (s : Cpu) :
    accessOf ⟨.bin .cmp .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

/-- The state after the call, at offset `j`, with the registers DE_TOP keeps and the walk's memory. -/
structure PS (e : Env) (m : Bytes) (a : Args) (wr : Nat) (X : Address → Prop) (j : Nat) (w : Cpu) : Prop where
  live : w.ms = none
  df : w.flags.df = false
  rip : w.rip = pcOf dsr e.link j
  rsp : w.regs.get .rsp = SP e
  rbx : w.regs.get .rbx = nv (a.scratch + 96)
  r12 : w.regs.get .r12 = nv (rootAddr m a)
  r14 : w.regs.get .r14 = nv a.value
  r15 : w.regs.get .r15 = nv (if wr = 0 then 0 else a.value)
  mm : Mm e m a wr X w.mem
  fin : w.mem.readSize .q (nv (a.scratch + 120)) = nv (startOf m a + countOf m a)
  r13 : w.regs.get .r13 = nv a.serialized
  rbp : w.regs.get .rbp = nv a.scratch

/-- The exit state at LEAVE (0x189): the status, the size word when the status is 0. -/
theorem PS.of_after {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {j j' mode : Nat} {w f : Cpu}
    (c : AtCall dsr e m a 0 X 0 j' mode w) (hf : AfterCall dsr e m a 0 X j' w f) (hj : j = j' + 5) :
    PS e m a 0 X j f :=
  ⟨hf.live, hf.df, by rw [hf.rip, hj], hf.rsp,
    by rw [hf.regs _ (by simp [calleeSaved]), c.rbx], by rw [hf.regs _ (by simp [calleeSaved]), c.r12],
    by rw [hf.regs _ (by simp [calleeSaved]), c.r14], by rw [hf.regs _ (by simp [calleeSaved]), c.r15]; rfl,
    hf.mm, hf.fin,
    by rw [hf.regs _ (by simp [calleeSaved]), c.r13], by rw [hf.regs _ (by simp [calleeSaved]), c.rbp]⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {wr : Nat} {X : Address → Prop}

theorem ps_text {j : Nat} {w : Cpu} (hu : PS e m a wr X j w) : TextLoaded e.link w.mem := h.mm_text hu.mm

theorem frame_stack (k : Nat) (hk : k + 8 ≤ 128) :
    stack e (nv ((e.cpu.regs.get .rsp).toNat - 120 + k)) := by
  have rm := h.room
  exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)

/-- A load into `rax` or `rcx` from a frame word or a word through `r12`/`rbx` that is allowed. -/
theorem ps_ld {j : Nat} {w : Cpu} (hu : PS e m a wr X j w) (dst base : GPR) (d : Val) (len : Nat)
    (hd : dst = .rax ∨ dst = .rcx) (l : listed dsr j [ld dst base d len] = true)
    (safe : SafeAcc e (Allowed e m a) [⟨false, w.regs.get base + d, 8⟩]) :
    ∃ tr s1, SPiece e m a w s1 tr 1 ∧ PS e m a wr X (j + len) s1 ∧
      s1.regs.get dst = w.mem.readSize .q (w.regs.get base + d) ∧ s1.mem = w.mem ∧ (∀ g, g ≠ dst → s1.regs.get g = w.regs.get g) ∧
      tr.map Prod.snd = [ld dst base d len] := by
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) j (ld dst base d len) l w
    hu.rip hu.live (h.ps_text hu) (by simp [ld, Crypto.X86_64.isReturn]) (by simp [ld, isCall])
    (by rw [ld, accessOf_load]; exact safe)
    (by rw [hu.rsp]; exact h.dsp)
  rw [show X86.step (ld dst base d len) w = _ from movLoad_step w hu.live dst base d len] at p
  have ne : ∀ g, g ≠ dst → ({w with regs := w.regs.set dst (w.mem.readSize .q (w.regs.get base + d)), rip := w.rip + BitVec.ofNat 64 len} : Cpu).regs.get g = w.regs.get g := fun g hg => by
    show (w.regs.set dst _).get g = _; rw [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have n (g : GPR) (h1 : g ≠ .rax) (h2 : g ≠ .rcx) : g ≠ dst := by rcases hd with rfl | rfl <;> assumption
  refine ⟨_, _, p, ⟨hu.live, hu.df, ?_, ?_, ?_, ?_, ?_, ?_, hu.mm, hu.fin, ?_, ?_⟩, ?_⟩
  · show w.rip + _ = _; rw [hu.rip, pcOf_next]
  · rw [ne _ (n _ (by decide) (by decide))]; exact hu.rsp
  · rw [ne _ (n _ (by decide) (by decide))]; exact hu.rbx
  · rw [ne _ (n _ (by decide) (by decide))]; exact hu.r12
  · rw [ne _ (n _ (by decide) (by decide))]; exact hu.r14
  · rw [ne _ (n _ (by decide) (by decide))]; exact hu.r15
  · rw [ne _ (n _ (by decide) (by decide))]; exact hu.r13
  · rw [ne _ (n _ (by decide) (by decide))]; exact hu.rbp
  · exact ⟨by show (w.regs.set dst _).get dst = _; rw [Regs.get_set_same], rfl, ne, rfl⟩

end Setup

end Ssz.X86_64.ssz_deserialize
