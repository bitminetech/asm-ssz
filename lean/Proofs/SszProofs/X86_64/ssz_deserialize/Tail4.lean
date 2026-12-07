import SszProofs.X86_64.ssz_deserialize.Tail3
import SszProofs.X86_64.ssz_deserialize.SizeCheck
import SszProofs.X86_64.ssz_deserialize.Leave

namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsr testRR jcc32 l_zero_r size_r)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv ld zeroD)

theorem l_test173 : listed dsr 0x173 [testRR .rax] = true ∧ listed dsr 0x176 [jcc32 .ne 0x145] = true := by
  decide +kernel

def errInstr : List Instr := [testRR .rax, jcc32 .ne 0x145]
def okInstr : List Instr := [zeroD] ++ errInstr

/-- The first pass either returns its refusal or reaches the capacity check with the measured size. -/
structure DExit (e : Env) (m : Bytes) (a : Args) (X : Address → Prop) (g : Cpu) (status sz : Nat) : Prop where
  mm : Mm e m a 0 X g.mem
  rax : g.regs.get .rax = nv status
  bad : status ≠ 0 → Exit e 0x2c1 g
  good : status = 0 → ZS e m a X sz 0x17c (g.regs.get .rdi) g

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {X : Address → Prop}

theorem ps_of_eq {wr : Nat} {j j' : Nat} {w g : Cpu} (hu : PS e m a wr X j w) (hl : g.ms = none) (hm : g.mem = w.mem)
    (hr : g.regs = w.regs) (hd : g.flags.df = w.flags.df) (hrip : g.rip = pcOf dsr e.link j') : PS e m a wr X j' g :=
  ⟨hl, by rw [hd]; exact hu.df, hrip, by rw [hr]; exact hu.rsp, by rw [hr]; exact hu.rbx, by rw [hr]; exact hu.r12,
    by rw [hr]; exact hu.r14, by rw [hr]; exact hu.r15, by rw [hm]; exact hu.mm, by rw [hm]; exact hu.fin,
    by rw [hr]; exact hu.r13, by rw [hr]; exact hu.rbp⟩

theorem err_exit {w : Cpu} {code : Nat} (hu : ErrSt dsr e m a 0 X 0x173 code w)
    (hc0 : code ≠ 0) (hc : code < 2 ^ 64) :
    ∃ tr g, SPiece e m a w g tr 2 ∧ DExit e m a X g code 0 ∧ tr.map Prod.snd = errInstr := by
  obtain ⟨tr, g, p, gl, gm, gr, gd, _, jump, obs⟩ :=
    testjneLen (m := m) (a := a) (by simp [routines]) h.adm.valid 0x173 0x145 6 0x2c1
      (by rw [size_r]; decide) l_test173.1 l_test173.2 (by decide) hu.live (h.mm_text hu.mm) hu.rip
      (by rw [hu.rsp]; exact h.dsp)
  have hn : w.regs.get .rax ≠ 0 := by rw [hu.rax]; exact fun h0 => hc0 ((nv_eq_zero code hc).mp h0)
  have mm : Mm e m a 0 X g.mem := by rw [gm]; exact hu.mm
  exact ⟨tr, g, p, ⟨mm, by rw [gr]; exact hu.rax,
    fun _ => ⟨gl, h.mm_text mm, by rw [gd]; exact hu.df, jump hn, by rw [gr]; exact hu.rsp, mm.saved⟩,
    fun h0 => False.elim (hc0 h0)⟩, obs⟩

theorem ok_exit {w : Cpu} (hu : PS e m a 0 X 0x171 w) (sz : Nat)
    (size : w.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) = nv sz) :
    ∃ tr g, SPiece e m a w g tr 3 ∧ DExit e m a X g 0 sz ∧ tr.map Prod.snd = okInstr := by
  have lzero : listed dsr 0x171 [zeroD] = true := by decide +kernel
  obtain ⟨tr₁, u, p₁, q, status, um, _, i₁⟩ := h.ps_zero hu lzero
  have ax : u.regs.get .rax = 0 := status.trans (by decide)
  obtain ⟨tr₂, g, p₂, gl, gm, gr, gd, next, _, i₂⟩ :=
    testjneLen (m := m) (a := a) (by simp [routines]) h.adm.valid 0x173 0x145 6 0x2c1
      (by rw [size_r]; decide) l_test173.1 l_test173.2 (by decide) q.live (h.mm_text q.mm) q.rip
      (by rw [q.rsp]; exact h.dsp)
  have rax : g.regs.get .rax = 0 := by rw [gr]; exact ax
  have mm : Mm e m a 0 X g.mem := by rw [gm]; exact q.mm
  refine ⟨_, g, p₁.append p₂, ⟨mm, rax, fun h0 => False.elim (h0 rfl), fun _ => ?_⟩, ?_⟩
  · refine ⟨gl, by rw [gd]; exact q.df, next ax, by rw [gr]; exact q.rsp, by rw [gr]; exact q.rbx,
      by rw [gr]; exact q.r12, by rw [gr]; exact q.r13, by rw [gr]; exact q.r14, by rw [gr]; exact q.rbp,
      rfl, mm, ?_⟩
    rw [gm, um, show SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) from rfl, ofNat_add_lit]
    exact size
  · rw [List.map_append, i₁, i₂]
    rfl

end Setup
end Ssz.X86_64.ssz_deserialize
