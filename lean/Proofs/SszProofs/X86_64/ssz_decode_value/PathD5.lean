import SszProofs.X86_64.ssz_decode_value.PathD4

/-! Group (d) on x86-64: after the child accepted, offsets 450 to 466.

450 `mov 0x48(%rsp), %r8` (`c`), 455 `mov $1, %r9d`, 461 `cmpq $0, 0x10(%rbx)` (`ctx.write`).
`Setup.d_pre`: 3 steps to 466 with R8 = `c`, R9 = 1 and the flags of the `ctx.write` test. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub movImmD_step cmpMI_step)
open Crypto.ARM64.Imported (DataAccess)

theorem accessOf_movImmD_r9 (s : Cpu) (len : Nat) (v : Val) :
    accessOf ⟨.mov .d (.reg .r9) (.imm v), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- 450 to 465. -/
theorem d_pre_observed {s : Cpu} {st : DState} (hc : Core e m a s) (cur : CurAt e m a s st) (pc : s.rip = pcOf dv e.link 456)
    (l48 : s.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv (next m a)) :
    ∃ tr v, DPiece e m a s v tr 3 ∧ v.ms = none ∧ v.rip = pcOf dv e.link 472 ∧ v.mem = s.mem ∧
      (∀ g, g ≠ .r8 → g ≠ .r9 → v.regs.get g = s.regs.get g) ∧ v.regs.get .r8 = nv (next m a) ∧
      v.regs.get .r9 = nv 1 ∧ Cc.e.eval v.flags = decide (nv (ctxWrite m a.ctx) = nv 0) ∧
      tr.map Prod.snd = [i456, i461, i467] ∧
      accessList (observe s (tr.map Prod.snd)) =
        [⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv a.ctx + 0x10#64, 8⟩] := by
  have ds := h.dsp
  obtain ⟨⟨live, text, _, rsp, _, _, _, _⟩, rbx, _, _, _, _⟩ := hc
  have hc64 : a.ctx + 64 ≤ 2 ^ 64 := ctxFits_of_entry h.entry
  -- 450: r8 := [SP + 0x48]
  have st1 := movLoad_step s live .r8 .rsp 0x48#64 5
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 456 i456 i456_l s pc
    live text rfl rfl (by
      rw [show accessOf i456 s = _ from accessOf_load s 5 .r8 .rsp 0x48#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [rsp]; exact h.stack_local 0x48 (by omega) j hj)
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i456 s = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have r1 : s1.rip = pcOf dv e.link 461 := by rw [st1]; show s.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = s.mem := by rw [st1]
  have g1 : ∀ g, g ≠ .r8 → s1.regs.get g = s.regs.get g := by
    intro g hg; rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x1 : s1.regs.get .r8 = nv (next m a) := by
    rw [st1]; simp only [Regs.get_set_same, rsp]; rw [h.sp_add]; exact l48
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide)]; exact rsp
  -- 455: r9d := 1
  have st2 := Ssz.X86_64.ssz_get_generalized_index.movImmD_step s1 l1 .r9 0x1#64 6
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 461 i461 i461_l s1 r1
    l1 (by rw [m1]; exact text) rfl rfl (by
      rw [show accessOf i461 s1 = _ from accessOf_movImmD_r9 s1 6 0x1#64]; exact safeAcc_nil _ _)
    (by rw [sp1]; exact ds)
  generalize hs2 : X86.step i461 s1 = s2 at p2 st2
  have l2 : s2.ms = none := by rw [st2]; exact l1
  have r2 : s2.rip = pcOf dv e.link 467 := by rw [st2]; show s1.rip + _ = _; rw [r1, pcOf_next]
  have m2 : s2.mem = s.mem := by rw [st2]; exact m1
  have g2 : ∀ g, g ≠ .r9 → s2.regs.get g = s1.regs.get g := by
    intro g hg; rw [st2]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x2 : s2.regs.get .r9 = nv 1 := by rw [st2]; simp only [Regs.get_set_same]; decide
  have sp2 : s2.regs.get .rsp = SP e := by rw [g2 .rsp (by decide)]; exact sp1
  have b2 : s2.regs.get .rbx = nv a.ctx := by rw [g2 .rbx (by decide), g1 .rbx (by decide)]; exact rbx
  -- 461: cmp $0, 0x10(%rbx)
  have st3 := Ssz.X86_64.ssz_get_generalized_index.cmpMI_step s2 l2 .rbx 0x10#64 0x0#64 5
  have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 467 i467 i467_l s2 r2
    l2 (by rw [m2]; exact text) rfl rfl (by
      rw [show accessOf i467 s2 = _ from accessOf_cmpMI .rbx 0x10#64 0x0#64 5 s2]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_rd; left; left; right; left
      simp only [b2]
      simp only at hj
      rw [show nv a.ctx + 0x10#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (a.ctx + 16 + j) by
        rw [BitVec.ofNat_add, BitVec.ofNat_add]]
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
    (by rw [sp2]; exact ds)
  generalize hs3 : X86.step i467 s2 = s3 at p3 st3
  have o1 : accessList (observe s [i456]) = [⟨false, SP e + 0x48#64, 8⟩] := by
    change accessOf i456 s ++ [] = _
    rw [show accessOf i456 s = _ from accessOf_load s 5 .r8 .rsp 0x48#64, rsp] <;> rfl
  have o2 : accessList (observe s1 [i461]) = [] := by
    change accessOf i461 s1 ++ [] = _
    rw [show accessOf i461 s1 = _ from accessOf_movImmD_r9 s1 6 0x1#64] <;> rfl
  have o3 : accessList (observe s2 [i467]) = [⟨false, nv a.ctx + 0x10#64, 8⟩] := by
    change accessOf i467 s2 ++ [] = _
    rw [show accessOf i467 s2 = _ from accessOf_cmpMI .rbx 0x10#64 0x0#64 5 s2, b2] <;> rfl
  have obs := piece_access_append (p1.append p2) p3 (piece_access_append p1 p2 o1 o2) o3
  refine ⟨_, s3, (p1.append p2).append p3, by rw [st3]; exact l2,
    by rw [st3]; show s2.rip + _ = _; rw [r2, pcOf_next], by rw [st3]; exact m2,
    fun g h8 h9 => by rw [st3]; show s2.regs.get g = _; rw [g2 g h9, g1 g h8],
    by rw [st3]; show s2.regs.get .r8 = _; rw [g2 .r8 (by decide)]; exact x1,
    by rw [st3]; exact x2, ?_, rfl, obs⟩
  rw [st3]
  show Cc.e.eval (Flags.sub .q (s2.mem.readSize .q (s2.regs.get .rbx + 0x10#64)) 0x0#64 s2.flags) = _
  rw [e_sub, b2, m2]
  have := h.ctx_write_word cur
  rw [show nv a.ctx + 0x10#64 = nv a.ctx + 0x10 from rfl, this]

theorem d_pre {s : Cpu} {st : DState} (hc : Core e m a s) (cur : CurAt e m a s st) (pc : s.rip = pcOf dv e.link 456)
    (l48 : s.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv (next m a)) :
    ∃ tr v, DPiece e m a s v tr 3 ∧ v.ms = none ∧ v.rip = pcOf dv e.link 472 ∧ v.mem = s.mem ∧
      (∀ g, g ≠ .r8 → g ≠ .r9 → v.regs.get g = s.regs.get g) ∧ v.regs.get .r8 = nv (next m a) ∧
      v.regs.get .r9 = nv 1 ∧ Cc.e.eval v.flags = decide (nv (ctxWrite m a.ctx) = nv 0) := by
  obtain ⟨tr, v, P, live, rip, mem, regs, r8, r9, flag, _, _⟩ := h.d_pre_observed hc cur pc l48
  exact ⟨tr, v, P, live, rip, mem, regs, r8, r9, flag⟩

end Setup

end Ssz.X86_64.ssz_decode_value
