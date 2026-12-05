import SszProofs.X86_64.ssz_decode_value.PathD0
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps

/-! Group (d), label 30 (offsets 381 to 435) on x86-64.

- `Core.same`, `CurAt.same`: the facts of a label survive a step that keeps the memory and the
  registers they name.
- `Setup.d_head`: 381 `mov 0x40(%rsp), %rcx` (the kind), 386 `cmp $9, %rcx`; then
  `Setup.d_other` (kind not a container: 390 `jne 486`, to label 31) or `Setup.d_cont`
  (container: fall to 392).
- `Setup.d_setup`: 392 to 435, the child slot `(c, c, nested, scope)` at `SP` (`c` the
  cursor's `next`, kept in the local 0x48) and the four arguments: `CallAt` at 436 for the
  `contPart` child. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Ssz.X86_64.ssz_get_generalized_index (ne_sub e_sub)
open Crypto.ARM64.Imported (DataAccess)

theorem kind_lt (m : Bytes) (a : Args) : (nd m a).kind < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem Core.same {e : Env} {m : Bytes} {a : Args} {u v : Cpu} (c : Core e m a u) (hm : v.mem = u.mem)
    (live : v.ms = none) (df : v.flags.df = false) (rsp : v.regs.get .rsp = u.regs.get .rsp)
    (r13 : v.regs.get .r13 = u.regs.get .r13) (rbx : v.regs.get .rbx = u.regs.get .rbx)
    (r12 : v.regs.get .r12 = u.regs.get .r12) : Core e m a v := by
  obtain ⟨⟨_, text, _, crsp, cr13, sv, p0, n0⟩, crbx, cr12, sp, sf, sk⟩ := c
  exact ⟨⟨live, by rw [hm]; exact text, df, by rw [rsp]; exact crsp, by rw [r13]; exact cr13,
    by rw [hm]; exact sv, by rw [hm]; exact p0, by rw [hm]; exact n0⟩, by rw [rbx]; exact crbx,
    by rw [r12]; exact cr12, by rw [hm]; exact sp, by rw [hm]; exact sf, by rw [hm]; exact sk⟩

theorem CurAt.same {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {st : DState} (c : CurAt e m a u st)
    (hm : v.mem = u.mem) : CurAt e m a v st :=
  ⟨by rw [hm]; exact c.pos, by rw [hm]; exact c.next, fun hw => by rw [hm]; exact c.stores hw,
    fun p ns nc hs => by rw [hm]; exact c.keep p ns nc hs, c.inR⟩

theorem piece_access_append {e : Env} {m : Bytes} {a : Args} {u v w : Cpu}
    {ts xs : List (Val × Instr)} {b c : List DataAccess} {n k : Nat}
    (P : DPiece e m a u v ts n) (Q : DPiece e m a v w xs k)
    (bp : accessList (observe u (ts.map Prod.snd)) = b) (cp : accessList (observe v (xs.map Prod.snd)) = c) :
    accessList (observe u ((ts ++ xs).map Prod.snd)) = b ++ c := by
  rw [List.map_append, observe_append, Run.final P.run, accessList_append, bp, cp]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- 381 and 386: the kind loaded into RCX and compared with `Container`. -/
theorem d_head_observed {u : Cpu} (hc : Core e m a u) (pc : u.rip = pcOf dv e.link 387) :
    ∃ tr s, DPiece e m a u s tr 2 ∧ s.ms = none ∧ s.rip = pcOf dv e.link 396 ∧ s.mem = u.mem ∧
      (∀ g, g ≠ .rcx → s.regs.get g = u.regs.get g) ∧ s.regs.get .rcx = nv (nd m a).kind ∧
      Cc.ne.eval s.flags = !decide (nv (nd m a).kind = (9 : Val)) ∧
      tr.map Prod.snd = [i387, i392] ∧
      accessList (observe u (tr.map Prod.snd)) = [⟨false, SP e + 0x40, 8⟩] := by
  have ds := h.dsp
  obtain ⟨⟨live, text, _, rsp, _, _, _, _⟩, _, _, _, _, kind⟩ := hc
  -- 381: rcx := [SP + 0x40]
  have st1 := movLoad_step u live .rcx .rsp 0x40#64 5
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 387 i387 i387_l u pc
    live text rfl rfl (by
      rw [show accessOf i387 u = _ from accessOf_load u 5 .rcx .rsp 0x40#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [rsp]; exact h.stack_local 0x40 (by omega) j hj)
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i387 u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have r1 : s1.rip = pcOf dv e.link 392 := by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = u.mem := by rw [st1]
  have x1 : s1.regs.get .rcx = nv (nd m a).kind := by rw [st1]; simp only [Regs.get_set_same, rsp]; exact kind
  have g1 : ∀ g, g ≠ .rcx → s1.regs.get g = u.regs.get g := by
    intro g hg; rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 _ (by decide)]; exact rsp
  -- 386: cmp $9, rcx
  have st2 := cmpRegImm_step s1 l1 .rcx 0x9#64 4
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 392 i392 i392_l s1 r1
    l1 (by rw [m1]; exact text) rfl rfl (by
      rw [show accessOf i392 s1 = _ from accessOf_binRegImm s1 4 .cmp .q .rcx 0x9#64]; exact safeAcc_nil _ _)
    (by rw [sp1]; exact ds)
  generalize hs2 : X86.step i392 s1 = s2 at p2 st2
  refine ⟨_, s2, p1.append p2, by rw [st2]; exact l1, by rw [st2]; show s1.rip + _ = _; rw [r1, pcOf_next],
    by rw [st2]; exact m1, fun g hg => by rw [st2]; exact g1 g hg, by rw [st2]; exact x1, ?_, rfl, ?_⟩
  · rw [st2]
    show Cc.ne.eval (Flags.sub .q (s1.regs.get .rcx) 0x9#64 s1.flags) = _
    rw [ne_sub, x1]
    rfl
  · change accessList (observe u [i387, i392]) = _
    have load : accessOf i387 u = [⟨false, SP e + 0x40, 8⟩] := by
      rw [show accessOf i387 u = _ from accessOf_load u 5 .rcx .rsp 0x40#64, rsp]
      rfl
    have compare : accessOf i392 (X86.step i387 u) = [] :=
      accessOf_binRegImm _ 4 .cmp .q .rcx 0x9#64
    simp [accessList, observe, load, compare] <;> rfl

theorem d_head {u : Cpu} (hc : Core e m a u) (pc : u.rip = pcOf dv e.link 387) :
    ∃ tr s, DPiece e m a u s tr 2 ∧ s.ms = none ∧ s.rip = pcOf dv e.link 396 ∧ s.mem = u.mem ∧
      (∀ g, g ≠ .rcx → s.regs.get g = u.regs.get g) ∧ s.regs.get .rcx = nv (nd m a).kind ∧
      Cc.ne.eval s.flags = !decide (nv (nd m a).kind = (9 : Val)) := by
  obtain ⟨tr, s, P, live, rip, mem, regs, kind, branch, _, _⟩ := h.d_head_observed hc pc
  exact ⟨tr, s, P, live, rip, mem, regs, kind, branch⟩

end Setup

end Ssz.X86_64.ssz_decode_value
