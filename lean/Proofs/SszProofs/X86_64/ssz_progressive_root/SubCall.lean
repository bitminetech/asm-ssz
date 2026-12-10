import SszProofs.X86_64.ssz_progressive_root.Conv

/-! The `call` of `ssz_subtree_root` at 0x8b of the second loop: the argument block (0x7a), the call
through `MerkleRec.call_piece` with the callee's `EqualAt` (`ProgSubOk`), and the state after it
(`AfterS`, at 0x90): the subtree root of the range `(lo, d)` in the frame slot `SP + 0x20`. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

theorem l_hash0 : listed pr 0x90 [movR .rdi .rbx] = true := by decide +kernel
theorem l_d0 : listed pr 0xa3 [ld .rcx .rsp 8 5] = true := by decide +kernel

/-- The state at the `call` of `ssz_subtree_root` (0x8b). -/
structure AtS (e : Env) (m : Bytes) (a : Args) (v : Cpu) (lo d : Nat) (acc : ByteArray) : Prop where
  ls : LS e m a v 0x8b lo d acc
  rdi : v.regs.get .rdi = nv a.ctx
  rsi : v.regs.get .rsi = nv a.level
  rdx : v.regs.get .rdx = nv (rF e)
  rcx : v.regs.get .rcx = nv a.work
  r8 : v.regs.get .r8 = nv (tF e)

/-- The state after `ssz_subtree_root` returns (0x90). -/
structure AfterS (e : Env) (m : Bytes) (a : Args) (g : Cpu) (lo d : Nat) (acc : ByteArray) : Prop where
  ls : LS e m a g 0x90 lo d acc
  t : rootAt g.mem.read (tF e) = subtreeWith (leafF m a) (cnt m a) lo d

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem sub_args {u : Cpu} {lo d : Nat} {acc : ByteArray} (c : LS e m a u 0x7a lo d acc) :
    ∃ tr v, AP e m a N u v tr 5 [] ∧ AtS e m a v lo d acc ∧ v.mem = u.mem := by
  have t0 := h.text_core c.core
  have lv := c.core.live
  obtain ⟨tr, p⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0x7a subArgB l_subArg u c.rip
    (subArg_straight u lv e.link t0) subArg_plain (by rw [subArg_access u lv]; exact safeAcc_nil _ _)
    (fun x hx => by rw [subArg_rsp u lv x hx, c.core.rsp]; exact h.dsp)
  have p := p.congr (subArg_access u lv)
  obtain ⟨l1, rip1, mem1, fl1, rdi1, rsi1, rdx1, rcx1, r81, oth⟩ := subArg_facts u lv
  have mm : (runBlock subArgB u).mem = u.mem := mem1
  refine ⟨tr, runBlock subArgB u, p, ⟨⟨c.core.congr' l1 (by rw [fl1]; exact c.core.df)
    (fun g hg => oth g (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide))
    mm, by rw [rip1, c.rip, pcOf_next], by rw [mm]; exact c.lo, by rw [mm]; exact c.d, by rw [mm]; exact c.out⟩,
    by rw [rdi1]; exact c.core.rbx, by rw [rsi1]; exact c.core.r12, ?_, by rw [rcx1]; exact c.core.r13, ?_⟩, mm⟩
  · rw [rdx1, c.core.rsp]; rfl
  · rw [r81, c.core.rsp, sp_add (e := e)]; rfl

end Setup

end Ssz.X86_64.ssz_progressive_root
