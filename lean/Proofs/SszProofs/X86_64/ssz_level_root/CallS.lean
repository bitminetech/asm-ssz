import SszProofs.X86_64.ssz_level_root.Head
import SszProofs.X86_64.ssz_child_level.CallEntry
import SszProofs.Reference.CallSiteLevelRoot
import SszProofs.Reference.SubtreeContract

/-! The `call` of `ssz_subtree_root` at offset 0x43: the state after the `call`, the
callee's contract memory `mc`, the call-site setup `RangeSetup` (so
`CallSite.LevelRootCall.subtreeRoot_call` gives the callee's entry), and the callee's
admissible entry at a callee stack bound `b` with `b + 112 ≤ N`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall
open Crypto.ARM64.Imported (DataAccess)

/-- The callee environment after the `call` at state `u`, with stack bound `b`. -/
def cenvS (e : Env) (u : Cpu) (b : Nat) : Env := ⟨e.link, X86.step callS u, e.authority, b⟩

/-- The callee's contract memory. -/
abbrev mcS (u : Cpu) : Bytes := fun p => (X86.step callS u).mem.read p

/-- The `Range` address. -/
abbrev rS (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 104

theorem u64_of_read (M : Mem) (A : Nat) (v : Nat) (hv : v < 2 ^ 64) (h : M.readSize .q (nv A) = nv v) :
    u64At M.read A = v := by
  have q := u64_read_local M.read M A (fun _ _ => rfl)
  rw [h] at q
  exact (ssz_child_level.nv_inj hv (ssz_child_level.u64_lt _ _) q).symm

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem workFits : a.work + workSize m a.work ≤ 2 ^ 64 := h.entry.2.2.2.2.1.2.2

theorem work_big : 72 ≤ workSize m a.work := by
  obtain ⟨⟨hv, _⟩, hL, _, _, ⟨_, hneed, _⟩, _⟩ := h.entry
  have := SubtreeContract.own_le_need m a.desc a.node hv hL.1.1
  unfold Ssz.Reference.subtreeOwnBytes at this
  have hn : workNeed (D m a) a.node ≤ workSize m a.work := hneed
  unfold D at hn
  omega

theorem outFits : a.out + 32 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.1.2

theorem ctxFits : a.ctx + 64 ≤ 2 ^ 64 := h.entry.1.2.2.1

theorem work_not_stack (p : Val) (hp : Within a.work (workSize m a.work) p) : ¬stack e p :=
  h.writable_not_stack (Or.inr (Or.inl hp))

theorem out_not_stack (p : Val) (hp : Within a.out 32 p) : ¬stack e p :=
  h.writable_not_stack (Or.inl hp)

theorem call_step_eq (u : Cpu) (c : AtS e m a u 0x43 (L m a).depth) :
    X86.step callS u = {u with regs := u.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 112)), mem := u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 112)) (pcAt e.link 0x48), rip := e.link.base + BitVec.ofNat 64 subtree_root.offset} := by
  have r := h.room; have := h.big
  have tgt := callS_target e.link
  have st := call_step u c.live 0x88 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : u.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 104 (by omega), ← h.rsp_sub 112 (by omega)]; bv_omega
  rw [callS, st, r8, c.rip, tgt, pcOf_next]

/-- The call memory equals the memory at the `call` off `[R - 112, R - 104)`. -/
theorem mc_eq (u : Cpu) (c : AtS e m a u 0x43 (L m a).depth) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨ (e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat) :
    mcS u p = u.mem.read p := by
  have r := h.room; have := h.big
  show (X86.step callS u).mem.read p = _
  rw [h.call_step_eq u c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

/-- Off the stack the call memory is the entry memory. -/
theorem mc_off (u : Cpu) (c : AtS e m a u 0x43 (L m a).depth) (p : Val) (ns : ¬stack e p) : mcS u p = m p := by
  have r := h.room; have := h.big
  have hp := (h.stack_iff p).not.mp ns
  rw [h.mc_eq u c p (by omega), c.keep p ns, h.adm.memory]

theorem range_setup (u : Cpu) (c : AtS e m a u 0x43 (L m a).depth) : RangeSetup m (mcS u) a (rS e) := by
  unfold rS
  have r := h.room; have := h.big
  have al := h.aligned
  have wf := h.workFits
  have wb := h.work_big
  have of := h.outFits
  refine ⟨fun p hp => h.mc_off u c p (h.readable_not_stack hp), ?_, by omega, by unfold Fits; omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hw : Within a.work (workSize m a.work) (addr (a.work + i)) := by
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    exact h.mc_off u c _ (h.work_not_stack _ hw)
  · exact h.apart_frame (by omega) (by omega) wf h.work_not_stack (by omega) (by omega)
  · exact h.apart_frame (by omega) (by omega) of h.out_not_stack (by omega) (by omega)
  · refine ⟨by decide, ?_⟩
    have e1 : u64At (mcS u) ((e.cpu.regs.get .rsp).toNat - 104) = u64At u.mem.read ((e.cpu.regs.get .rsp).toNat - 104) :=
      ssz_child_level.u64_congr _ _ _ (fun i hi => by
        show (X86.step callS u).mem.read _ = _
        rw [h.call_step_eq u c]; exact store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by omega)]; omega))
    rw [e1]
    exact u64_of_read _ _ 0 (by decide) (by rw [show nv ((e.cpu.regs.get .rsp).toNat - 104) = SP e from rfl, c.lo]; rfl)
  · refine ⟨ssz_child_level.u64_lt _ _, ?_⟩
    have e1 : u64At (mcS u) ((e.cpu.regs.get .rsp).toNat - 104 + 8) = u64At u.mem.read ((e.cpu.regs.get .rsp).toNat - 104 + 8) :=
      ssz_child_level.u64_congr _ _ _ (fun i hi => by
        show (X86.step callS u).mem.read _ = _
        rw [h.call_step_eq u c]; exact store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by omega)]; omega))
    rw [e1]
    exact u64_of_read _ _ _ (ssz_child_level.u64_lt _ _)
      (by rw [show (e.cpu.regs.get .rsp).toNat - 104 + 8 = (e.cpu.regs.get .rsp).toNat - 96 by omega, c.depth])

end Setup

end Ssz.X86_64.ssz_level_root
