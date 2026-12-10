import SszProofs.X86_64.ssz_level_root.Spine
import SszProofs.X86_64.ssz_level_root.CallS
import SszProofs.Reference.CallSiteProgressiveCalls
import SszProofs.X86_64.ssz_child_level.CallEntry
import SszProofs.Reference.CallSiteLevelRoot
import SszProofs.Reference.SubtreeContract

/-! The `call` of `ssz_progressive_root` at offset 0x53: the state after the `call`, the
callee's contract memory `mc`, the call-site setup `ProgSetup` (so
`CallSite.LevelRootCall.progressiveRoot_call` gives the callee's entry), and the callee's
admissible entry at a callee stack bound `b` with `b + 112 ≤ N`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall
open Crypto.ARM64.Imported (DataAccess)

/-- The callee environment after the `call` at state `u`, with stack bound `b`. -/
def cenvP (e : Env) (u : Cpu) (b : Nat) : Env := ⟨e.link, X86.step callP u, e.authority, b⟩

/-- The callee's contract memory. -/
abbrev mcP (u : Cpu) : Bytes := fun p => (X86.step callP u).mem.read p

/-- The `Range` address. -/
abbrev rP (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 104

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem callP_step_eq (u : Cpu) (c : AtS e m a u 0x53 0) :
    X86.step callP u = {u with regs := u.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 112)), mem := u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 112)) (pcAt e.link 0x58), rip := e.link.base + BitVec.ofNat 64 progressive_root.offset} := by
  have r := h.room; have := h.big
  have tgt := callP_target e.link
  have st := call_step u c.live 0x2c8 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : u.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 104 (by omega), ← h.rsp_sub 112 (by omega)]; bv_omega
  rw [callP, st, r8, c.rip, tgt, pcOf_next]

/-- The call memory equals the memory at the `call` off `[R - 112, R - 104)`. -/
theorem mcP_eq (u : Cpu) (c : AtS e m a u 0x53 0) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨ (e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat) :
    mcP u p = u.mem.read p := by
  have r := h.room; have := h.big
  show (X86.step callP u).mem.read p = _
  rw [h.callP_step_eq u c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

/-- Off the stack the call memory is the entry memory. -/
theorem mcP_off (u : Cpu) (c : AtS e m a u 0x53 0) (p : Val) (ns : ¬stack e p) : mcP u p = m p := by
  have r := h.room; have := h.big
  have hp := (h.stack_iff p).not.mp ns
  rw [h.mcP_eq u c p (by omega), c.keep p ns, h.adm.memory]

theorem prog_setup (u : Cpu) (c : AtS e m a u 0x53 0) : ProgSetup m (mcP u) a (rP e) := by
  unfold rP
  have r := h.room; have := h.big
  have al := h.aligned
  have wf := h.workFits
  have wb := h.work_big
  have of := h.outFits
  refine ⟨fun p hp => h.mcP_off u c p (h.readable_not_stack hp), ?_, by omega, by unfold Fits; omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hw : Within a.work (workSize m a.work) (addr (a.work + i)) := by
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    exact h.mcP_off u c _ (h.work_not_stack _ hw)
  · exact h.apart_frame (by omega) (by omega) wf h.work_not_stack (by omega) (by omega)
  · exact h.apart_frame (by omega) (by omega) of h.out_not_stack (by omega) (by omega)
  · refine ⟨by decide, ?_⟩
    have e1 : u64At (mcP u) ((e.cpu.regs.get .rsp).toNat - 104) = u64At u.mem.read ((e.cpu.regs.get .rsp).toNat - 104) :=
      ssz_child_level.u64_congr _ _ _ (fun i hi => by
        show (X86.step callP u).mem.read _ = _
        rw [h.callP_step_eq u c]; exact store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by omega)]; omega))
    rw [e1]
    exact u64_of_read _ _ 0 (by decide) (by rw [show nv ((e.cpu.regs.get .rsp).toNat - 104) = SP e from rfl, c.lo]; rfl)
  · refine ⟨by decide, ?_⟩
    have e1 : u64At (mcP u) ((e.cpu.regs.get .rsp).toNat - 104 + 8) = u64At u.mem.read ((e.cpu.regs.get .rsp).toNat - 104 + 8) :=
      ssz_child_level.u64_congr _ _ _ (fun i hi => by
        show (X86.step callP u).mem.read _ = _
        rw [h.callP_step_eq u c]; exact store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by omega)]; omega))
    rw [e1]
    exact u64_of_read _ _ 0 (by decide)
      (by rw [show (e.cpu.regs.get .rsp).toNat - 104 + 8 = (e.cpu.regs.get .rsp).toNat - 96 by omega, c.depth])

end Setup

end Ssz.X86_64.ssz_level_root
