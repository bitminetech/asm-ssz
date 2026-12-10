import SszProofs.X86_64.ssz_build_proof.CallSRun
import SszProofs.Reference.CallSiteBuildProof5

/-! The call of `ssz_progressive_root` (offsets 487 and 1132): as `CallS`, with the callee `ssz_progressive_root`
(stack bound `bProg ≤ 5584`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf stArgs prArgs RangeOut LevelState)

/-- The spine root the call writes into node `k`. -/
abbrev spineRoot (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) (lo dp : Nat) : ByteArray :=
  proofSpineRoot (descriptorAt m a.type) m (refL m a i s) lo dp

/-- The state at a `call` of `ssz_progressive_root`: an `AtS` on a level of depth 64 with a spine range. -/
structure AtP (e : Env) (m : Bytes) (a : Args) (lv w i : Nat) (s : SlotRef) (k : Nat)
    (acc : List ByteArray) (lo dp j : Nat) (u : Cpu) : Prop where
  at_ : AtS e m a lv w i s k acc lo dp j u
  hd : (refL m a i s).depth = depthSpine
  sp : Ssz.Contract.L0.SpineStart lo dp

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

section
variable {lv w i : Nat} {s : SlotRef} {k : Nat} {acc : List ByteArray} {lo dp j : Nat} {d : Val}

theorem callP_step_eq (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 progressive_root.offset) :
    X86.step ⟨.call (.rel d), 5⟩ u = {u with regs := u.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 208)), mem := u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 208)) (pcAt e.link (j + 5)), rip := e.link.base + BitVec.ofNat 64 progressive_root.offset} := by
  have r := h.room
  have st := call_step u c.live d 5 (by rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : u.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 200 (by omega), ← h.rsp_sub 208 (by omega)]; bv_omega
  rw [st, r8, c.rip, tgt, pcOf_next]

theorem cenvP_rsp (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 progressive_root.offset) (b : Nat) :
    (cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
  show (X86.step _ u).regs.get .rsp = _
  rw [h.callP_step_eq u c tgt]; simp

theorem cstackP_iff (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 progressive_root.offset)
    (b : Nat) (hb : b ≤ 5584) (p : Address) :
    stack (cenvS e ⟨.call (.rel d), 5⟩ u b) p ↔
      (e.cpu.regs.get .rsp).toNat - 200 - b ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 200 := by
  have r := h.room
  have hr : ((cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 208 := by
    rw [h.cenvP_rsp u c tgt, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvS e ⟨.call (.rel d), 5⟩ u b) (by rw [hr]; show b ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvS e ⟨.call (.rel d), 5⟩ u b).bound = b from rfl]
  constructor <;> intro q <;> omega

theorem cstackP_sub (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 progressive_root.offset)
    (b : Nat) (hb : b ≤ 5584) (p : Address) (hp : stack (cenvS e ⟨.call (.rel d), 5⟩ u b) p) : stack e p := by
  have := h.room
  rw [h.cstackP_iff u c tgt b hb] at hp; exact h.stack_frame p (by omega) (by omega)

theorem mcP_eq (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 progressive_root.offset) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 208 ∨ (e.cpu.regs.get .rsp).toNat - 200 ≤ p.toNat) :
    mcS ⟨.call (.rel d), 5⟩ u p = u.mem.read p := by
  have r := h.room
  show (X86.step _ u).mem.read p = _
  rw [h.callP_step_eq u c tgt]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcP_off (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 progressive_root.offset) (p : Val)
    (ns : ¬stack e p) : mcS ⟨.call (.rel d), 5⟩ u p = u.mem.read p := by
  have r := h.room
  have hp := (h.stack_iff p).not.mp ns
  exact h.mcP_eq u c tgt p (by omega)

end

end Setup

end Ssz.X86_64.ssz_build_proof
