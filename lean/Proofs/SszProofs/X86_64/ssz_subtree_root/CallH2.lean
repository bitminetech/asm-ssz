import SszProofs.X86_64.ssz_subtree_root.CallH

/-! The generic `call` of `ssz_hash_pair` of the subtree loops (see `CallH.lean`). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The callee environment of a call at state `u` with instruction `ci`. -/
def cenvC (e : Env) (ci : Instr) (u : Cpu) (b : Nat) : Env := ⟨e.link, X86.step ci u, e.authority, b⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- A `call` of `ssz_subtree_root` from a state with RSP = SP. -/
theorem call_eq (j : Nat) (d : Val) (dest : Val) (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = dest)
    (cn : canonical dest = true) (u : Cpu) (live : u.ms = none) (pc : u.rip = pcAt e.link j)
    (sp : u.regs.get .rsp = SP e) :
    X86.step (call d) u = {u with regs := u.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 128)), mem := u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 128)) (pcAt e.link (j + 5)), rip := dest} := by
  have r := h.room; have := h.big
  have stp := call_step u live d 5 (by rw [pc, tgt]; exact cn)
  have r8 : u.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
    rw [sp]; unfold SP; rw [← h.rsp_sub 120 (by omega), ← h.rsp_sub 128 (by omega)]; bv_omega
  rw [call, stp, r8, pc, tgt, pcOf_next]

theorem cenvC_rsp (ci : Instr) (u : Cpu) (b : Nat)
    (hst : (X86.step ci u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128)) :
    (cenvC e ci u b).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128) := hst

theorem cstackC_iff (ci : Instr) (u : Cpu) (b : Nat) (hb : b + 128 ≤ N)
    (hst : (X86.step ci u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128)) (p : Address) :
    stack (cenvC e ci u b) p ↔ (e.cpu.regs.get .rsp).toNat - 120 - b ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 120 := by
  have r := h.room; have := h.big
  have hr : ((cenvC e ci u b).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 128 := by
    rw [h.cenvC_rsp ci u b hst, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvC e ci u b) (by rw [hr]; show b ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvC e ci u b).bound = b from rfl]
  constructor <;> intro q <;> omega

theorem cstackC_sub (ci : Instr) (u : Cpu) (b : Nat) (hb : b + 128 ≤ N)
    (hst : (X86.step ci u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128)) (p : Address)
    (hp : stack (cenvC e ci u b) p) : stack e p := by
  have := h.room
  rw [h.cstackC_iff ci u b hb hst] at hp; rw [h.stack_iff]; omega

/-- The bytes of a node are not stack bytes. -/
theorem node_not_stack {M : Bytes} (hs : HashSetup m M a) {p : Nat} (hp : Node m a p) (i : Nat) (hi : i < 32) :
    ¬stack e (addr (p + i)) := by
  obtain ⟨⟨_, pf⟩, _, q⟩ := node_facts h.entry hs hp
  unfold Fits at pf
  have w : Within p 32 (addr (p + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  rcases q _ w with r | r
  · exact h.readable_not_stack r
  · exact h.writable_not_stack r

/-- The level bytes and the leaf work's size field are not in `h` and not in the `sha` input. -/
theorem level_apart (p : Val) (hp : Within a.level 96 p) : ¬Within (hN m a) 32 p ∧ ¬shaInput m a.ctx p := by
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wl : Apart a.work (workSize m a.work) a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.1
  have lS : ApartFromShared m a.ctx a.desc a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, l3, _⟩ := lS
  unfold Apart levelSize at wl l3
  unfold Within at hp
  exact ⟨fun w => by unfold Within at w; omega, fun w => by unfold shaInput Within at w; omega⟩

theorem lw_apart (p : Val) (hp : Within (lw m a) 8 p) : ¬Within (hN m a) 32 p ∧ ¬shaInput m a.ctx p := by
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wS : ApartFromShared m a.ctx a.desc a.work (workSize m a.work) := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, w3, _⟩ := wS
  unfold Apart at w3
  unfold Within at hp
  exact ⟨fun w => by unfold Within at w; omega, fun w => by unfold shaInput Within at w; omega⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
