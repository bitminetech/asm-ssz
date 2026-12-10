import SszProofs.X86_64.ssz_build_proof.SubMod
import SszProofs.X86_64.ssz_level_root.CallSRun
import SszProofs.X86_64.ssz_build_proof.SubSteps

/-! A `call` of `ssz_subtree_root` in pass 1 (offsets 468 and 703;
`BuildProofCall.subtreeRoot_call`, the range at `SP + 32`, the node `k` of the branch as
`out`): the callee environment (return slot `[R − 208, R − 200)`, bound
`bSub ≤ 5584`), the call as a piece, and the in-level state after it with the node
written (`call_sub`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf stArgs RangeOut LevelState)

/-- The range address `R − 200 + 32` (`SP + 32`). -/
abbrev rgN (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 200 + 32

/-- The callee environment of a subtree call `ci` from `w` with bound `b`. -/
def cenvS (e : Env) (ci : Instr) (w : Cpu) (b : Nat) : Env := ⟨e.link, X86.step ci w, e.authority, b⟩

/-- The callee's contract memory. -/
abbrev mcS (ci : Instr) (w : Cpu) : Bytes := fun p => (X86.step ci w).mem.read p

/-- The subtree root the call writes into node `k`. -/
abbrev sibRoot (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) (lo dp : Nat) : ByteArray :=
  subtreeRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (refL m a i s) lo dp

/-- The state at a `call` of `ssz_subtree_root` at `j` in pass 1: node `k` is next, `r14 = k + 1`. -/
structure AtS (e : Env) (m : Bytes) (a : Args) (lv w i : Nat) (s : SlotRef) (k : Nat)
    (acc : List ByteArray) (lo dp j : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link j
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  rbp : u.regs.get .rbp = nv (dOf m a)
  r15 : u.regs.get .r15 = nv (index m a)
  r12 : u.regs.get .r12 = nv lv
  r13 : u.regs.get .r13 = nv w
  r14 : u.regs.get .r14 = nv (k + 1)
  inv : Inv e m a u.mem
  pass : u.mem.readSize .q (SP e + 0x38) = nv 1
  head : u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧ u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  st : LevelState m (fun p => u.mem.read p) a lv w i s
  kLt : k < dOf m a
  len : acc.length = k
  nodes : Written m a u.mem acc
  big : 24 + 32 * dOf m a ≤ branchSize m a.branch
  rdi : u.regs.get .rdi = nv (a.scratch + 96)
  rsi : u.regs.get .rsi = nv lv
  rdx : u.regs.get .rdx = nv (rgN e)
  rcx : u.regs.get .rcx = nv w
  r8 : u.regs.get .r8 = nv (nodeAt m a k)
  loW : u.mem.readSize .q (nv (rgN e)) = nv lo
  dpW : u.mem.readSize .q (nv (rgN e + 8)) = nv dp
  lof : lo < 2 ^ 64
  dpLe : dp ≤ (refL m a i s).depth
  loAl : Ssz.Contract.L0.RangeStart (refL m a i s).depth lo dp

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

section
variable {lv w i : Nat} {s : SlotRef} {k : Nat} {acc : List ByteArray} {lo dp j : Nat} {d : Val}

theorem callS_step_eq (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 subtree_root.offset) :
    X86.step ⟨.call (.rel d), 5⟩ u = {u with regs := u.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 208)), mem := u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 208)) (pcAt e.link (j + 5)), rip := e.link.base + BitVec.ofNat 64 subtree_root.offset} := by
  have r := h.room
  have st := call_step u c.live d 5 (by rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : u.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 200 (by omega), ← h.rsp_sub 208 (by omega)]; bv_omega
  rw [st, r8, c.rip, tgt, pcOf_next]

theorem cenvS_rsp (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 subtree_root.offset) (b : Nat) :
    (cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
  show (X86.step _ u).regs.get .rsp = _
  rw [h.callS_step_eq u c tgt]; simp

theorem cstackS_iff (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 subtree_root.offset)
    (b : Nat) (hb : b ≤ 5584) (p : Address) :
    stack (cenvS e ⟨.call (.rel d), 5⟩ u b) p ↔
      (e.cpu.regs.get .rsp).toNat - 200 - b ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 200 := by
  have r := h.room
  have hr : ((cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 208 := by
    rw [h.cenvS_rsp u c tgt, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvS e ⟨.call (.rel d), 5⟩ u b) (by rw [hr]; show b ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvS e ⟨.call (.rel d), 5⟩ u b).bound = b from rfl]
  constructor <;> intro q <;> omega

theorem cstackS_sub (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 subtree_root.offset)
    (b : Nat) (hb : b ≤ 5584) (p : Address) (hp : stack (cenvS e ⟨.call (.rel d), 5⟩ u b) p) : stack e p := by
  have := h.room
  rw [h.cstackS_iff u c tgt b hb] at hp; exact h.stack_frame p (by omega) (by omega)

theorem mcS_eq (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 subtree_root.offset) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 208 ∨ (e.cpu.regs.get .rsp).toNat - 200 ≤ p.toNat) :
    mcS ⟨.call (.rel d), 5⟩ u p = u.mem.read p := by
  have r := h.room
  show (X86.step _ u).mem.read p = _
  rw [h.callS_step_eq u c tgt]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcS_off (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 subtree_root.offset) (p : Val)
    (ns : ¬stack e p) : mcS ⟨.call (.rel d), 5⟩ u p = u.mem.read p := by
  have r := h.room
  have hp := (h.stack_iff p).not.mp ns
  exact h.mcS_eq u c tgt p (by omega)

end

/-- A branch word off the node `o` is not in `SubMod`. -/
theorem sub_branch_word (hb : Big m a) (o : Nat) {M M' : Mem} (hs : SameOff (SubMod e m a o) M M') (x : Nat)
    (lx : a.branch ≤ x) (hx : x + 8 ≤ o ∨ o + 32 ≤ x) (hx2 : x + 8 ≤ a.branch + branchSize m a.branch) :
    M'.readSize .q (nv x) = M.readSize .q (nv x) := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _⟩ := h.entry
  unfold Fits at bF
  refine hs.word _ (fun j hj q => ?_)
  rw [← BitVec.ofNat_add] at q
  rcases q with q | q | q
  · exact h.scrMod_branch _ (by omega) (by omega) q
  · unfold Within at q; rw [toNat_ofNat_lt (by omega)] at q; omega
  · unfold Apart at apBS; unfold Within at q; rw [toNat_ofNat_lt (by omega)] at q; omega

/-- The nodes written before node `k` are kept across `SubMod` of node `k`. -/
theorem sub_written (hb : Big m a) {k : Nat} {M M' : Mem} (hk : k < dOf m a)
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch) (hs : SameOff (SubMod e m a (nodeAt m a k)) M M')
    {acc : List ByteArray} (hl : acc.length = k) (hw : Written m a M acc) (x : ByteArray)
    (hx : rootAt (fun p => M'.read p) (nodeAt m a k) = x) : Written m a M' (acc ++ [x]) := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _⟩ := h.entry
  unfold Fits at bF
  intro t ht
  simp only [List.length_append, List.length_cons, List.length_nil] at ht
  by_cases q : t < acc.length
  · rw [List.getElem_append_left q, ← hw t q]
    apply Frame.rootAt_same
    intro j hj
    have hn : nodeAt m a t = a.branch + 24 + 32 * (dOf m a - 1 - t) := rfl
    have hn' : nodeAt m a k = a.branch + 24 + 32 * (dOf m a - 1 - k) := rfl
    refine hs _ (fun c => ?_)
    rcases c with c | c | c
    · exact h.scrMod_branch _ (by omega) (by omega) c
    · unfold Within at c; rw [toNat_ofNat_lt (by omega)] at c; omega
    · unfold Apart at apBS; unfold Within at c; rw [toNat_ofNat_lt (by omega)] at c; omega
  · have : t = acc.length := by omega
    subst this
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rw [hl]; exact hx

end Setup

end Ssz.X86_64.ssz_build_proof
