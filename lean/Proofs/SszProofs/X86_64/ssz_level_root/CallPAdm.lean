import SszProofs.X86_64.ssz_level_root.CallP

/-! The admissible entry of `ssz_progressive_root` after the `call` at offset 0x53, at a callee
stack bound `b` with `b + 112 ≤ N`: its stack region `[R - 104 - b, R - 104)` lies in the
caller's region below the `Range`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem cenvP_rsp (u : Cpu) (c : AtS e m a u 0x53 0) (b : Nat) :
    (cenvP e u b).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
  show (X86.step callP u).regs.get .rsp = _
  rw [h.callP_step_eq u c]; simp

theorem cstackP_iff (u : Cpu) (c : AtS e m a u 0x53 0) (b : Nat) (hb : b + 112 ≤ N) (p : Address) :
    stack (cenvP e u b) p ↔ (e.cpu.regs.get .rsp).toNat - 104 - b ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 104 := by
  have r := h.room; have := h.big
  have hr : ((cenvP e u b).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 112 := by
    rw [h.cenvP_rsp u c b, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvP e u b) (by rw [hr]; show b ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvP e u b).bound = b from rfl]
  constructor <;> intro q <;> omega

theorem cstackP_sub (u : Cpu) (c : AtS e m a u 0x53 0) (b : Nat) (hb : b + 112 ≤ N) (p : Address)
    (hp : stack (cenvP e u b) p) : stack e p := by
  have := h.room
  rw [h.cstackP_iff u c b hb] at hp; rw [h.stack_iff]; omega

theorem callP_admissible (u : Cpu) (c : AtS e m a u 0x53 0) (b : Nat) (hb : b + 112 ≤ N)
    (incl : ∀ p, Ssz.Contract.ProgressiveRoot.readable (mcP u) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e)) p → readable m a p ∨ Within (rP e) 16 p)
    (inclW : ∀ p, Ssz.Contract.ProgressiveRoot.writable (mcP u) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e)) p → writable m a p) :
    Admissible progressive_root (Prog.args (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e))) (Ssz.Contract.ProgressiveRoot.readable (mcP u) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e)))
      (Ssz.Contract.ProgressiveRoot.writable (mcP u) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e))) (cenvP e u b) (mcP u) := by
  have r := h.room
  have := h.big
  have st := h.callP_step_eq u c
  have code_same : ∀ p, code e.link p → (X86.step callP u).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    exact h.mcP_eq u c p (by have := (h.stack_iff p).not.mp ns; omega) |>.trans (c.keep p ns)
  have range_stack : ∀ p, Within (rP e) 16 p → stack e p := by
    intro p hp; unfold Within rP at hp; exact h.stack_frame p (by omega) (by omega)
  have range_not : ∀ p, Within (rP e) 16 p → ¬stack (cenvP e u b) p := by
    intro p hp hs; rw [h.cstackP_iff u c b hb] at hs; unfold Within rP at hp; omega
  have wf := h.workFits
  have wb := h.work_big
  have of := h.outFits
  have cf := h.ctxFits
  have lf := h.levelFits
  exact {
    valid := h.adm.valid
    loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
    live := by show (X86.step callP u).ms = none; rw [st]; exact c.live
    pc := by show (X86.step callP u).rip = _; rw [st]; rfl
    memory := fun _ => rfl
    argCount := by simp [Prog.args]
    argFit := by
      intro x hx
      simp only [Prog.args, Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | omega | (unfold rP; omega)
    argValues := by
      intro i hi
      have g (q : GPR) (hq : q ≠ .rsp) : (cenvP e u b).cpu.regs.get q = u.regs.get q := by
        show (X86.step callP u).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
      match i, hi with
      | 0, _ => show (cenvP e u b).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), c.rdi]
      | 1, _ => show (cenvP e u b).cpu.regs.get .rsi = nv a.level; rw [g _ (by decide), c.rsi]
      | 2, _ => show (cenvP e u b).cpu.regs.get .rdx = nv (rP e); rw [g _ (by decide), c.rdx]; rfl
      | 3, _ => show (cenvP e u b).cpu.regs.get .rcx = nv a.work; rw [g _ (by decide), c.rcx]
      | 4, _ => show (cenvP e u b).cpu.regs.get .r8 = nv a.out; rw [g _ (by decide), c.r8]
    direction := by show (X86.step callP u).flags.df = false; rw [st]; exact c.df
    aligned := by rw [h.cenvP_rsp u c b, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
    stackFits := by rw [h.cenvP_rsp u c b, toNat_ofNat_lt (by omega)]; show b ≤ _ ∧ _; omega
    returnCanonical := by
      show canonical ((X86.step callP u).mem.readSize .q ((X86.step callP u).regs.get .rsp)) = true
      rw [st]; simp only [Regs.get_set_same]; rw [load_store]
      exact pcOf_canonical lr member e.link h.adm.valid _ (by rw [size_eq]; decide)
    stackApart := by
      intro p hp
      have cs' := h.cstackP_sub u c b hb p hp
      refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
      rcases incl p rd with r1 | r2
      · exact h.readable_not_stack r1 cs'
      · exact range_not p r2 hp
    dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstackP_sub u c b hb p hp)
    readPerm := by
      intro p rd
      rcases incl p rd with r1 | r2
      · exact h.adm.readPerm p r1
      · exact (h.adm.stackPerm p (range_stack p r2)).1
    writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }

end Setup

end Ssz.X86_64.ssz_level_root
