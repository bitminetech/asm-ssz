import SszProofs.X86_64.ssz_child_level.CallEntry

/-! The admissible entry of `ssz_value_level` after the `call` at offset 0x11c: its 8-byte
stack region is the caller's `[R - 96, R - 88)`, inside the caller's stack region. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem cenv_rsp (s : Cpu) (c : AtCall e m a s) :
    (cenv e s).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
  show (X86.step callI s).regs.get .rsp = _
  rw [h.call_step_eq s c]; simp

theorem cstack_iff (s : Cpu) (c : AtCall e m a s) (p : Address) :
    stack (cenv e s) p ↔ (e.cpu.regs.get .rsp).toNat - 96 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88 := by
  have r := h.room
  have low : stackLow (cenv e s) = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
    unfold stackLow; rw [h.cenv_rsp s c, show (cenv e s).bound = 8 from rfl]; exact BitVec.add_sub_cancel _ _
  unfold stack
  rw [show (cenv e s).bound = 8 from rfl, delta_toNat, low, toNat_ofNat_lt (by omega)]
  have := p.isLt
  omega

theorem cstack_sub (s : Cpu) (c : AtCall e m a s) (p : Address) (hp : stack (cenv e s) p) : stack e p := by
  rw [h.cstack_iff s c] at hp; rw [h.stack_iff]; omega

theorem nodeAddr_fit (hg : childGap (D m a) (L m a) (idx m a) = false) : (D m a).nodeAddr (cs m a).1 + 72 ≤ a.desc + (D m a).size := by
  obtain ⟨⟨i, hi, he⟩, _⟩ := ChildShape.child_isNodeAddr_any m a.desc a.node a.slot (L m a) (idx m a) h.hv h.hL h.hmode h.hk hg
  have := (h.nodeAddr_in i hi).2
  show (descriptorAt m a.desc).nodeAddr (ChildSlot.childSlot (descriptorAt m a.desc) m (L m a) (idx m a)).1 + 72 ≤
    a.desc + (descriptorAt m a.desc).size
  rw [he]; exact this

theorem call_admissible (s : Cpu) (c : AtCall e m a s) :
    ssz_value_level.machine.admissible (cenv e s) (fun p => (X86.step callI s).mem.read p) (cargs e m a) := by
  have r := h.room
  have st := h.call_step_eq s c
  obtain ⟨-, -, incl, -⟩ := h.call_frame s c
  have lay := h.layout
  have nf := h.nodeAddr_fit c.gap
  have cf := h.childFits
  have xf := h.ctxFits
  have code_same : ∀ p, code e.link p → (X86.step callI s).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    have nw : ¬walkBytes a.level p := fun w => h.adm.dataApart p (Or.inr w) hc
    rw [st]
    show (s.mem.writeSize .q _ _).read p = _
    rw [store_nat_outside _ _ (by omega) _ _ (by have := (h.stack_iff p).not.mp ns; omega), c.keep p ns nw]
  have slot_stack : ∀ p, Within ((e.cpu.regs.get .rsp).toNat - 88) 32 p → stack e p := by
    intro p hp; rw [h.stack_iff]; unfold Within at hp; omega
  refine ⟨{
    valid := h.adm.valid
    loaded := loaded_frame h.adm.loaded code_same
    live := by show (X86.step callI s).ms = none; rw [st]; exact c.live
    pc := by show (X86.step callI s).rip = _; rw [st]; rfl
    memory := fun _ => rfl
    argCount := by simp [ssz_value_level.args]
    argFit := ?fit
    argValues := ?vals
    direction := by show (X86.step callI s).flags.df = false; rw [st]; exact c.df
    aligned := by rw [h.cenv_rsp s c, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
    stackFits := by rw [h.cenv_rsp s c, toNat_ofNat_lt (by omega), show (cenv e s).bound = 8 from rfl]; omega
    returnCanonical := by
      show canonical ((X86.step callI s).mem.readSize .q ((X86.step callI s).regs.get .rsp)) = true
      rw [st]; simp only [Regs.get_set_same]; rw [load_store]; exact pc_canonical e.link h.adm.valid _ (by decide)
    stackApart := ?sa
    dataApart := ?da
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstack_sub s c p hp)
    readPerm := ?rp
    writePerm := fun p hp => h.adm.writePerm p (Or.inl hp) }, rfl⟩
  case fit =>
    intro x hx
    have hx' : x = a.ctx ∨ x = (D m a).nodeAddr (cs m a).1 ∨ x = (e.cpu.regs.get .rsp).toNat - 88 ∨ x = a.child := by
      simpa only [ssz_value_level.args, cargs, Frame.calleeArgs, List.mem_cons, List.not_mem_nil, or_false] using hx
    rcases hx' with e1 | e1 | e1 | e1 <;> rw [e1]
    · omega
    · have := lay.1; omega
    · omega
    · omega
  case vals =>
    intro i hi
    have g (q : GPR) (hq : q ≠ .rsp) : (cenv e s).cpu.regs.get q = s.regs.get q := by
      show (X86.step callI s).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
    match i, hi with
    | 0, _ => show (cenv e s).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), c.rdi]
    | 1, _ => show (cenv e s).cpu.regs.get .rsi = nv ((D m a).nodeAddr (cs m a).1); rw [g _ (by decide), c.rsi]
    | 2, _ => show (cenv e s).cpu.regs.get .rdx = nv ((e.cpu.regs.get .rsp).toNat - 88); rw [g _ (by decide), c.rdx]; rfl
    | 3, _ => show (cenv e s).cpu.regs.get .rcx = nv a.child; rw [g _ (by decide), c.rcx]
  case sa =>
    intro p hp
    have cs' := h.cstack_sub s c p hp
    have hp' := (h.cstack_iff s c p).mp hp
    refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (Or.inl wr) cs'⟩
    rcases incl p rd with r1 | r2
    · exact h.readable_not_stack r1 cs'
    · unfold Within at r2; omega
  case da =>
    intro p wr hc
    exact h.adm.dataApart p (Or.inl wr) hc
  case rp =>
    intro p rd
    rcases incl p rd with r1 | r2
    · exact h.adm.readPerm p r1
    · exact (h.adm.stackPerm p (slot_stack p r2)).1

end Setup

end Ssz.X86_64.ssz_child_level
