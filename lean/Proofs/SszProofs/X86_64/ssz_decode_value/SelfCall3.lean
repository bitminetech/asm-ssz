import SszProofs.X86_64.ssz_decode_value.SelfCall2

/-! The self call of `ssz_decode_value` on x86-64, part 3: the callee's admissible entry
under the induction machine `machineW`, at the state after the `call`. The callee's stack
region is the `boundW` bytes below the caller's `SP`; its readable bytes are the caller's
or the child slot `[SP, SP + 32)`; its writable bytes (`writableW`) are the caller's. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall ChildSetup childArgs childFuel)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The code bytes at a call are the entry memory's. -/
theorem code_mem {u : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (c : CallAt e m a u J j t sc st')
    (ci : ChildIn m a j t sc st') (p : Address) (hc : code e.link p) : u.mem.read p = e.cpu.mem.read p := by
  rw [h.adm.memory p]
  have ns : ¬stack e p := fun s' => (h.adm.stackApart p s').1 hc
  apply c.cur.keep p ns
  · intro w; exact h.adm.dataApart p (Or.inl w) hc
  · intro hw hin; exact h.adm.dataApart p (pre_writable h.entry hw c.top ci p hin) hc

set_option maxHeartbeats 4000000 in
/-- The callee's admissible entry under the induction machine. -/
theorem call_adm {u : Cpu} {J j : Nat} (hJ : CallSite J) {t : SlotRef} {sc : Nat} {st' : DState}
    (c : CallAt e m a u J j t sc st') (b2 : 184 ≤ e.bound) (room : Nat)
    (hB : boundW (mcall e u J).read (childArgs m a j (rE e - 168) room) + 176 ≤ e.bound)
    (crd : ∀ p, readableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p →
      readableW m a p ∨ Within (rE e - 168) 32 p)
    (cwr : ∀ p, writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p → writableW m a p)
    (cmem : ∀ p, code e.link p → u.mem.read p = e.cpu.mem.read p)
    (hj : (D m a).nodeAddr j < 2 ^ 64) :
    machineW.admissible (cenv e u J (boundW (mcall e u J).read (childArgs m a j (rE e - 168) room)))
      (mcall e u J).read (childArgs m a j (rE e - 168) room) := by
  obtain ⟨r1, r2, r3, al⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have fr := c.core.fr
  have st := h.call_step_eq hJ fr.live c.rip fr.rsp b2
  generalize hBc : boundW (mcall e u J).read (childArgs m a j (rE e - 168) room) = Bc at hB ⊢
  have reg : ∀ g, g ≠ .rsp → (cenv e u J Bc).cpu.regs.get g = u.regs.get g := by
    intro g hg; show (X86.step (callI J) u).regs.get g = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have rspc : (cenv e u J Bc).cpu.regs.get .rsp = nv (rE e - 176) := by
    show (X86.step (callI J) u).regs.get .rsp = _; rw [st]; simp
  have memc : (cenv e u J Bc).cpu.mem = mcall e u J := by show (X86.step (callI J) u).mem = _; rw [st]
  have csub := h.cstack_sub hJ fr.live c.rip fr.rsp b2 Bc hB
  have same : ∀ p, code e.link p → (mcall e u J).read p = e.cpu.mem.read p := by
    intro p hc
    rw [h.mcall_other b2 u J p (fun s' => (h.adm.stackApart p s').1 hc), cmem p hc]
  have hc64 : a.ctx + 64 ≤ 2 ^ 64 := by obtain ⟨⟨_, _, hcf, _⟩, _⟩ := h.entry; exact hcf
  have cf := h.cursor_fits
  refine ⟨{
    valid := h.adm.valid
    loaded := by rw [memc]; exact ssz_child_level.loaded_frame h.adm.loaded same
    live := by show (X86.step (callI J) u).ms = none; rw [st]; exact fr.live
    pc := by
      show (X86.step (callI J) u).rip = e.link.base + BitVec.ofNat 64 dv.offset
      rw [st]; show pcOf dv e.link 0 = _; unfold pcOf; rw [Nat.add_zero]
    memory := by intro p; rw [memc]
    argCount := by simp [args]
    argFit := ?fit
    argValues := ?vals
    direction := by show (X86.step (callI J) u).flags.df = false; rw [st]; exact fr.df
    aligned := by rw [rspc, toNat_ofNat_lt (by omega)]; omega
    stackFits := by
      rw [rspc, toNat_ofNat_lt (by omega), show (cenv e u J Bc).bound = Bc from rfl]; omega
    returnCanonical := by
      rw [rspc, memc, mcall_ret]
      exact pc_canonical e.link h.adm.valid _ (call_facts hJ).2.2.1
    stackApart := ?sa
    dataApart := fun p w hc => h.adm.dataApart p (cwr p w) hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (csub p hp).1
    readPerm := ?rp
    writePerm := fun p hp => h.adm.writePerm p (cwr p hp) }, hBc.symm⟩
  case fit =>
    intro x hx
    simp only [args, childArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e1 | e1 | e1 | e1 <;> rw [e1] <;> omega
  case vals =>
    intro i hi
    match i, hi with
    | 0, _ => show (cenv e u J Bc).cpu.regs.get .rdi = nv a.ctx; rw [reg _ (by decide), c.rdi]
    | 1, _ => show (cenv e u J Bc).cpu.regs.get .rsi = nv ((D m a).nodeAddr j); rw [reg _ (by decide), c.rsi]
    | 2, _ => show (cenv e u J Bc).cpu.regs.get .rdx = nv (rE e - 168); rw [reg _ (by decide), c.rdx]; rfl
    | 3, _ => show (cenv e u J Bc).cpu.regs.get .rcx = nv a.cursor; rw [reg _ (by decide), c.rcx]
  case sa =>
    intro p hp
    obtain ⟨se, lt⟩ := csub p hp
    refine ⟨(h.adm.stackApart p se).1, fun rd => ?_, fun wr => h.writable_not_stack (cwr p wr) se⟩
    rcases crd p rd with r | r
    · exact (h.adm.stackApart p se).2.1 r
    · unfold Within at r; omega
  case rp =>
    intro p rd
    rcases crd p rd with r | r
    · exact h.adm.readPerm p r
    · refine (h.adm.stackPerm p ?_).1
      unfold Within at r
      have : p = nv (rE e - 168 + (p.toNat - (rE e - 168))) := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega
      rw [this]; exact h.stack_nat _ (by omega) (by omega)

end Setup

end Ssz.X86_64.ssz_decode_value
