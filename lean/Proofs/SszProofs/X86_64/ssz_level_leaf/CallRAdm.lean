import SszProofs.X86_64.ssz_level_leaf.CallR

/-! The `call` of `ssz_level_root` at 0xc0: the state after the `call`, the callee's
contract memory `mcR`, `RootSetup` for it (so `LeafCall.levelRoot_call` gives the callee's
entry), and the callee's admissible entry at a callee stack bound `b` with `b + 64 ≤ N`. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI)
open Crypto.ARM64.Imported (DataAccess)

/-- The arguments of the call of `ssz_level_root`. -/
abbrev la (m : Bytes) (a : Args) : Ssz.Contract.LevelRoot.Args := lrArgs a (childOf m a).1 (childOf m a).2

/-- The callee environment after the `call` at state `u`, with stack bound `b`. -/
def cenvR (e : Env) (u : Cpu) (b : Nat) : Env := ⟨e.link, X86.step callR u, e.authority, b⟩

/-- The callee's contract memory. -/
abbrev mcR (u : Cpu) : Bytes := fun p => (X86.step callR u).mem.read p

theorem shared_not {m : Bytes} {c d w n : Nat} {p : Address} (hA : ApartFromShared m c d w n)
    (hp : sharedReads m c d p) : ¬Within w n p := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  intro hw
  unfold Within at hw
  unfold Apart at a1 a2 a3 a4
  rcases hp with q | q | q | q
  · unfold descriptorBytes Within at q; omega
  all_goals (unfold Within at q; omega)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem callR_step_eq (u : Cpu) (c : AtR e m a u) :
    X86.step callR u = {u with regs := u.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 64)), mem := u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 64)) (pcAt e.link 0xc5), rip := e.link.base + BitVec.ofNat 64 level_root.offset} := by
  have r := h.room; have := h.big
  have tgt := callR_target e.link
  have st := call_step u c.live 0x1b 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : u.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 64) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 56 (by omega), ← h.rsp_sub 64 (by omega)]; bv_omega
  rw [callR, st, r8, c.rip, tgt, pcOf_next]

theorem cenvR_rsp (u : Cpu) (c : AtR e m a u) (b : Nat) :
    (cenvR e u b).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 64) := by
  show (X86.step callR u).regs.get .rsp = _
  rw [h.callR_step_eq u c]; simp

theorem cstackR_iff (u : Cpu) (c : AtR e m a u) (b : Nat) (hb : b + 64 ≤ N) (p : Address) :
    stack (cenvR e u b) p ↔ (e.cpu.regs.get .rsp).toNat - 56 - b ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 56 := by
  have r := h.room; have := h.big
  have hr : ((cenvR e u b).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 64 := by
    rw [h.cenvR_rsp u c b, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvR e u b) (by rw [hr]; show b ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvR e u b).bound = b from rfl]
  constructor <;> intro q <;> omega

theorem cstackR_sub (u : Cpu) (c : AtR e m a u) (b : Nat) (hb : b + 64 ≤ N) (p : Address)
    (hp : stack (cenvR e u b) p) : stack e p := by
  have := h.room
  rw [h.cstackR_iff u c b hb] at hp; rw [h.stack_iff]; omega

theorem mcR_eq (u : Cpu) (c : AtR e m a u) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 64 ∨ (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) :
    mcR u p = u.mem.read p := by
  have r := h.room; have := h.big
  show (X86.step callR u).mem.read p = _
  rw [h.callR_step_eq u c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcR_ns (u : Cpu) (c : AtR e m a u) (p : Val) (ns : ¬stack e p) : mcR u p = u.mem.read p := by
  have r := h.room; have := h.big
  exact h.mcR_eq u c p (by have := (h.stack_iff p).not.mp ns; omega)

theorem mcR_m (u : Cpu) (c : AtR e m a u) (hm : (L m a).mode ≠ modePacked) (p : Val) (ns : ¬stack e p)
    (nw : ¬Within a.work (workSize m a.work) p) (nl : ¬Within a.level 96 p) : mcR u p = m p := by
  obtain ⟨wr1, wr2⟩ := h.work_room hm
  have wr176 := work_big h.entry hm c.ng
  rw [h.mcR_ns u c p ns]
  exact c.keepW p ns (fun w => nw ⟨by unfold Within at w; omega, by unfold Within at w; omega⟩)
    (fun w => nl ⟨by unfold walkBytes Within at w; omega, by unfold walkBytes Within at w; omega⟩)

theorem root_setup (u : Cpu) (c : AtR e m a u) (hm : (L m a).mode ≠ modePacked) : RootSetup m (mcR u) a := by
  obtain ⟨wr1, wr2⟩ := h.work_room hm
  have wr176 := work_big h.entry hm c.ng
  obtain ⟨_, _, _, _, wS, wV⟩ := h.work_imp hm
  have lS : ApartFromShared m a.ctx a.desc a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lV : ApartFromValue (D m a) m a.node a.slot a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e1 : leafChildWorkAt a.work = a.work + 104 := by unfold leafChildWorkAt levelSize; omega
  have e2 : leafChildWorkSize (workSize m a.work) = workSize m a.work - 104 := by
    unfold leafChildWorkSize levelSize; rfl
  refine ⟨L0Agree.of_shared h.entry.1 (fun p hp => h.mcR_m u c hm p (h.readable_not_stack (Or.inl hp))
      (shared_not wS hp) (shared_not lS hp)),
    fun p hp => h.mcR_m u c hm p (h.readable_not_stack (Or.inr (Or.inr (Or.inr hp)))) (wV p hp) (lV p hp), ?_, ?_⟩
  · exact holdsLevel_same c.hold (fun i hi => h.mcR_ns u c _ (h.writable_not_stack (h.work_writable hm _
      ⟨by unfold leafChildLevelAt; rw [toNat_ofNat_lt (by omega)]; omega,
       by unfold leafChildLevelAt; rw [toNat_ofNat_lt (by omega)]; omega⟩)))
  · rw [e1, e2]
    exact holdsU64_same c.cw (fun i hi => h.mcR_ns u c _ (h.writable_not_stack (h.work_writable hm _
      ⟨by rw [toNat_ofNat_lt (by omega)]; omega, by rw [toNat_ofNat_lt (by omega)]; omega⟩)))

theorem adm_root (u : Cpu) (c : AtR e m a u) (hm : (L m a).mode ≠ modePacked) (b : Nat) (hb : b + 64 ≤ N)
    (incl : ∀ p, Ssz.Contract.LevelRoot.readable (mcR u) (la m a) p → readable m a p ∨ writable m a p)
    (inclW : ∀ p, Ssz.Contract.LevelRoot.writable (mcR u) (la m a) p → writable m a p) :
    Admissible level_root (Root.args (la m a)) (Ssz.Contract.LevelRoot.readable (mcR u) (la m a))
      (Ssz.Contract.LevelRoot.writable (mcR u) (la m a)) (cenvR e u b) (mcR u) := by
  have r := h.room
  have := h.big
  have st := h.callR_step_eq u c
  obtain ⟨wr1, wr2⟩ := h.work_room hm
  have wr176 := work_big h.entry hm c.ng
  have code_same : ∀ p, code e.link p → (X86.step callR u).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    have nw : ¬writable m a p := fun w => h.adm.dataApart p w hc
    show mcR u p = _
    rw [h.mcR_ns u c p ns, c.keepW p ns (fun w => nw (h.work_writable hm p
      ⟨by unfold Within at w; omega, by unfold Within at w; omega⟩)) (fun w => nw (Or.inr (Or.inr (Or.inl w)))),
      h.adm.memory]
  have cf : a.ctx + 64 ≤ 2 ^ 64 := h.entry.1.2.2.1
  have of := h.outFits
  have nsx : ∀ p, readable m a p ∨ writable m a p → ¬stack e p := fun p q => q.elim h.readable_not_stack
    h.writable_not_stack
  exact {
    valid := h.adm.valid
    loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
    live := by show (X86.step callR u).ms = none; rw [st]; exact c.live
    pc := by show (X86.step callR u).rip = _; rw [st]; rfl
    memory := fun _ => rfl
    argCount := by simp [Root.args]
    argFit := by
      intro x hx
      simp only [Root.args, la, lrArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · omega
      · unfold leafChildLevelAt; omega
      · unfold leafChildWorkAt levelSize; omega
      · omega
    argValues := by
      intro i hi
      have g (q : GPR) (hq : q ≠ .rsp) : (cenvR e u b).cpu.regs.get q = u.regs.get q := by
        show (X86.step callR u).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
      match i, hi with
      | 0, _ => show (cenvR e u b).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), c.rdi]
      | 1, _ => show (cenvR e u b).cpu.regs.get .rsi = nv (a.work + 8); rw [g _ (by decide), c.rsi]
      | 2, _ =>
        show (cenvR e u b).cpu.regs.get .rdx = nv (leafChildWorkAt a.work)
        rw [g _ (by decide), c.rdx, show leafChildWorkAt a.work = a.work + 104 by unfold leafChildWorkAt levelSize; omega]
      | 3, _ => show (cenvR e u b).cpu.regs.get .rcx = nv a.out; rw [g _ (by decide), c.rcx]
    direction := by show (X86.step callR u).flags.df = false; rw [st]; exact c.df
    aligned := by rw [h.cenvR_rsp u c b, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
    stackFits := by rw [h.cenvR_rsp u c b, toNat_ofNat_lt (by omega)]; show b ≤ _ ∧ _; omega
    returnCanonical := by
      show canonical ((X86.step callR u).mem.readSize .q ((X86.step callR u).regs.get .rsp)) = true
      rw [st]; simp only [Regs.get_set_same]; rw [load_store]
      exact pcOf_canonical ll member e.link h.adm.valid _ (by rw [size_eq]; decide)
    stackApart := by
      intro p hp
      have cs' := h.cstackR_sub u c b hb p hp
      exact ⟨(h.adm.stackApart p cs').1, fun rd => nsx p (incl p rd) cs',
        fun wr => h.writable_not_stack (inclW p wr) cs'⟩
    dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstackR_sub u c b hb p hp)
    readPerm := fun p rd => (incl p rd).elim (h.adm.readPerm p) (fun w => (h.adm.writePerm p w).1)
    writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }

end Setup

end Ssz.X86_64.ssz_level_leaf
