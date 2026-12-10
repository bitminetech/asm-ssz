import SszProofs.X86_64.ssz_progressive_root.SubCall2

/-! The admissible entry of `ssz_subtree_root` at 0x8b (stack region `[R - 120 - b, R - 120)`) and the
run of the call through `MerkleRec.call_piece`: `sub_run`. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- A frame slot read agrees when the eight bytes agree. -/
theorem slot_eq (M M' : Mem) (k : Nat) (hk : k ≤ 112)
    (same : ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 120 + k ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat - 120 + k + 8 →
      M.read p = M'.read p) : M.readSize .q (fs e k) = M'.readSize .q (fs e k) := by
  have := h.room; have := h.big
  unfold fs
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  have v : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 120 + k + j)).toNat = (e.cpu.regs.get .rsp).toNat - 120 + k + j :=
    toNat_ofNat_lt (by omega)
  exact same _ (by rw [v]; omega) (by rw [v]; omega)

theorem callS_rsp {v : Cpu} {lo d : Nat} {acc : ByteArray} (c : AtS e m a v lo d acc) :
    (X86.step callSub v).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
  rw [h.callS_step c]; simp

theorem sub_admissible {v : Cpu} {lo d : Nat} {acc : ByteArray} (c : AtS e m a v lo d acc) (b : Nat)
    (hb : b + 128 ≤ N)
    (incl : ∀ p, Ssz.Contract.SubtreeRoot.readable (mcS v) (stArgs a (rF e) (tF e)) p →
      readable m a p ∨ Within (rF e) 16 p)
    (inclW : ∀ p, Ssz.Contract.SubtreeRoot.writable (mcS v) (stArgs a (rF e) (tF e)) p →
      writable m a p ∨ Within (tF e) 32 p) :
    Admissible subtree_root (Sub.args (stArgs a (rF e) (tF e)))
      (Ssz.Contract.SubtreeRoot.readable (mcS v) (stArgs a (rF e) (tF e)))
      (Ssz.Contract.SubtreeRoot.writable (mcS v) (stArgs a (rF e) (tF e))) (cenvC e callSub v b) (mcS v) := by
  have r := h.room
  have := h.big
  have st := h.callS_step c
  have hst := h.callS_rsp c
  have wf := h.workFits
  have wb := h.work_big
  have of := h.outFits
  have cf := h.ctxFits
  have lf := h.levelFits
  have cr := h.cenvC_rsp callSub v b hst
  have code_same : ∀ p, code e.link p → (X86.step callSub v).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    exact (h.mcS_off c p ns).trans ((c.ls.core.keep p ns (fun w => h.adm.dataApart p w hc)).trans (h.adm.memory p).symm)
  have range_stack : ∀ p, Within (rF e) 16 p → stack e p := by
    intro p hp; unfold Within rF at hp; exact h.stack_frame p (by omega) (by omega)
  have t_stack : ∀ p, Within (tF e) 32 p → stack e p := by
    intro p hp; unfold Within tF at hp; exact h.stack_frame p (by omega) (by omega)
  have range_not : ∀ p, Within (rF e) 16 p → ¬stack (cenvC e callSub v b) p := by
    intro p hp hs; rw [h.cstackC_iff callSub v b hb hst] at hs; unfold Within rF at hp; omega
  have t_not : ∀ p, Within (tF e) 32 p → ¬stack (cenvC e callSub v b) p := by
    intro p hp hs; rw [h.cstackC_iff callSub v b hb hst] at hs; unfold Within tF at hp; omega
  exact {
    valid := h.adm.valid
    loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
    live := by show (X86.step callSub v).ms = none; rw [st]; exact c.ls.core.live
    pc := by show (X86.step callSub v).rip = _; rw [st]; rfl
    memory := fun _ => rfl
    argCount := by simp [Sub.args]
    argFit := by
      intro x hx
      simp only [Sub.args, stArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | omega | (unfold rF; omega) | (unfold tF; omega)
    argValues := by
      intro i hi
      have g (q : GPR) (hq : q ≠ .rsp) : (cenvC e callSub v b).cpu.regs.get q = v.regs.get q := by
        show (X86.step callSub v).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
      match i, hi with
      | 0, _ => show (cenvC e callSub v b).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), c.rdi]
      | 1, _ => show (cenvC e callSub v b).cpu.regs.get .rsi = nv a.level; rw [g _ (by decide), c.rsi]
      | 2, _ => show (cenvC e callSub v b).cpu.regs.get .rdx = nv (rF e); rw [g _ (by decide), c.rdx]
      | 3, _ => show (cenvC e callSub v b).cpu.regs.get .rcx = nv a.work; rw [g _ (by decide), c.rcx]
      | 4, _ => show (cenvC e callSub v b).cpu.regs.get .r8 = nv (tF e); rw [g _ (by decide), c.r8]
    direction := by show (X86.step callSub v).flags.df = false; rw [st]; exact c.ls.core.df
    aligned := by rw [cr, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
    stackFits := by rw [cr, toNat_ofNat_lt (by omega)]; show b ≤ _ ∧ _; omega
    returnCanonical := by
      show canonical ((X86.step callSub v).mem.readSize .q ((X86.step callSub v).regs.get .rsp)) = true
      rw [st]; simp only [Regs.get_set_same]; rw [load_store]
      exact pcOf_canonical pr member e.link h.adm.valid _ (by rw [size_eq]; decide)
    stackApart := by
      intro p hp
      have cs' := h.cstackC_sub callSub v b hb hst p hp
      refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => ?_⟩
      · rcases incl p rd with r1 | r2
        · exact h.readable_not_stack r1 cs'
        · exact range_not p r2 hp
      · rcases inclW p wr with w1 | w2
        · exact h.writable_not_stack w1 cs'
        · exact t_not p w2 hp
    dataApart := fun p wr hc => by
      rcases inclW p wr with w1 | w2
      · exact h.adm.dataApart p w1 hc
      · exact (h.adm.stackApart p (t_stack p w2)).1 hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstackC_sub callSub v b hb hst p hp)
    readPerm := by
      intro p rd
      rcases incl p rd with r1 | r2
      · exact h.adm.readPerm p r1
      · exact (h.adm.stackPerm p (range_stack p r2)).1
    writePerm := fun p wr => by
      rcases inclW p wr with w1 | w2
      · exact h.adm.writePerm p w1
      · exact h.adm.stackPerm p (t_stack p w2) }

end Setup

end Ssz.X86_64.ssz_progressive_root
