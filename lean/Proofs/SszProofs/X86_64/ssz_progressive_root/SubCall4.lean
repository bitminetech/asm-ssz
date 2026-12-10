import SszProofs.X86_64.ssz_progressive_root.SubCall3
import SszProofs.X86_64.MerkleRecSteps

/-! The run of the call of `ssz_subtree_root` at 0x8b: `sub_run`. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem sub_run {v : Cpu} {lo d : Nat} {acc : ByteArray} (c : AtS e m a v lo d acc) (hsp : SpineStart lo d)
    (hlo : lo < cnt m a) (T : Nat) (bS sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat)
    (hS : ProgSubOk m a N T bS sbS) :
    ∃ tr g k, k ≤ T ∧ SPiece e m a N v g ((v.rip, callSub) :: tr) (1 + k) ∧ AfterS e m a g lo d acc ∧
      Exec (cenvC e callSub v (bS (mcS v) (stArgs a (rF e) (tF e)))) g
        (project (cenvC e callSub v (bS (mcS v) (stArgs a (rF e) (tF e)))) g tr) ∧
      (Sub.machineAt bS).admissible (cenvC e callSub v (bS (mcS v) (stArgs a (rF e) (tF e)))) (mcS v)
        (stArgs a (rF e) (tF e)) := by
  have r := h.room
  have := h.big
  have lf := h.levelFits
  have wf := h.workFits
  have wb := h.work_big
  have of := h.outFits
  have st := h.callS_step c
  have hst := h.callS_rsp c
  have hs := h.sub_setup c hsp hlo
  obtain ⟨eqS, hb, hT⟩ := hS (mcS v) (rF e) (tF e) lo d hs
  obtain ⟨ent, res, incl, inclW⟩ := subtreeRoot_call h.entry hs
  obtain ⟨hag, hspan⟩ := pkept_agree h.entry (fun p hr hw => hs.agree p ⟨hr, hw⟩)
  have shaE : shaInput (mcS v) a.ctx = shaInput m a.ctx := shaInput_agree hag
  set b := bS (mcS v) (stArgs a (rF e) (tF e)) with hbdef
  have hb2 : b + 128 ≤ N := hb
  have adm := h.sub_admissible c b hb2 incl inclW
  have cr := h.cenvC_rsp callSub v b hst
  have text0 : TextLoaded e.link v.mem := h.text_core c.ls.core
  have fetched := fetch_listed pr member e.link 0x8b callSub l_callS v c.ls.rip c.ls.core.live text0
  have ra : (cenvC e callSub v b).cpu.mem.readSize .q ((cenvC e callSub v b).cpu.regs.get .rsp) = pcAt e.link 0x90 := by
    show (X86.step callSub v).mem.readSize .q ((X86.step callSub v).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvC e callSub v b).cpu.mem.readSize .q ((cenvC e callSub v b).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed pr member e.link 0x90 (movR .rdi .rbx) l_hash0 {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp128 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
    unfold SP; rw [← h.rsp_sub 120 (by omega), ← h.rsp_sub 128 (by omega)]; bv_omega
  have hR : ((cenvC e callSub v b).cpu.regs.get .rsp).toNat + 8 + 128 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [cr, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link v callSub = some "ssz_subtree_root" := by
    simp only [callName, callSub]
    rw [c.ls.rip, target_of e.link 0x8b _ _ t_callS, calleeName_st e.link h.adm.valid]
  have hb' : b ≤ ((cenvC e callSub v b).cpu.regs.get .rsp).toNat + 8 := by
    rw [cr, toNat_ofNat_lt (by omega)]; omega
  obtain ⟨trace, f, run, P, hr, ex, G, R, fl', ft⟩ := call_piece (N := N) (Al := Allowed m a) (C := CallOk)
    (spec := withBC Ssz.Contract.SubtreeRoot.spec bS) (r := subtree_root) (argsOf := Sub.args) (boundOf := bS)
    eqS c.ls.core.live fetched rfl (cenvC e callSub v b) rfl rfl ⟨adm, rfl⟩ notRet
    (by rw [callSub, accessOf_call])
    (fun j hj => by
      rw [c.ls.core.rsp, sp128, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [c.ls.core.rsp]; exact h.dsp)
    (h.cstackC_sub callSub v b hb hst) (Nat.le_refl _)
    (depC_of hR hb' (by rw [Nat.add_comm]; exact hb2) r.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p
      rcases incl p hp with q | q
      · exact Or.inl q
      · exact absurd (by unfold Within rF at q; exact h.stack_frame _ (by omega) (by omega)) ns)
    (fun p hp ns => by
      refine ⟨?_, ?_⟩
      · show writable m a p
        rcases inclW p hp with q | q
        · exact q
        · exact absurd (by unfold Within tF at q; exact h.stack_frame _ (by omega) (by omega)) ns
      · show readable m a p ∨ writable m a p
        rcases inclW p hp with q | q
        · exact Or.inr q
        · exact absurd (by unfold Within tF at q; exact h.stack_frame _ (by omega) (by omega)) ns)
    (fun c' hc => by
      rw [hcn] at hc; cases hc; show _ ∈ closure; simp [closure])
    (fun c' hc => hc)
  have stepsle : trace.length ≤ T := by
    have := G.steps; rw [hr] at this; exact Nat.le_trans this hT
  have after_eq : ∀ p, ¬Ssz.Contract.SubtreeRoot.writable (mcS v) (stArgs a (rF e) (tF e)) p →
      ¬stack (cenvC e callSub v b) p → f.mem.read p = mcS v p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvC e callSub v b) p := fun p n c' =>
    n (h.cstackC_sub callSub v b hb hst p c')
  have gr := G.result
  rw [hr] at gr
  obtain ⟨s0, hout, hwalk, hnm⟩ := res _ _ gr
  have g (q : GPR) (hq : q ∈ calleeSaved) (w : Val) (hw : v.regs.get q = w) : f.regs.get q = w := by
    rw [R.2.2.1 q hq]
    show (X86.step callSub v).regs.get q = w
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this), hw]
  have fk : ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
      ¬((e.cpu.regs.get .rsp).toNat - 88 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 56) →
      f.mem.read p = v.mem.read p := by
    intro p h1 h2 h3
    have nw : ¬Ssz.Contract.SubtreeRoot.writable (mcS v) (stArgs a (rF e) (tF e)) p := fun w => by
      rcases inclW p w with w1 | w1
      · exact h.writable_not_stack w1 (h.stack_frame p (by omega) (by omega))
      · unfold Within tF at w1; omega
    have ns' : ¬stack (cenvC e callSub v b) p := fun cs' => by
      rw [h.cstackC_iff callSub v b hb hst] at cs'; omega
    rw [after_eq p nw ns', h.mcS_eq c p (Or.inr (by omega))]
  have fkeep : ∀ p, ¬stack e p → ¬writable m a p → f.mem.read p = m p := by
    intro p ns nw
    have nw' : ¬Ssz.Contract.SubtreeRoot.writable (mcS v) (stArgs a (rF e) (tF e)) p := fun w => by
      rcases inclW p w with w1 | w1
      · exact nw w1
      · exact ns (by unfold Within tF at w1; exact h.stack_frame p (by omega) (by omega))
    rw [after_eq p nw' (cs_ns p ns), h.mcS_off c p ns]
    exact c.ls.core.keep p ns nw
  refine ⟨trace, f, trace.length, stepsle, P, ?_, by rw [← hr]; exact ex, ⟨adm, rfl⟩⟩
  have core : Core e m a f :=
    { live := fl'
      df := R.2.2.2
      rsp := by
        rw [R.2.1, cr]; unfold SP; rw [nv_add]
        exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 128 + 8 = _; omega)
      rbx := g .rbx (by simp [calleeSaved]) _ c.ls.core.rbx
      r12 := g .r12 (by simp [calleeSaved]) _ c.ls.core.r12
      r13 := g .r13 (by simp [calleeSaved]) _ c.ls.core.r13
      r14 := g .r14 (by simp [calleeSaved]) _ c.ls.core.r14
      sD := by
        rw [h.slot_eq f.mem v.mem 0x10 (by omega) (fun p h1 h2 => fk p (by omega) (by omega) (by omega))]
        exact c.ls.core.sD
      keep := fkeep
      walk := hwalk
      wsz := hnm
      saved := by
        intro p lo' hi'
        have st' := h.stack_frame p (by omega) hi'
        have ns' : ¬stack (cenvC e callSub v b) p := fun cs' => by
          rw [h.cstackC_iff callSub v b hb hst] at cs'; omega
        have nw : ¬Ssz.Contract.SubtreeRoot.writable (mcS v) (stArgs a (rF e) (tF e)) p := fun w => by
          rcases inclW p w with w1 | w1
          · exact h.writable_not_stack w1 st'
          · unfold Within tF at w1; omega
        rw [after_eq p nw ns', h.mcS_eq c p (Or.inr (by omega))]
        exact c.ls.core.saved p lo' hi' }
  have ho := hout
  refine ⟨⟨core, by rw [R.1, ra], ?_, ?_, ?_⟩, ho⟩
  · rw [h.slot_eq f.mem v.mem 0 (by omega) (fun p h1 h2 => fk p (by omega) (by omega) (by omega))]
    exact c.ls.lo
  · rw [h.slot_eq f.mem v.mem 8 (by omega) (fun p h1 h2 => fk p (by omega) (by omega) (by omega))]
    exact c.ls.d
  · rw [← c.ls.out]
    apply rootAt_same
    intro i hi
    have hw : Within a.out 32 (addr (a.out + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    have ns := h.out_not_stack _ hw
    show f.mem.read _ = v.mem.read _
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, h12, h13, _, _, h16, h17, h18, _, _, _, h22, _, _, _, _, _, _⟩ := id h.entry
    have nw : ¬Ssz.Contract.SubtreeRoot.writable (mcS v) (stArgs a (rF e) (tF e)) (addr (a.out + i)) := fun w => by
      unfold Within at hw
      unfold Apart at h11 h13
      rcases w with w | w | w | w
      · exact ns (h.fr_in 0x20 32 (by omega) _ w)
      · have w' : Within a.work (workSize (mcS v) a.work) (addr (a.out + i)) := w
        have hws : workSize (mcS v) a.work = workSize m a.work := by
          have := hs.work
          exact u64At_same hs.work
        rw [hws] at w'
        unfold Within at w'; omega
      · have w' : Within (a.level + 64) 16 (addr (a.out + i)) := w
        unfold Within at w'; unfold levelSize at h13; omega
      · have w' : shaInput (mcS v) a.ctx (addr (a.out + i)) := w
        rw [shaE] at w'
        have a2 := h17.2.2.1
        unfold Apart at a2
        unfold shaInput Within at w'
        omega
    rw [after_eq _ nw (cs_ns _ ns), h.mcS_off c _ ns]

end Setup

end Ssz.X86_64.ssz_progressive_root
