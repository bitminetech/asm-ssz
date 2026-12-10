import SszProofs.X86_64.ssz_progressive_root.HashCall

/-! The admissible entry of `ssz_hash_pair` at 0x9e (stack region `[R - 696, R - 120)`) and the run of
the call: `hash_run`. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem hash_admissible {v : Cpu} {lo d : Nat} {acc tr : ByteArray} (c : AtH e m a v lo d acc tr)
    (incl : ∀ p, Ssz.Contract.HashPair.readable (mcH v) (hpArgs a (tF e)) p →
      readable m a p ∨ writable m a p ∨ Within (tF e) 32 p)
    (inclW : ∀ p, Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (tF e)) p → writable m a p) :
    ssz_hash_pair.machine.admissible (cenvC e callHash v 576) (mcH v) (hpArgs a (tF e)) := by
  have r := h.room
  have := h.big
  have st := h.callH_step c
  have hst := h.callH_rsp c
  have of := h.outFits
  have cf := h.ctxFits
  have cr := h.cenvC_rsp callHash v 576 hst
  have hb : 576 + 128 ≤ N := by omega
  have code_same : ∀ p, code e.link p → (X86.step callHash v).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    exact (h.mcH_off c p ns).trans ((c.ls.core.keep p ns (fun w => h.adm.dataApart p w hc)).trans (h.adm.memory p).symm)
  have t_stack : ∀ p, Within (tF e) 32 p → stack e p := by
    intro p hp; unfold Within tF at hp; exact h.stack_frame p (by omega) (by omega)
  have t_not : ∀ p, Within (tF e) 32 p → ¬stack (cenvC e callHash v 576) p := by
    intro p hp hs; rw [h.cstackC_iff callHash v 576 hb hst] at hs; unfold Within tF at hp; omega
  refine ⟨{
    valid := h.adm.valid
    loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
    live := by show (X86.step callHash v).ms = none; rw [st]; exact c.ls.core.live
    pc := by show (X86.step callHash v).rip = _; rw [st]; rfl
    memory := fun _ => rfl
    argCount := by simp [ssz_hash_pair.args]
    argFit := by
      intro x hx
      simp only [ssz_hash_pair.args, hpArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> first | omega | (unfold tF; omega)
    argValues := by
      intro i hi
      have g (q : GPR) (hq : q ≠ .rsp) : (cenvC e callHash v 576).cpu.regs.get q = v.regs.get q := by
        show (X86.step callHash v).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
      match i, hi with
      | 0, _ => show (cenvC e callHash v 576).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), c.rdi]
      | 1, _ => show (cenvC e callHash v 576).cpu.regs.get .rsi = nv (tF e); rw [g _ (by decide), c.rsi]
      | 2, _ => show (cenvC e callHash v 576).cpu.regs.get .rdx = nv a.out; rw [g _ (by decide), c.rdx]
      | 3, _ => show (cenvC e callHash v 576).cpu.regs.get .rcx = nv a.out; rw [g _ (by decide), c.rcx]
    direction := by show (X86.step callHash v).flags.df = false; rw [st]; exact c.ls.core.df
    aligned := by rw [cr, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
    stackFits := by rw [cr, toNat_ofNat_lt (by omega)]; show 576 ≤ _ ∧ _; omega
    returnCanonical := by
      show canonical ((X86.step callHash v).mem.readSize .q ((X86.step callHash v).regs.get .rsp)) = true
      rw [st]; simp only [Regs.get_set_same]; rw [load_store]
      exact pcOf_canonical pr member e.link h.adm.valid _ (by rw [size_eq]; decide)
    stackApart := by
      intro p hp
      have cs' := h.cstackC_sub callHash v 576 hb hst p hp
      refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
      rcases incl p rd with r1 | r1 | r1
      · exact h.readable_not_stack r1 cs'
      · exact h.writable_not_stack r1 cs'
      · exact t_not p r1 hp
    dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstackC_sub callHash v 576 hb hst p hp)
    readPerm := by
      intro p rd
      rcases incl p rd with r1 | r1 | r1
      · exact h.adm.readPerm p r1
      · exact (h.adm.writePerm p r1).1
      · exact (h.adm.stackPerm p (t_stack p r1)).1
    writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }, rfl⟩

theorem hash_run {v : Cpu} {lo d : Nat} {acc tr : ByteArray} (c : AtH e m a v lo d acc tr) :
    ∃ trace f k, k ≤ 38 + Crypto.X86_64.callSteps 64 ∧ SPiece e m a N v f ((v.rip, callHash) :: trace) (1 + k) ∧
      LS e m a f 0xa3 lo d (hashPair tr acc) ∧
      Exec (cenvC e callHash v 576) f (project (cenvC e callHash v 576) f trace) ∧
      ssz_hash_pair.machine.admissible (cenvC e callHash v 576) (mcH v) (hpArgs a (tF e)) ∧
      ∀ i, i < 80 → f.mem.read (addr (a.level + i)) = v.mem.read (addr (a.level + i)) := by
  have r := h.room
  have := h.big
  have lf := h.levelFits
  have wf := h.workFits
  have wb := h.work_big
  have of := h.outFits
  have cf := h.ctxFits
  have st := h.callH_step c
  have hst := h.callH_rsp c
  have hs := h.hash_setup c
  obtain ⟨ent, res, incl, inclW⟩ := hashPair_call h.entry hs
  have hsha : Ssz.Contract.HashPair.sha (mcH v) (hpArgs a (tF e)) = ctxSha m a.ctx :=
    (ctx_fields_frame hs.ctxSame).2.2.2.2.1
  have hb : 576 + 128 ≤ N := by omega
  have adm := h.hash_admissible c incl inclW
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_hash_pair.equal _ _ ent
  have cr := h.cenvC_rsp callHash v 576 hst
  have text0 : TextLoaded e.link v.mem := h.text_core c.ls.core
  have fetched := fetch_listed pr member e.link 0x9e callHash l_callH v c.ls.rip c.ls.core.live text0
  have ra : (cenvC e callHash v 576).cpu.mem.readSize .q ((cenvC e callHash v 576).cpu.regs.get .rsp) = pcAt e.link 0xa3 := by
    show (X86.step callHash v).mem.readSize .q ((X86.step callHash v).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvC e callHash v 576).cpu.mem.readSize .q ((cenvC e callHash v 576).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed pr member e.link 0xa3 (ld .rcx .rsp 8 5) l_d0 {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp128 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
    unfold SP; rw [← h.rsp_sub 120 (by omega), ← h.rsp_sub 128 (by omega)]; bv_omega
  have hR : ((cenvC e callHash v 576).cpu.regs.get .rsp).toNat + 8 + 128 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [cr, toNat_ofNat_lt (by omega)]; omega
  have hb' : 576 ≤ ((cenvC e callHash v 576).cpu.regs.get .rsp).toNat + 8 := by
    rw [cr, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link v callHash = some "ssz_hash_pair" := by
    simp only [callName, callHash]
    rw [c.ls.rip, target_of e.link 0x9e _ _ t_callH, calleeName_hp e.link h.adm.valid]
  obtain ⟨trace, f, run, P, hr, ex, G, R, fl', ft⟩ := call_piece (N := N) (Al := Allowed m a) (C := CallOk)
    (spec := Ssz.Contract.HashPair.spec) (r := hash_pair) (argsOf := ssz_hash_pair.args)
    eq c.ls.core.live fetched rfl (cenvC e callHash v 576) rfl rfl adm notRet
    (by rw [callHash, accessOf_call])
    (fun j hj => by
      rw [c.ls.core.rsp, sp128, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [c.ls.core.rsp]; exact h.dsp)
    (h.cstackC_sub callHash v 576 hb hst) (Nat.le_refl _)
    (depC_of hR hb' (by show 128 + 576 ≤ N; omega) r.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p
      rcases incl p hp with q | q | q
      · exact Or.inl q
      · exact Or.inr q
      · exact absurd (by unfold Within tF at q; exact h.stack_frame _ (by omega) (by omega)) ns)
    (fun p hp _ => ⟨inclW p hp, Or.inr (inclW p hp)⟩)
    (fun c' hc => by
      rw [hcn] at hc; cases hc; show _ ∈ closure; simp [closure])
    (fun c' hc => by
      simp only [Ssz.Contract.HashPair.spec, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; show _ ∈ closure; simp [closure])
  have stepsle : trace.length ≤ 38 + Crypto.X86_64.callSteps 64 := by
    have := G.steps; rw [hr] at this; exact this
  have after_eq : ∀ p, ¬Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (tF e)) p →
      ¬stack (cenvC e callHash v 576) p → f.mem.read p = mcH v p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvC e callHash v 576) p := fun p n c' =>
    n (h.cstackC_sub callHash v 576 hb hst p c')
  have gr := G.result
  rw [hr] at gr
  obtain ⟨s0, hout⟩ := res _ _ gr
  have g (q : GPR) (hq : q ∈ calleeSaved) (w : Val) (hw : v.regs.get q = w) : f.regs.get q = w := by
    rw [R.2.2.1 q hq]
    show (X86.step callHash v).regs.get q = w
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this), hw]
  -- what the callee may write
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, h12, h13, _, _, h16, h17, h18, _, _, _, h22, _, _, _, _, _, _⟩ := id h.entry
  obtain ⟨_, h16c, h16s, _⟩ := h16
  obtain ⟨_, h17c, h17s, _⟩ := h17
  obtain ⟨_, h18c, h18s, _⟩ := h18
  have hwr : ∀ p, Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (tF e)) p →
      Within a.out 32 p ∨ Within (ctxSha m a.ctx + 24) 64 p := by
    intro p hw
    rcases hw with hw | hw
    · exact Or.inl hw
    · right; have hw' : Within (Ssz.Contract.HashPair.sha (mcH v) (hpArgs a (tF e)) + 24) 64 p := hw
      rw [hsha] at hw'; exact hw'
  have nw_work : ∀ p : Val, Within a.work (workSize m a.work) p → ¬Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (tF e)) p := by
    intro p hp hw
    unfold Apart at h11 h16s
    rcases hwr p hw with q | q <;> unfold Within at hp q <;> omega
  have nw_lvl : ∀ p : Val, Within a.level levelSize p → ¬Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (tF e)) p := by
    intro p hp hw
    unfold Apart at h13 h18s
    unfold levelSize at *
    rcases hwr p hw with q | q <;> unfold Within at hp q <;> omega
  have nw_stack : ∀ p : Val, stack e p → ¬Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (tF e)) p :=
    fun p sp hw => h.writable_not_stack (inclW p hw) sp
  have fk : ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
      f.mem.read p = v.mem.read p := by
    intro p h1 h2
    have ns' : ¬stack (cenvC e callHash v 576) p := fun cs' => by
      rw [h.cstackC_iff callHash v 576 hb hst] at cs'; omega
    rw [after_eq p (nw_stack p (h.stack_frame p (by omega) h2)) ns', h.mcH_eq c p (Or.inr (by omega))]
  have fkeep : ∀ p, ¬stack e p → ¬writable m a p → f.mem.read p = m p := by
    intro p ns nw
    rw [after_eq p (fun w => nw (inclW p w)) (cs_ns p ns), h.mcH_off c p ns]
    exact c.ls.core.keep p ns nw
  have off : ∀ p : Val, ¬stack e p → ¬Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (tF e)) p →
      f.mem.read p = v.mem.read p := fun p ns nw => by rw [after_eq p nw (cs_ns p ns), h.mcH_off c p ns]
  have lvk : ∀ i, i < 80 → f.mem.read (addr (a.level + i)) = v.mem.read (addr (a.level + i)) := fun i hi => by
    have w := h.within_lvl i hi
    exact off _ (h.level_not_stack _ w) (nw_lvl _ w)
  refine ⟨trace, f, trace.length, stepsle, P, ?_, by rw [← hr]; exact ex, adm, lvk⟩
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
        rw [h.slot_eq f.mem v.mem 0x10 (by omega) (fun p h1 h2 => fk p (by omega) (by omega))]
        exact c.ls.core.sD
      keep := fkeep
      walk := by
        have : levelAt f.mem.read a.level = levelAt v.mem.read a.level := by
          apply levelAt_same; intro i hi
          have w := h.within_lvl i hi
          exact off _ (h.level_not_stack _ w) (nw_lvl _ w)
        rw [this]; exact c.ls.core.walk
      wsz := by
        have : u64At f.mem.read a.work = u64At v.mem.read a.work := by
          apply u64At_same; intro i hi
          have w := h.within_wk i hi
          exact off _ (h.work_not_stack _ w) (nw_work _ w)
        rw [this]; exact c.ls.core.wsz
      saved := by
        intro p lo' hi'
        have ns' : ¬stack (cenvC e callHash v 576) p := fun cs' => by
          rw [h.cstackC_iff callHash v 576 hb hst] at cs'; omega
        rw [after_eq p (nw_stack p (h.stack_frame p (by omega) hi')) ns', h.mcH_eq c p (Or.inr (by omega))]
        exact c.ls.core.saved p lo' hi' }
  refine ⟨core, by rw [R.1, ra], ?_, ?_, ?_⟩
  · rw [h.slot_eq f.mem v.mem 0 (by omega) (fun p h1 h2 => fk p (by omega) (by omega))]
    exact c.ls.lo
  · rw [h.slot_eq f.mem v.mem 8 (by omega) (fun p h1 h2 => fk p (by omega) (by omega))]
    exact c.ls.d
  · have hout' : rootAt f.mem.read a.out = hashPair (rootAt (mcH v) (tF e)) (rootAt (mcH v) a.out) := hout
    have e1 : rootAt (mcH v) (tF e) = tr := by
      rw [← c.t]
      apply rootAt_same
      intro i hi
      have hp : (nv (tF e + i)).toNat = tF e + i := toNat_ofNat_lt (by unfold tF; omega)
      show mcH v _ = v.mem.read _
      exact h.mcH_eq c _ (Or.inr (by unfold tF at hp ⊢; rw [hp]; omega))
    have e2 : rootAt (mcH v) a.out = acc := by
      rw [← c.ls.out]
      apply rootAt_same
      intro i hi
      have hw : Within a.out 32 (addr (a.out + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
      show mcH v _ = v.mem.read _
      exact h.mcH_off c _ (h.out_not_stack _ hw)
    rw [hout', e1, e2]

end Setup

end Ssz.X86_64.ssz_progressive_root
