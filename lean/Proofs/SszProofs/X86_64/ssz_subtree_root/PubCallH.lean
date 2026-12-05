import SszProofs.X86_64.ssz_subtree_root.PubHead

/-! `hash_call` of `ssz_subtree_root` with the callee's trace, `Exec`, entry, admissible entry
and the call memory's `L0Agree` exposed, for the two-run proof. Same proof as
`Setup.hash_call`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem hash_call_x (j : Nat) (d : Val) (ok : listed st j [call d] = true)
    (tgt0 : BitVec.ofNat 64 (st.offset + j) + BitVec.ofNat 64 5 + d = BitVec.ofNat 64 hash_pair.offset)
    (ir : Instr) (okr : listed st (j + 5) [ir] = true) (irr : Crypto.X86_64.isReturn ir = false) (hj : j + 5 < 0x244)
    (u : Cpu) (c : Core e m a u) (pc : u.rip = pcAt e.link j) (left right : Nat) (hl : Node m a left)
    (hr : Node m a right) (rdi : u.regs.get .rdi = nv a.ctx) (rsi : u.regs.get .rsi = nv left)
    (rdx : u.regs.get .rdx = nv right) (rcx : u.regs.get .rcx = nv (hN m a)) :
    ∃ trace f, trace.length ≤ hpSteps ∧ SPiece e m a N u f ((u.rip, call d) :: trace) (1 + trace.length) ∧
      Exec (cenvC e (call d) u 576) f (project (cenvC e (call d) u 576) f trace) ∧
      Ssz.Contract.HashPair.spec.entry (fun p => (X86.step (call d) u).mem.read p) (hashArgs m a left right) ∧
      ssz_hash_pair.machine.admissible (cenvC e (call d) u 576) (fun p => (X86.step (call d) u).mem.read p)
        (hashArgs m a left right) ∧
      L0Agree m (fun p => (X86.step (call d) u).mem.read p) a.ctx a.desc ∧
      (X86.step (call d) u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128) ∧
      Core e m a f ∧ f.rip = pcAt e.link (j + 5) ∧
      (∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g) ∧
      rootAt f.mem.read (hN m a) = hashPair (rootAt u.mem.read left) (rootAt u.mem.read right) ∧
      (∀ p, ¬Within (hN m a) 32 p → ¬stack e p → ¬shaInput m a.ctx p → f.mem.read p = u.mem.read p) ∧
      (∀ k, k ≤ 112 → f.mem.readSize .q (fs e k) = u.mem.readSize .q (fs e k)) := by
  have r := h.room
  have := h.big
  have tgt := target_hp e.link j d tgt0
  have stp := h.call_eq j d _ tgt (h.adm.valid.canonicalText _ (by decide +kernel)) u c.live pc c.rsp
  have hst : (X86.step (call d) u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128) := by rw [stp]; simp
  let mc : Bytes := fun p => (X86.step (call d) u).mem.read p
  have mc_eq : ∀ p : Val, (p.toNat < (e.cpu.regs.get .rsp).toNat - 128 ∨ (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) →
      mc p = u.mem.read p := fun p hp => by
    show (X86.step (call d) u).mem.read p = _
    rw [stp]; exact store_nat_outside _ _ (by omega) _ _ (by omega)
  have mc_ns : ∀ p, ¬stack e p → mc p = u.mem.read p := fun p ns =>
    mc_eq p (by have := (h.stack_iff p).not.mp ns; omega)
  have keepc : ∀ p, ¬stack e p → ¬writable m a p → (X86.step (call d) u).mem.read p = m p := fun p ns nw =>
    (mc_ns p ns).trans (c.keep p ns nw)
  have hs : HashSetup m mc a := ⟨h.l0agree keepc⟩
  obtain ⟨ent, res, incl, inclW⟩ := hashPair_call h.entry hs hl hr
  have shaEq : ctxSha mc a.ctx = ctxSha m a.ctx := hs.agree.shaEq
  have nx : ∀ p, readable m a p ∨ writable m a p → ¬stack e p := fun p q =>
    q.elim h.readable_not_stack h.writable_not_stack
  have code_same : ∀ p, code e.link p → (X86.step (call d) u).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    rw [keepc p ns (fun w => h.adm.dataApart p w hc), h.adm.memory]
  obtain ⟨⟨_, lF⟩, _, _⟩ := node_facts h.entry hs hl
  obtain ⟨⟨_, rF⟩, _, _⟩ := node_facts h.entry hs hr
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have cf := h.ctxFits
  unfold Fits at lF rF
  have adm : Admissible hash_pair (ssz_hash_pair.args (hashArgs m a left right))
      (Ssz.Contract.HashPair.readable mc (hashArgs m a left right))
      (Ssz.Contract.HashPair.writable mc (hashArgs m a left right)) (cenvC e (call d) u 576) mc := {
    valid := h.adm.valid
    loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
    live := by show (X86.step (call d) u).ms = none; rw [stp]; exact c.live
    pc := by show (X86.step (call d) u).rip = _; rw [stp]; rfl
    memory := fun _ => rfl
    argCount := by simp [ssz_hash_pair.args]
    argFit := by
      intro x hx
      simp only [ssz_hash_pair.args, hashArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · show hN m a < 2 ^ 64; omega
    argValues := by
      intro i hi
      have g (q : GPR) (hq : q ≠ .rsp) : (cenvC e (call d) u 576).cpu.regs.get q = u.regs.get q := by
        show (X86.step (call d) u).regs.get q = _; rw [stp]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
      match i, hi with
      | 0, _ => show (cenvC e (call d) u 576).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), rdi]
      | 1, _ => show (cenvC e (call d) u 576).cpu.regs.get .rsi = nv left; rw [g _ (by decide), rsi]
      | 2, _ => show (cenvC e (call d) u 576).cpu.regs.get .rdx = nv right; rw [g _ (by decide), rdx]
      | 3, _ => show (cenvC e (call d) u 576).cpu.regs.get .rcx = nv (hN m a); rw [g _ (by decide), rcx]
    direction := by show (X86.step (call d) u).flags.df = false; rw [stp]; exact c.df
    aligned := by rw [h.cenvC_rsp _ u 576 hst, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
    stackFits := by rw [h.cenvC_rsp _ u 576 hst, toNat_ofNat_lt (by omega)]; show 576 ≤ _ ∧ _; omega
    returnCanonical := by
      show canonical ((X86.step (call d) u).mem.readSize .q ((X86.step (call d) u).regs.get .rsp)) = true
      rw [stp]; simp only [Regs.get_set_same]; rw [load_store]
      exact st_canonical e.link h.adm.valid _ hj
    stackApart := by
      intro p hp
      have cs' := h.cstackC_sub _ u 576 (by omega) hst p hp
      exact ⟨(h.adm.stackApart p cs').1, fun rd => nx p (incl p rd) cs', fun wr => h.writable_not_stack (inclW p wr) cs'⟩
    dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstackC_sub _ u 576 (by omega) hst p hp)
    readPerm := fun p rd => (incl p rd).elim (h.adm.readPerm p) (fun w => (h.adm.writePerm p w).1)
    writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_hash_pair.equal _ _ ent
  have fetched := fetch_listed st member e.link j (call d) ok u pc c.live (h.text_core c)
  have ra : (cenvC e (call d) u 576).cpu.mem.readSize .q ((cenvC e (call d) u 576).cpu.regs.get .rsp) =
      pcAt e.link (j + 5) := by
    show (X86.step (call d) u).mem.readSize .q ((X86.step (call d) u).regs.get .rsp) = _
    rw [stp]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvC e (call d) u 576).cpu.mem.readSize .q ((cenvC e (call d) u 576).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ i, fetchLinked e.link t = some i → Crypto.X86_64.isReturn i = false := by
    intro t tr tt i fi
    have f2 := fetch_listed st member e.link (j + 5) ir okr {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fi
    cases fi; exact irr
  have sp8 : SP e - 8 = e.cpu.regs.get .rsp - 128 := by
    unfold SP; rw [← h.rsp_sub 120 (by omega)]; bv_omega
  have hR' : ((cenvC e (call d) u 576).cpu.regs.get .rsp).toNat + 8 + 128 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvC_rsp _ u 576 hst, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link u (call d) = some "ssz_hash_pair" := by
    simp only [callName, call]
    rw [pc, tgt, ssz_level_root.calleeName_hp e.link h.adm.valid]
  obtain ⟨trace, f, run, P, hrun, ex, G, R, fl, ft⟩ := call_piece (N := N) (Al := Allowed m a) (C := CallOk)
    (spec := Ssz.Contract.HashPair.spec) eq c.live fetched rfl (cenvC e (call d) u 576) rfl rfl ⟨adm, rfl⟩ notRet
    (by rw [call, accessOf_call])
    (fun i hi => by rw [c.rsp, sp8]; exact h.stack_sub 128 (by decide) i hi)
    (by rw [c.rsp]; exact h.dsp)
    (h.cstackC_sub _ u 576 (by omega) hst) (Nat.le_refl _)
    (depC_of hR' (by rw [h.cenvC_rsp _ u 576 hst, toNat_ofNat_lt (by omega)]; show 576 ≤ _; omega)
      (by show 128 + 576 ≤ N; omega) r.2)
    (fun p hp _ => incl p hp) (fun p hp _ => ⟨inclW p hp, Or.inr (inclW p hp)⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ closure; simp [closure])
    (fun c' hc => by
      simp [Ssz.Contract.HashPair.spec] at hc
      subst hc; show _ ∈ closure; simp [closure])
  have stepsle : trace.length ≤ hpSteps := by
    have := G.steps; rw [hrun] at this; exact this
  have after_eq : ∀ p, ¬Ssz.Contract.HashPair.writable mc (hashArgs m a left right) p →
      ¬stack (cenvC e (call d) u 576) p → f.mem.read p = mc p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hrun] at this; exact this
  have nhw : ∀ p, ¬Within (hN m a) 32 p → ¬shaInput m a.ctx p →
      ¬Ssz.Contract.HashPair.writable mc (hashArgs m a left right) p := by
    intro p n1 n2 w
    rcases w with w | w
    · exact n1 w
    · have w' : Within (ctxSha mc a.ctx + 24) 64 p := w
      rw [shaEq] at w'; exact n2 w'
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvC e (call d) u 576) p := fun p n c' =>
    n (h.cstackC_sub _ u 576 (by omega) hst p c')
  have frame_kept : ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
      f.mem.read p = u.mem.read p := by
    intro p lo hi
    have ns' : ¬stack (cenvC e (call d) u 576) p := fun cs' => by
      rw [h.cstackC_iff _ u 576 (by omega) hst] at cs'; omega
    have nw : ¬Ssz.Contract.HashPair.writable mc (hashArgs m a left right) p := fun w =>
      h.writable_not_stack (inclW p w) (h.stack_frame p (by omega) hi)
    rw [after_eq p nw ns', mc_eq p (by omega)]
  have off_kept : ∀ p, ¬Within (hN m a) 32 p → ¬stack e p → ¬shaInput m a.ctx p → f.mem.read p = u.mem.read p :=
    fun p n1 ns n2 => by rw [after_eq p (nhw p n1 n2) (cs_ns p ns), mc_ns p ns]
  have slot_kept : ∀ k, k ≤ 112 → f.mem.readSize .q (fs e k) = u.mem.readSize .q (fs e k) := by
    intro k hk
    apply load_congr
    intro i hi
    rw [show fs e k + BitVec.ofNat 64 i = nv ((e.cpu.regs.get .rsp).toNat - 120 + k + i) by
      unfold fs; rw [← BitVec.ofNat_add]]
    exact frame_kept _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  have g (q : GPR) (hq : q ∈ calleeSaved) : f.regs.get q = u.regs.get q := by
    rw [R.2.2.1 q hq]
    show (X86.step (call d) u).regs.get q = _
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [stp]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]
  have lvl : levelAt f.mem.read a.level = levelAt u.mem.read a.level := by
    apply levelAt_same
    intro i hi
    have lf := h.levelFits
    have hw : Within a.level 96 (addr (a.level + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    obtain ⟨n1, n2⟩ := h.level_apart _ hw
    exact off_kept _ n1 (h.readable_not_stack (h.within_level i (by omega))) n2
  have gr := G.result
  rw [hrun] at gr
  obtain ⟨_, hout⟩ := res _ _ gr
  have rl : ∀ x, Node m a x → rootAt mc x = rootAt u.mem.read x := by
    intro x hx
    unfold rootAt bytesAt
    rw [List.map_congr_left (fun t ht => by
      show (⟨mc (addr (x + t))⟩ : UInt8) = ⟨u.mem.read (addr (x + t))⟩
      rw [mc_ns _ (h.node_not_stack hs hx t (List.mem_range.mp ht))])]
    rfl
  rw [hrun] at ex
  refine ⟨trace, f, stepsle, P, ex, ent, ⟨adm, rfl⟩, hs.agree, hst, ⟨fl, R.2.2.2, ?_, by rw [g .rbx (by simp [calleeSaved]), c.rbx],
    by rw [g .r12 (by simp [calleeSaved]), c.r12], by rw [g .r13 (by simp [calleeSaved]), c.r13],
    by rw [g .r14 (by simp [calleeSaved]), c.r14], by rw [g .r15 (by simp [calleeSaved]), c.r15],
    by rw [slot_kept 0 (by omega)]; exact c.sLo, by rw [slot_kept 8 (by omega)]; exact c.sDp,
    by rw [slot_kept 16 (by omega)]; exact c.sOut, by rw [slot_kept 0x18 (by omega)]; exact c.sM,
    by rw [slot_kept 0x30 (by omega)]; exact c.sLw, ?_, by rw [lvl]; exact c.walk, ?_, ?_, c.lt⟩,
    by rw [R.1, ra], g, ?_, off_kept, slot_kept⟩
  · rw [R.2.1, h.cenvC_rsp _ u 576 hst]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 128 + 8 = _; omega)
  · intro p ns nw
    rw [after_eq p (fun w => nw (inclW p w)) (cs_ns p ns), mc_ns p ns]
    exact c.keep p ns nw
  · intro hm
    have l8 := h.lws_ge hm c.lt
    obtain ⟨h1, h2⟩ := c.lwsz hm
    refine ⟨h1, ?_⟩
    rw [← h2]
    apply u64At_same
    intro i hi
    have hw : Within (lw m a) 8 (addr (lw m a + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    obtain ⟨n1, n2⟩ := h.lw_apart _ hw
    have ns : ¬stack e (addr (lw m a + i)) := by
      have := h.within_work (lw m a - a.work + i) (by omega)
      rw [show a.work + (lw m a - a.work + i) = lw m a + i by omega] at this
      exact h.writable_not_stack this
    exact off_kept _ n1 ns n2
  · intro p lo hi
    rw [frame_kept p (by omega) hi]; exact c.saved p lo hi
  · rw [← rl left hl, ← rl right hr]; exact hout

end Setup

end Ssz.X86_64.ssz_subtree_root
