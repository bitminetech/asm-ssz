import SszProofs.X86_64.ssz_subtree_root.PubHash

/-! `leaf_call` of `ssz_subtree_root` with the callee's trace, `Exec`, entry, admissible entry,
the call memory's `LeafSetup` and frame, and the callee's result exposed, for the two-run proof.
Same proof as `Setup.leaf_call`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem leaf_call_x (T : Nat) (bL sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat) (hL : LeafOk m a N T bL sbL)
    (u : Cpu) (c : Core e m a u) (pc : u.rip = pcAt e.link 0xf1) (kk : Nat) (hk : kk < mm m a)
    (rdi : u.regs.get .rdi = nv a.ctx) (rsi : u.regs.get .rsi = nv a.level) (rdx : u.regs.get .rdx = nv (xW e))
    (rcx : u.regs.get .rcx = nv (lw m a)) (r8 : u.regs.get .r8 = nv (hN m a))
    (sx : u.mem.readSize .q (fs e 0x20) = nv (lo0 m a + kk)) :
    ∃ trace f b, trace.length ≤ T ∧
      SPiece e m a N u f ((u.rip, call 0xfffffffffffffd5a) :: trace) (1 + trace.length) ∧
      bL (fun p => (X86.step (call 0xfffffffffffffd5a) u).mem.read p) (leafArgs m a (xW e)) = b ∧
      Exec (cenvC e (call 0xfffffffffffffd5a) u b) f (project (cenvC e (call 0xfffffffffffffd5a) u b) f trace) ∧
      (Leaf.machineAt bL).admissible (cenvC e (call 0xfffffffffffffd5a) u b)
        (fun p => (X86.step (call 0xfffffffffffffd5a) u).mem.read p) (leafArgs m a (xW e)) ∧
      Ssz.Contract.LevelLeaf.entry (fun p => (X86.step (call 0xfffffffffffffd5a) u).mem.read p) (leafArgs m a (xW e)) ∧
      LeafSetup m (fun p => (X86.step (call 0xfffffffffffffd5a) u).mem.read p) a (xW e) kk ∧
      (X86.step (call 0xfffffffffffffd5a) u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128) ∧
      (∀ p : Val, (p.toNat < (e.cpu.regs.get .rsp).toNat - 128 ∨ (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) →
        (X86.step (call 0xfffffffffffffd5a) u).mem.read p = u.mem.read p) ∧
      (∀ p, ¬Ssz.Contract.LevelLeaf.writable (fun p => (X86.step (call 0xfffffffffffffd5a) u).mem.read p)
          (leafArgs m a (xW e)) p → ¬stack e p → f.mem.read p = (X86.step (call 0xfffffffffffffd5a) u).mem.read p) ∧
      Ssz.Contract.LevelLeaf.result (fun p => (X86.step (call 0xfffffffffffffd5a) u).mem.read p) (leafArgs m a (xW e))
        (f.regs.get .rax).toNat (fun p => f.mem.read p) ∧
      Core e m a f ∧ f.rip = pcAt e.link 0xf6 ∧
      (∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g) ∧
      rootAt f.mem.read (hN m a) = leafF m a (lo0 m a + kk) ∧
      (∀ F, FrOK m a u.mem F → FrOK m a f.mem F) ∧
      (∀ k, k ≤ 112 → f.mem.readSize .q (fs e k) = u.mem.readSize .q (fs e k)) ∧
      (∀ i < 8, f.mem.read (addr (a.work + i)) = u.mem.read (addr (a.work + i))) := by
  have r := h.room
  have := h.big
  have al := h.aligned
  have tgt : pcAt e.link 0xf1 + BitVec.ofNat 64 5 + 0xfffffffffffffd5a = e.link.base + BitVec.ofNat 64 level_leaf.offset := by
    unfold pcAt pcOf; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), t_callL]
  have stp := h.call_eq 0xf1 _ _ tgt (h.adm.valid.canonicalText _ (by decide +kernel)) u c.live pc c.rsp
  have hst : (X86.step (call 0xfffffffffffffd5a) u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
    rw [stp]; simp
  let mc : Bytes := fun p => (X86.step (call 0xfffffffffffffd5a) u).mem.read p
  have mc_eq : ∀ p : Val, (p.toNat < (e.cpu.regs.get .rsp).toNat - 128 ∨ (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) →
      mc p = u.mem.read p := fun p hp => by
    show (X86.step _ u).mem.read p = _
    rw [stp]; exact store_nat_outside _ _ (by omega) _ _ (by omega)
  have mc_ns : ∀ p, ¬stack e p → mc p = u.mem.read p := fun p ns =>
    mc_eq p (by have := (h.stack_iff p).not.mp ns; omega)
  have keepc : ∀ p, ¬stack e p → ¬writable m a p → (X86.step (call 0xfffffffffffffd5a) u).mem.read p = m p :=
    fun p ns nw => (mc_ns p ns).trans (c.keep p ns nw)
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have lf := h.levelFits
  have cf := h.ctxFits
  -- the call memory is a LeafSetup
  have lvc : levelAt mc a.level = levelAt u.mem.read a.level :=
    levelAt_same (fun i hi => mc_ns _ (h.readable_not_stack (h.within_level i (by omega))))
  have hb : lo0 m a + kk < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.CallSite.subtreeLeaves_lt hk
    have := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt m a.level
    have : cnt m a = (levelAt m a.level).count := rfl
    omega
  have x8 : xW e % 8 = 0 := by show ((e.cpu.regs.get .rsp).toNat - 120 + 0x20) % 8 = 0; omega
  have xF : Fits (xW e) 8 := by show (e.cpu.regs.get .rsp).toNat - 120 + 0x20 + 8 ≤ 2 ^ 64; omega
  have hs : LeafSetup m mc a (xW e) kk := by
    refine ⟨fun p rd nw => keepc p (h.readable_not_stack rd) nw, by rw [lvc]; exact c.walk, x8, xF,
      ?_, ⟨hb, ?_⟩, hk, fun hm => ?_⟩
    · -- the index word is apart from the work area
      show Apart ((e.cpu.regs.get .rsp).toNat - 120 + 0x20) 8 a.work (workSize m a.work)
      unfold Apart
      by_contra q
      have w := h.within_work ((max (a.work) ((e.cpu.regs.get .rsp).toNat - 120 + 0x20)) - a.work) (by omega)
      apply h.writable_not_stack w
      rw [show a.work + (max a.work ((e.cpu.regs.get .rsp).toNat - 120 + 0x20) - a.work) =
        max a.work ((e.cpu.regs.get .rsp).toNat - 120 + 0x20) by omega]
      apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
    · show u64At mc (xW e) = _
      rw [show u64At mc (xW e) = u64At u.mem.read (xW e) from
        u64At_same (fun i hi => mc_eq (addr (xW e + i)) (by
          show (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x20 + i)).toNat < _ ∨ _
          rw [toNat_ofNat_lt (by omega)]; omega))]
      exact ssz_level_root.u64_of_read _ _ _ hb sx
    · obtain ⟨h1, h2⟩ := c.lwsz hm
      have l8 := h.lws_ge hm c.lt
      refine ⟨h1, ?_⟩
      show u64At mc (lw m a) = lws m a
      rw [← h2]
      apply u64At_same
      intro i hi
      have := h.within_work (lw m a - a.work + i) (by omega)
      rw [show a.work + (lw m a - a.work + i) = lw m a + i by omega] at this
      exact mc_ns _ (h.writable_not_stack this)
  obtain ⟨ent, res, incl, inclW⟩ := levelLeaf_call h.entry hs
  obtain ⟨eqL, hbL, hTL⟩ := hL _ _ _ hs
  generalize hbdef : bL mc (leafArgs m a (xW e)) = b at hbL
  have code_same : ∀ p, code e.link p → (X86.step (call 0xfffffffffffffd5a) u).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    rw [keepc p ns (fun w => h.adm.dataApart p w hc), h.adm.memory]
  have x_stack : ∀ p, Within (xW e) 8 p → stack e p := fun p hp => by
    unfold Within xW at hp; exact h.stack_frame p (by omega) (by omega)
  have x_not : ∀ p, Within (xW e) 8 p → ¬stack (cenvC e (call 0xfffffffffffffd5a) u b) p := fun p hp hs' => by
    rw [h.cstackC_iff _ u b (by omega) hst] at hs'; unfold Within xW at hp; omega
  have adm : Admissible level_leaf (Leaf.args (leafArgs m a (xW e)))
      (Ssz.Contract.LevelLeaf.readable mc (leafArgs m a (xW e)))
      (Ssz.Contract.LevelLeaf.writable mc (leafArgs m a (xW e))) (cenvC e (call 0xfffffffffffffd5a) u b) mc := {
    valid := h.adm.valid
    loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
    live := by show (X86.step _ u).ms = none; rw [stp]; exact c.live
    pc := by show (X86.step _ u).rip = _; rw [stp]; rfl
    memory := fun _ => rfl
    argCount := by simp [Leaf.args]
    argFit := by
      intro x hx
      simp only [Leaf.args, leafArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · unfold xW; omega
      · show lw m a < 2 ^ 64; have := h.wend; omega
      · show hN m a < 2 ^ 64; omega
    argValues := by
      intro i hi
      have g (q : GPR) (hq : q ≠ .rsp) : (cenvC e (call 0xfffffffffffffd5a) u b).cpu.regs.get q = u.regs.get q := by
        show (X86.step _ u).regs.get q = _; rw [stp]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
      match i, hi with
      | 0, _ => show (cenvC e _ u b).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), rdi]
      | 1, _ => show (cenvC e _ u b).cpu.regs.get .rsi = nv a.level; rw [g _ (by decide), rsi]
      | 2, _ => show (cenvC e _ u b).cpu.regs.get .rdx = nv (xW e); rw [g _ (by decide), rdx]
      | 3, _ => show (cenvC e _ u b).cpu.regs.get .rcx = nv (lw m a); rw [g _ (by decide), rcx]
      | 4, _ => show (cenvC e _ u b).cpu.regs.get .r8 = nv (hN m a); rw [g _ (by decide), r8]
    direction := by show (X86.step _ u).flags.df = false; rw [stp]; exact c.df
    aligned := by rw [h.cenvC_rsp _ u b hst, toNat_ofNat_lt (by omega)]; omega
    stackFits := by rw [h.cenvC_rsp _ u b hst, toNat_ofNat_lt (by omega)]; show b ≤ _ ∧ _; omega
    returnCanonical := by
      show canonical ((X86.step _ u).mem.readSize .q ((X86.step _ u).regs.get .rsp)) = true
      rw [stp]; simp only [Regs.get_set_same]; rw [load_store]
      exact st_canonical e.link h.adm.valid _ (by decide)
    stackApart := by
      intro p hp
      have cs' := h.cstackC_sub _ u b (by omega) hst p hp
      refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
      rcases incl p rd with r1 | r1
      · exact h.readable_not_stack r1 cs'
      · exact x_not p r1 hp
    dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstackC_sub _ u b (by omega) hst p hp)
    readPerm := fun p rd => (incl p rd).elim (h.adm.readPerm p) (fun w => (h.adm.stackPerm p (x_stack p w)).1)
    writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }
  have fetched := fetch_listed st member e.link 0xf1 _ l_callL u pc c.live (h.text_core c)
  have ra : (cenvC e (call 0xfffffffffffffd5a) u b).cpu.mem.readSize .q
      ((cenvC e (call 0xfffffffffffffd5a) u b).cpu.regs.get .rsp) = pcAt e.link 0xf6 := by
    show (X86.step _ u).mem.readSize .q ((X86.step _ u).regs.get .rsp) = _
    rw [stp]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvC e (call 0xfffffffffffffd5a) u b).cpu.mem.readSize .q
      ((cenvC e (call 0xfffffffffffffd5a) u b).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ i, fetchLinked e.link t = some i → Crypto.X86_64.isReturn i = false := by
    intro t tr tt i fi
    have f2 := fetch_listed st member e.link 0xf6 (stI .rsp 0x38 0 9) l_j0 {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fi
    cases fi; rfl
  have sp8 : SP e - 8 = e.cpu.regs.get .rsp - 128 := by
    unfold SP; rw [← h.rsp_sub 120 (by omega)]; bv_omega
  have hR' : ((cenvC e (call 0xfffffffffffffd5a) u b).cpu.regs.get .rsp).toNat + 8 + 128 =
      (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvC_rsp _ u b hst, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link u (call 0xfffffffffffffd5a) = some "ssz_level_leaf" := by
    simp only [callName, call]
    rw [pc, tgt, calleeName_ll e.link h.adm.valid]
  have eqL' : LocalCall.EqualAt (withBC Ssz.Contract.LevelLeaf.spec bL) .x86_64 sbL (Leaf.machineAt bL) mc
      (leafArgs m a (xW e)) := eqL
  obtain ⟨trace, f, run, P, hrun, ex, G, R, fl, ft⟩ := call_piece (N := N) (Al := Allowed m a) (C := CallOk)
    (spec := withBC Ssz.Contract.LevelLeaf.spec bL) eqL' c.live fetched rfl (cenvC e (call 0xfffffffffffffd5a) u b) rfl rfl
    ⟨adm, hbdef.symm⟩ notRet
    (by rw [call, accessOf_call])
    (fun i hi => by rw [c.rsp, sp8]; exact h.stack_sub 128 (by decide) i hi)
    (by rw [c.rsp]; exact h.dsp)
    (h.cstackC_sub _ u b (by omega) hst) (by show bL mc _ ≤ b; omega)
    (depC_of hR' (by rw [h.cenvC_rsp _ u b hst, toNat_ofNat_lt (by omega)]; show b ≤ _; omega)
      (by show 128 + b ≤ N; omega) r.2)
    (fun p hp ns => (incl p hp).elim (fun q => Or.inl q) (fun q => absurd (x_stack p q) ns))
    (fun p hp _ => ⟨inclW p hp, Or.inr (inclW p hp)⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ closure; simp [closure])
    (fun c' hc => hc)
  have stepsle : trace.length ≤ T := by
    have := G.steps; rw [hrun] at this; exact Nat.le_trans this hTL
  have after_eq : ∀ p, ¬Ssz.Contract.LevelLeaf.writable mc (leafArgs m a (xW e)) p →
      ¬stack (cenvC e (call 0xfffffffffffffd5a) u b) p → f.mem.read p = mc p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hrun] at this; exact this
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvC e (call 0xfffffffffffffd5a) u b) p := fun p n c' =>
    n (h.cstackC_sub _ u b (by omega) hst p c')
  have frame_kept : ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
      f.mem.read p = u.mem.read p := by
    intro p lo hi
    have ns' : ¬stack (cenvC e _ u b) p := fun cs' => by
      rw [h.cstackC_iff _ u b (by omega) hst] at cs'; omega
    have nw : ¬Ssz.Contract.LevelLeaf.writable mc (leafArgs m a (xW e)) p := fun w =>
      h.writable_not_stack (inclW p w) (h.stack_frame p (by omega) hi)
    rw [after_eq p nw ns', mc_eq p (by omega)]
  have slot_kept : ∀ k, k ≤ 112 → f.mem.readSize .q (fs e k) = u.mem.readSize .q (fs e k) := by
    intro k hk
    apply load_congr
    intro i hi
    rw [show fs e k + BitVec.ofNat 64 i = nv ((e.cpu.regs.get .rsp).toNat - 120 + k + i) by
      unfold fs; rw [← BitVec.ofNat_add]]
    exact frame_kept _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  have g (q : GPR) (hq : q ∈ calleeSaved) : f.regs.get q = u.regs.get q := by
    rw [R.2.2.1 q hq]
    show (X86.step _ u).regs.get q = _
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [stp]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]
  have gr := G.result
  rw [hrun] at gr
  obtain ⟨_, hout, hwalk, hws⟩ := res _ _ gr
  have wl : Apart a.work (workSize m a.work) a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.1
  have lS : ApartFromShared m a.ctx a.desc a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sh : shaInput mc a.ctx = shaInput m a.ctx := shaInput_agree (kept_agree h.entry hs.keep).1
  have modeEq : (Ssz.Contract.LevelLeaf.L mc (leafArgs m a (xW e))).mode = (L m a).mode := by
    have q1 := (Ssz.Proofs.Reference.SubtreeContract.walkOf_same m _ _ hs.walk).1
    have q2 := (Ssz.Proofs.Reference.SubtreeContract.walkOf_same m _ _ h.entry.2.1.2).1
    show (levelAt mc a.level).mode = _
    rw [q1, q2]
  have lvl64 : SameBytes mc (fun p => f.mem.read p) a.level 64 := by
    intro i hi
    have hw : Within a.level 96 (addr (a.level + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    have ns := h.readable_not_stack (h.within_level i (by omega))
    obtain ⟨_, _, l3, _⟩ := lS
    unfold Apart levelSize at wl
    unfold Apart levelSize at l3
    refine after_eq _ (fun w => ?_) (cs_ns _ ns)
    rcases w with w | ⟨hm', w⟩ | w | w
    · have w' : Within (hN m a) 32 (addr (a.level + i)) := w
      unfold Within at w'; rw [toNat_ofNat_lt (by omega)] at w'; omega
    · have w' : Within (lw m a) (workSize mc (lw m a)) (addr (a.level + i)) := w
      have ws' : workSize mc (lw m a) = lws m a := (hs.lwSize (by rw [← modeEq]; exact hm')).2
      rw [ws'] at w'
      unfold Within at w'; rw [toNat_ofNat_lt (by omega)] at w'; omega
    · have w' : walkBytes a.level (addr (a.level + i)) := w
      unfold walkBytes Within at w'; rw [toNat_ofNat_lt (by omega)] at w'; omega
    · have w' : shaInput mc a.ctx (addr (a.level + i)) := w
      rw [sh] at w'; unfold shaInput Within at w'; rw [toNat_ofNat_lt (by omega)] at w'; omega
  rw [hrun] at ex
  refine ⟨trace, f, b, stepsle, P, rfl, ex, ⟨adm, hbdef.symm⟩, ent, hs, hst, mc_eq,
    fun p n1 n2 => after_eq p n1 (cs_ns p n2), gr, ⟨fl, R.2.2.2, ?_, by rw [g .rbx (by simp [calleeSaved]), c.rbx],
    by rw [g .r12 (by simp [calleeSaved]), c.r12], by rw [g .r13 (by simp [calleeSaved]), c.r13],
    by rw [g .r14 (by simp [calleeSaved]), c.r14], by rw [g .r15 (by simp [calleeSaved]), c.r15],
    by rw [slot_kept 0 (by omega)]; exact c.sLo, by rw [slot_kept 8 (by omega)]; exact c.sDp,
    by rw [slot_kept 16 (by omega)]; exact c.sOut, by rw [slot_kept 0x18 (by omega)]; exact c.sM,
    by rw [slot_kept 0x30 (by omega)]; exact c.sLw, ?_, hwalk lvl64, ?_, ?_, c.lt⟩,
    by rw [R.1, ra], g, hout, ?_, slot_kept, ?_⟩
  · rw [R.2.1, h.cenvC_rsp _ u b hst]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 128 + 8 = _; omega)
  · intro p ns nw
    rw [after_eq p (fun w => nw (inclW p w)) (cs_ns p ns), mc_ns p ns]
    exact c.keep p ns nw
  · intro hm
    obtain ⟨h1, h2⟩ := hs.lwSize hm
    exact ⟨h1, (hws hm).trans h2⟩
  · intro p lo hi
    rw [frame_kept p (by omega) hi]; exact c.saved p lo hi
  · intro F fr j hj
    rw [← fr j hj]
    unfold rootAt bytesAt
    rw [List.map_congr_left (fun t ht => by
      have tt := List.mem_range.mp ht
      show (⟨f.mem.read (addr (subtreeSlotAt a.work j + t))⟩ : UInt8) = ⟨u.mem.read (addr (subtreeSlotAt a.work j + t))⟩
      have hb' : subtreeSlotAt a.work j + t < hN m a := by unfold subtreeSlotAt; rw [ws2]; omega
      have hw := h.within_work (subtreeSlotAt a.work j + t - a.work) (by unfold subtreeSlotAt at hb' ⊢; omega)
      rw [show a.work + (subtreeSlotAt a.work j + t - a.work) = subtreeSlotAt a.work j + t by
        unfold subtreeSlotAt; omega] at hw
      have ns := h.writable_not_stack hw
      rw [after_eq _ (h.slot_not_leafW hs _ ⟨by rw [toNat_ofNat_lt (by omega)]; unfold subtreeSlotAt; omega,
        by rw [toNat_ofNat_lt (by omega)]; exact hb'⟩) (cs_ns _ ns), mc_ns _ ns])]
    rfl

  · intro i hi
    have hw := h.within_work i (by omega)
    have ns := h.writable_not_stack hw
    rw [after_eq _ (h.slot_not_leafW hs _ ⟨by rw [toNat_ofNat_lt (by omega)]; omega,
      by rw [toNat_ofNat_lt (by omega)]; omega⟩) (cs_ns _ ns), mc_ns _ ns]

end Setup

end Ssz.X86_64.ssz_subtree_root
