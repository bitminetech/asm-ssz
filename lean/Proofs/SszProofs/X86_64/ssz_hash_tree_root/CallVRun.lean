import SszProofs.X86_64.ssz_hash_tree_root.CallV

/-! The `call` of `ssz_value_level` at 0xb6 as a piece (`MerkleRec.call_piece` with
`ssz_value_level.equal`), and the state after it (`AfterV`). -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI)

/-- The state after `ssz_value_level` returns (offset 0xbb). -/
structure AfterV (e : Env) (m : Bytes) (a : Args) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link 0xbb
  rsp : f.regs.get .rsp = SP e
  rbx : f.regs.get .rbx = nv (a.scratch + 96)
  r13 : f.regs.get .r13 = nv (a.scratch + 160)
  r15 : f.regs.get .r15 = nv a.root
  rbp : f.regs.get .rbp = nv a.scratch
  saved : Saved e f.mem
  keep : ∀ p, ¬stack e p → ¬CtxBytes a p → ¬Within (a.scratch + 160) 96 p → f.mem.read p = m p
  ctx : CtxWords e m a f.mem
  hold : HoldsLevel f.mem.read (scrLevelAt a.scratch) (CallSite.HashTreeRootCall.topLevel m a)

theorem l_workI : listed htr 0xbb [leaI .rdx .rbp 0x100 7] = true := by decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Readable bytes are not `Ctx` or `sha` bytes. -/
theorem readable_not_ctx (hb : Big m a) (p : Val) (hp : readable m a p) : ¬CtxBytes a p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have apS := h.entry.2.2.2.2.2.1
  intro cb
  have w : Within a.scratch (scratchSize m a.scratch) p := by
    rcases cb with cb | cb <;> (unfold Within at cb ⊢; omega)
  rcases hp with hp | hp | hp
  · have a1 := apS.1; unfold Apart at a1; unfold descriptorBytes Within at hp; unfold Within at w; omega
  · exact apS.2 p hp w
  · unfold Within at hp; rcases cb with cb | cb <;> (unfold Within at cb; omega)

theorem call_value (hb : Big m a) (fl : a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64) (w : Cpu)
    (c : AtV e m a w) :
    ∃ tr f k, k ≤ 64 ∧ HPiece e m a w f tr (1 + k) ∧ AfterV e m a f := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have st := h.callV_step_eq w c
  have notCtx := h.readable_not_ctx hb
  have agree : ∀ p, readable m a p → (X86.step callV w).mem.read p = m p := fun p hp => by
    have ns := h.readable_not_stack hp
    rw [show (X86.step callV w).mem.read p = mcV w p from rfl, h.mcV_off w c p ns, c.keep p ns (notCtx p hp)]
  have cw : CtxWords e m a (X86.step callV w).mem := c.ctx.transfer (by omega) (fun p cb => by
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_writable hb p cb) s'
    exact h.mcV_off w c p ns)
  have hs := h.htr_setup hb fl _ agree cw (fun p hc => h.mcV_code hb w c p hc)
  have sp := h.sp_toNat
  have sN : slotN e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have rdm : ∀ k, k ≤ 16 → (X86.step callV w).mem.readSize .q (nv (slotN e + k)) = w.mem.readSize .q (nv (slotN e + k)) := by
    intro k hk
    rw [st]
    exact rd_over _ (slotN e + k) ((e.cpu.regs.get .rsp).toNat - 96) _ (by omega) (by omega) (by omega)
  have hslot : slotAt (mcV w) (slotN e) = topSlotRef m a.type a.value := by
    have vf : a.value < 2 ^ 64 := h.adm.argFit _ (by simp [args])
    have tf : topForm m a < 2 ^ 64 := by unfold topForm formPlace formTop; split <;> omega
    have e0 := rdm 0 (by omega)
    have e8 := rdm 8 (by omega)
    have e16 := rdm 16 (by omega)
    rw [Nat.add_zero] at e0
    rw [show nv (slotN e) = SP e from rfl] at e0
    have q8 : nv (slotN e + 8) = SP e + 8 := (ofNat_add_lit _ _).symm
    have q16 : nv (slotN e + 16) = SP e + 0x10 := (ofNat_add_lit _ _).symm
    unfold slotAt slotP Layout.slotB slotForm topSlotRef
    rw [u64_of_read _ _ _ (by omega) vf (e0.trans c.slot.p),
      u64_of_read _ _ _ (by omega) vf (e8.trans (by rw [q8]; exact c.slot.b)),
      u64_of_read _ _ _ (by omega) tf (e16.trans (by rw [q16]; exact c.slot.form))]
    rfl
  obtain ⟨ent, res, incl, inclW⟩ := CallSite.HashTreeRootCall.valueLevel_call h.entry hs hb hslot
  have t := h.adm.valid.text
  have ze := zero_end
  have zfit : e.link.base.toNat + zeroHashesOffset + 2080 ≤ 2 ^ 64 := by omega
  have hzero : ctxZero (mcV w) (CallSite.HashTreeRootCall.ctxOf a) = e.link.base.toNat + zeroHashesOffset := by
    unfold ctxZero CallSite.HashTreeRootCall.ctxOf scrCtx
    exact u64_of_read _ _ _ (by omega) (by omega) cw.zero
  have zcode : ∀ p, Within (ctxZero (mcV w) (CallSite.HashTreeRootCall.ctxOf a)) (65 * 32) p → code e.link p := by
    intro p hp
    rw [hzero] at hp
    unfold Within at hp
    left
    rw [BitVec.toNat_sub]
    have bl := e.link.base.isLt
    rw [show 2 ^ 64 - e.link.base.toNat + p.toNat = (p.toNat - e.link.base.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have sN' : (SP e).toNat = slotN e := sp
  -- the callee's readable and writable bytes, from the caller's
  have rdOk : ∀ p, Ssz.Contract.ValueLevel.readable (mcV w) (CallSite.HashTreeRootCall.vlArgs m a (slotN e)) p →
      readable m a p ∨ writable m a p ∨ Within (slotN e) 32 p ∨ code e.link p := by
    intro p hp
    rcases incl p hp with q | q | q | q
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr (zcode p q)))
  have slotStack : ∀ p, Within (slotN e) 32 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have g (q : GPR) (hq : q ≠ .rsp) : (cenvV e w).cpu.regs.get q = w.regs.get q := by
    show (X86.step callV w).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have code_same : ∀ p, code e.link p → (X86.step callV w).mem.read p = e.cpu.mem.read p :=
    fun p hc => h.mcV_code hb w c p hc
  have adm : Admissible value_level (ssz_value_level.args (CallSite.HashTreeRootCall.vlArgs m a (slotN e)))
      (Ssz.Contract.ValueLevel.readable (mcV w) (CallSite.HashTreeRootCall.vlArgs m a (slotN e)))
      (Ssz.Contract.ValueLevel.writable (mcV w) (CallSite.HashTreeRootCall.vlArgs m a (slotN e))) (cenvV e w) (mcV w) := by
    obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
    exact {
      valid := h.adm.valid
      loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
      live := by show (X86.step callV w).ms = none; rw [st]; exact c.live
      pc := by show (X86.step callV w).rip = _; rw [st]; rfl
      memory := fun _ => rfl
      argCount := by simp [ssz_value_level.args]
      argFit := by
        have rl : (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root < 2 ^ 64 := by
          have := rA; unfold rootAddr at this; omega
        intro x hx
        simp only [ssz_value_level.args, CallSite.HashTreeRootCall.vlArgs, CallSite.HashTreeRootCall.ctxOf, scrCtx,
          scrLevelAt, scrLevel, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      argValues := by
        intro i hi
        match i, hi with
        | 0, _ => show (cenvV e w).cpu.regs.get .rdi = nv (a.scratch + scrCtx); rw [g _ (by decide), c.rdi]; rfl
        | 1, _ => show (cenvV e w).cpu.regs.get .rsi = nv (rootAddr m a); rw [g _ (by decide), c.rsi]
        | 2, _ => show (cenvV e w).cpu.regs.get .rdx = nv (slotN e); rw [g _ (by decide), c.rdx]; rfl
        | 3, _ => show (cenvV e w).cpu.regs.get .rcx = nv (a.scratch + scrLevel); rw [g _ (by decide), c.rcx]; rfl
      direction := by show (X86.step callV w).flags.df = false; rw [st]; exact c.df
      aligned := by rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
      stackFits := by rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]; show 8 ≤ _ ∧ _; omega
      returnCanonical := by
        show canonical ((X86.step callV w).mem.readSize .q ((X86.step callV w).regs.get .rsp)) = true
        rw [st]; simp only [Regs.get_set_same]; rw [load_store]
        exact pcOf_canonical htr member e.link h.adm.valid _ (by rw [size_eq]; decide)
      stackApart := by
        intro p hp
        have cs' := h.cstackV_sub w c p hp
        have pr := (h.cstackV_iff w c p).mp hp
        refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
        rcases rdOk p rd with q | q | q | q
        · exact h.readable_not_stack q cs'
        · exact h.writable_not_stack q cs'
        · unfold Within at q; omega
        · exact h.code_not_stack q cs'
      dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
      codePerm := h.adm.codePerm
      stackPerm := fun p hp => h.adm.stackPerm p (h.cstackV_sub w c p hp)
      readPerm := fun p rd => by
        rcases rdOk p rd with q | q | q | q
        · exact h.adm.readPerm p q
        · exact (h.adm.writePerm p q).1
        · exact (h.adm.stackPerm p (slotStack p q)).1
        · exact (h.adm.codePerm p q).1
      writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_value_level.equal _ _ ent
  have text0 : TextLoaded e.link w.mem := h.adm.loaded.text.frame (fun p hp => by
    have cd : code e.link p := Or.inl hp
    have nc : ¬CtxBytes a p := fun cb => h.adm.dataApart p (h.ctx_writable hb p cb) cd
    rw [c.keep p (h.code_not_stack cd) nc, h.adm.memory])
  have fetched := fetch_listed htr member e.link 0xb6 callV l_callV w c.rip c.live text0
  have ra : (cenvV e w).cpu.mem.readSize .q ((cenvV e w).cpu.regs.get .rsp) = pcAt e.link 0xbb := by
    show (X86.step callV w).mem.readSize .q ((X86.step callV w).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvV e w).cpu.mem.readSize .q ((cenvV e w).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed htr member e.link 0xbb (leaI .rdx .rbp 0x100 7) l_workI {t with ms := none}
      (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp96 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
    unfold SP; rw [← h.rsp_sub 88 (by omega), ← h.rsp_sub 96 (by omega)]; bv_omega
  have hR : ((cenvV e w).cpu.regs.get .rsp).toNat + 8 + 96 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link w callV = some "ssz_value_level" := by
    simp only [callName, callV]
    rw [c.rip, callV_target]; exact congrArg some (ssz_child_level.calleeName_vl e.link h.adm.valid)
  obtain ⟨trace, f, run, P, hr, ex, G, R, fl', ft⟩ := call_piece (N := 4256) (Al := Allowed e m a) (C := CallOk)
    (spec := Ssz.Contract.ValueLevel.spec) eq c.live fetched rfl (cenvV e w) rfl rfl ⟨adm, rfl⟩ notRet
    (by rw [callV, accessOf_call])
    (fun j hj => by
      rw [c.rsp, sp96, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [c.rsp, h.depth_sp]; omega)
    (h.cstackV_sub w c) (Nat.le_refl _)
    (depC_of hR (by rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]; show 8 ≤ _; omega) (by show 96 + 8 ≤ 4256; omega) r.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p ∨ code e.link p
      rcases rdOk p hp with q | q | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact absurd (slotStack p q) ns
      · exact Or.inr (Or.inr q))
    (fun p hp _ => ⟨inclW p hp, Or.inr (Or.inl (inclW p hp))⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ spec.callees; simp [spec])
    (fun c' hc => by simp [Ssz.Contract.ValueLevel.spec] at hc)
  have stepsle : trace.length ≤ 64 := by
    have := G.steps; rw [hr] at this; exact this
  have after_eq : ∀ p, ¬Ssz.Contract.ValueLevel.writable (mcV w) (CallSite.HashTreeRootCall.vlArgs m a (slotN e)) p →
      ¬stack (cenvV e w) p → f.mem.read p = mcV w p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have notLv : ∀ p, ¬Within (a.scratch + 160) 96 p →
      ¬Ssz.Contract.ValueLevel.writable (mcV w) (CallSite.HashTreeRootCall.vlArgs m a (slotN e)) p := fun p n q => n q
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvV e w) p := fun p n c' => n (h.cstackV_sub w c p c')
  have gr (q : GPR) (hq : q ∈ calleeSaved) (v : Val) (hv : w.regs.get q = v) : f.regs.get q = v := by
    rw [R.2.2.1 q hq]
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [g q this, hv]
  have gres := G.result
  rw [hr] at gres
  obtain ⟨_, hhold⟩ := res _ _ gres
  refine ⟨_, f, trace.length, stepsle, P, ⟨fl', ft, R.2.2.2, by rw [R.1, ra], ?_,
    gr .rbx (by simp [calleeSaved]) _ c.rbx, gr .r13 (by simp [calleeSaved]) _ c.r13,
    gr .r15 (by simp [calleeSaved]) _ c.r15, gr .rbp (by simp [calleeSaved]) _ c.rbp, ?_, ?_, ?_, hhold⟩⟩
  · rw [R.2.1, h.cenvV_rsp w c]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 96 + 8 = _; omega)
  · intro p lo hi
    have st' := h.stack_frame p (by omega) hi
    have ns' : ¬stack (cenvV e w) p := fun cs' => by rw [h.cstackV_iff w c] at cs'; omega
    have nw : ¬Ssz.Contract.ValueLevel.writable (mcV w) (CallSite.HashTreeRootCall.vlArgs m a (slotN e)) p :=
      fun q => h.writable_not_stack (inclW p q) st'
    rw [after_eq p nw ns', h.mcV_eq w c p (by omega)]
    exact c.saved p lo hi
  · intro p ns nc nl
    rw [after_eq p (notLv p nl) (cs_ns p ns), h.mcV_off w c p ns]
    exact c.keep p ns nc
  · apply c.ctx.transfer (by omega)
    intro p cb
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_writable hb p cb) s'
    have nl : ¬Within (a.scratch + 160) 96 p := fun q => by
      unfold Within at q; rcases cb with cb | cb <;> (unfold Within at cb; omega)
    rw [after_eq p (notLv p nl) (cs_ns p ns), h.mcV_off w c p ns]

end Setup

end Ssz.X86_64.ssz_hash_tree_root
