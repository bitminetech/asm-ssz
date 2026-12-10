import SszProofs.X86_64.ssz_hash_tree_root.CallR
import SszProofs.X86_64.MerkleRecMain
import SszProofs.X86_64.ssz_level_leaf.CallRRun

/-! The `call` of `ssz_level_root` at 0xd8 as a piece (`MerkleRec.call_piece` with the
tight-bound `EqualAt` of `MerkleRec.root_tight`), and the state after it (`AfterR`). The
callee's stack region is `[R - 88 - b, R - 88)` with `b = MerkleRec.bRoot ≤ 5696`.

The `ssz_level_root` entry asks the zero roots to start at a multiple of 8; they start at
`link.base + 0x2620`, so this step takes `link.base % 8 = 0` as a hypothesis (`Admissible`
does not give it). -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI zeroD)

/-- The arguments of the call. -/
abbrev la (m : Bytes) (a : Args) : Ssz.Contract.LevelRoot.Args := CallSite.HashTreeRootCall.lrArgs m a

/-- The callee environment of the call at 0xd8. -/
def cenvR (e : Env) (x : Cpu) (b : Nat) : Env := ⟨e.link, X86.step callR x, e.authority, b⟩

abbrev mcR (x : Cpu) : Bytes := fun p => (X86.step callR x).mem.read p

/-- The nesting of the root type. -/
abbrev lvTop (m : Bytes) (a : Args) : Nat := CallSite.Measure.levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root

/-- The step bound of `ssz_level_root` at the nesting of the root type. -/
def topSteps (m : Bytes) (a : Args) : Nat :=
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP MerkleRec.cst MerkleRec.K (lvTop m a)

/-- The tight root bound for a nesting of at most 12. -/
theorem bRoot_le (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) (ent : Ssz.Contract.LevelRoot.entry m a) :
    MerkleRec.bRoot m a ≤ 5696 := by
  have h := (Ssz.Proofs.Reference.CallSite.Bounds.root_extra ent).2.2.2
  have h12 : Builder.maxLevels = 12 := rfl
  have : MerkleRec.rootLv m a ≤ 12 := by unfold MerkleRec.rootLv; rw [← h12]; exact h
  unfold MerkleRec.bRoot MerkleRec.tR
  omega

/-- The state after `ssz_level_root` returns (offset 0xdd). -/
structure AfterR (e : Env) (m : Bytes) (a : Args) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link 0xdd
  rsp : f.regs.get .rsp = SP e
  saved : Saved e f.mem
  keep : ∀ p, ¬stack e p → ¬writable m a p → f.mem.read p = m p
  res : result m a 0 f.mem.read

theorem l_zeroI : listed htr 0xdd [zeroD] = true := l_zero

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem pre_writable (hb : Big m a) (p : Val) (hp : PreBytes a p) : writable m a p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  right; show Within a.scratch (scratchSize m a.scratch) p
  rcases hp with (hp | hp) | hp | hp <;> (unfold Within at hp ⊢; omega)

theorem callR_step_eq (x : Cpu) (c : AtR e m a x) :
    X86.step callR x = {x with regs := x.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 96)), mem := x.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 96)) (pcAt e.link 0xdd), rip := e.link.base + BitVec.ofNat 64 level_root.offset} := by
  have r := h.room
  have tgt := callR_target e.link
  have st := call_step x c.live 0xfffffffffffffac3 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : x.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 88 (by omega), ← h.rsp_sub 96 (by omega)]; bv_omega
  rw [callR, st, r8, c.rip, tgt, pcOf_next]

theorem cenvR_rsp (x : Cpu) (c : AtR e m a x) (b : Nat) :
    (cenvR e x b).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
  show (X86.step callR x).regs.get .rsp = _
  rw [h.callR_step_eq x c]; simp

theorem cstackR_iff (x : Cpu) (c : AtR e m a x) (b : Nat) (hb : b ≤ 5696) (p : Address) :
    stack (cenvR e x b) p ↔ (e.cpu.regs.get .rsp).toNat - 88 - b ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88 := by
  have r := h.room
  have hr : ((cenvR e x b).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 96 := by
    rw [h.cenvR_rsp x c, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvR e x b) (by rw [hr]; show b ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvR e x b).bound = b from rfl]
  constructor <;> intro q <;> omega

theorem cstackR_sub (x : Cpu) (c : AtR e m a x) (b : Nat) (hb : b ≤ 5696) (p : Address)
    (hp : stack (cenvR e x b) p) : stack e p := by
  have := h.room
  rw [h.cstackR_iff x c b hb] at hp; exact h.stack_frame p (by omega) (by omega)

theorem mcR_off (x : Cpu) (c : AtR e m a x) (p : Val) (ns : ¬stack e p) : mcR x p = x.mem.read p := by
  have r := h.room
  have hp := (h.stack_iff p).not.mp ns
  show (X86.step callR x).mem.read p = _
  rw [h.callR_step_eq x c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcR_saved (x : Cpu) (c : AtR e m a x) (p : Val)
    (lo : (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat) : mcR x p = x.mem.read p := by
  have r := h.room
  show (X86.step callR x).mem.read p = _
  rw [h.callR_step_eq x c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem call_root (hb : Big m a) (fl : a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64)
    (ba : e.link.base.toNat % 8 = 0) (x : Cpu) (c : AtR e m a x) :
    ∃ tr f k, k ≤ topSteps m a ∧ HPiece e m a x f tr (1 + k) ∧ AfterR e m a f := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have st := h.callR_step_eq x c
  have t := h.adm.valid.text
  have ze := zero_end
  have notPre : ∀ p, readable m a p → ¬PreBytes a p := fun p hp q => by
    rcases q with q | q | q
    · exact h.readable_not_ctx hb p hp q
    · have apS := h.entry.2.2.2.2.2.1
      rcases hp with hp | hp | hp
      · have a1 := apS.1; unfold Apart at a1; unfold descriptorBytes Within at hp; unfold Within at q; omega
      · exact apS.2 p hp (by unfold Within at q ⊢; omega)
      · unfold Within at hp q; omega
    · have apS := h.entry.2.2.2.2.2.1
      rcases hp with hp | hp | hp
      · have a1 := apS.1; unfold Apart at a1; unfold descriptorBytes Within at hp; unfold Within at q; omega
      · exact apS.2 p hp (by unfold Within at q ⊢; omega)
      · unfold Within at hp q; omega
  have agree : ∀ p, readable m a p → (X86.step callR x).mem.read p = m p := fun p hp => by
    have ns := h.readable_not_stack hp
    rw [show (X86.step callR x).mem.read p = mcR x p from rfl, h.mcR_off x c p ns, c.keep p ns (notPre p hp)]
  have cw : CtxWords e m a (X86.step callR x).mem := c.ctx.transfer (by omega) (fun p cb => by
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_writable hb p cb) s'
    exact h.mcR_off x c p ns)
  have code_same : ∀ p, code e.link p → (X86.step callR x).mem.read p = e.cpu.mem.read p := fun p hc => by
    have ns := h.code_not_stack hc
    have np : ¬PreBytes a p := fun q => h.adm.dataApart p (h.pre_writable hb p q) hc
    rw [show (X86.step callR x).mem.read p = mcR x p from rfl, h.mcR_off x c p ns, c.keep p ns np, h.adm.memory]
  have hs := h.htr_setup hb fl _ agree cw code_same
  have nsS : ∀ i, i < 2 ^ 64 - a.scratch → a.scratch + i < a.scratch + scratchSize m a.scratch →
      ¬stack e (addr (a.scratch + i)) := fun i _ hi st' =>
    h.writable_not_stack (h.scr_w _ (by omega) hi) st'
  have hlev : HoldsLevel (mcR x) (scrLevelAt a.scratch) (CallSite.HashTreeRootCall.topLevel m a) :=
    ssz_level_leaf.holdsLevel_same c.hold (fun i hi => by
      unfold scrLevelAt scrLevel
      exact h.mcR_off x c _ (nsS (160 + i) (by omega) (by omega) |> fun q => by rw [← Nat.add_assoc] at q; exact q))
  have hwork : HoldsU64 (mcR x) (scrWorkAt a.scratch) (scrWorkSize (scratchSize m a.scratch)) :=
    ssz_level_leaf.holdsU64_same c.work (fun i hi => by
      unfold scrWorkAt scrWork
      exact h.mcR_off x c _ (nsS (256 + i) (by omega) (by omega) |> fun q => by rw [← Nat.add_assoc] at q; exact q))
  have hzero : ctxZero (mcR x) (CallSite.HashTreeRootCall.ctxOf a) = e.link.base.toNat + zeroHashesOffset := by
    unfold ctxZero CallSite.HashTreeRootCall.ctxOf scrCtx
    exact u64_of_read _ _ _ (by omega) (by omega) cw.zero
  have zal : ctxZero (mcR x) (CallSite.HashTreeRootCall.ctxOf a) % 8 = 0 := by
    rw [hzero]; have : zeroHashesOffset % 8 = 0 := by decide
    omega
  obtain ⟨ent, res, incl, inclW⟩ := CallSite.HashTreeRootCall.levelRoot_call h.entry hs hb hlev hwork zal
  have F := CallSite.HashTreeRootCall.facts h.entry hs
  generalize hB : MerkleRec.bRoot (mcR x) (la m a) = b
  have bl : b ≤ 5696 := by rw [← hB]; exact bRoot_le _ _ ent
  have eq := MerkleRec.root_tight _ _ ent
  have zcode : ∀ p, Within (ctxZero (mcR x) (CallSite.HashTreeRootCall.ctxOf a)) (65 * 32) p → code e.link p := by
    intro p hp
    rw [hzero] at hp
    unfold Within at hp
    left
    rw [BitVec.toNat_sub]
    have bl := e.link.base.isLt
    rw [show 2 ^ 64 - e.link.base.toNat + p.toNat = (p.toNat - e.link.base.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have g (q : GPR) (hq : q ≠ .rsp) : (cenvR e x b).cpu.regs.get q = x.regs.get q := by
    show (X86.step callR x).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have rf : a.root + 32 ≤ 2 ^ 64 := h.entry.2.2.1.2
  have adm : Admissible level_root (Root.args (la m a)) (Ssz.Contract.LevelRoot.readable (mcR x) (la m a))
      (Ssz.Contract.LevelRoot.writable (mcR x) (la m a)) (cenvR e x b) (mcR x) := {
      valid := h.adm.valid
      loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
      live := by show (X86.step callR x).ms = none; rw [st]; exact c.live
      pc := by show (X86.step callR x).rip = _; rw [st]; rfl
      memory := fun _ => rfl
      argCount := by simp [Root.args]
      argFit := by
        intro y hy
        simp only [Root.args, la, CallSite.HashTreeRootCall.lrArgs, CallSite.HashTreeRootCall.ctxOf, scrCtx,
          scrLevelAt, scrLevel, scrWorkAt, scrWork, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> omega
      argValues := by
        intro i hi
        match i, hi with
        | 0, _ => show (cenvR e x b).cpu.regs.get .rdi = nv (a.scratch + scrCtx); rw [g _ (by decide), c.rdi]; rfl
        | 1, _ => show (cenvR e x b).cpu.regs.get .rsi = nv (a.scratch + scrLevel); rw [g _ (by decide), c.rsi]; rfl
        | 2, _ => show (cenvR e x b).cpu.regs.get .rdx = nv (a.scratch + scrWork); rw [g _ (by decide), c.rdx]; rfl
        | 3, _ => show (cenvR e x b).cpu.regs.get .rcx = nv a.root; rw [g _ (by decide), c.rcx]
      direction := by show (X86.step callR x).flags.df = false; rw [st]; exact c.df
      aligned := by rw [h.cenvR_rsp x c, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
      stackFits := by rw [h.cenvR_rsp x c, toNat_ofNat_lt (by omega)]; show b ≤ _ ∧ _; omega
      returnCanonical := by
        show canonical ((X86.step callR x).mem.readSize .q ((X86.step callR x).regs.get .rsp)) = true
        rw [st]; simp only [Regs.get_set_same]; rw [load_store]
        exact pcOf_canonical htr member e.link h.adm.valid _ (by rw [size_eq]; decide)
      stackApart := by
        intro p hp
        have cs' := h.cstackR_sub x c b bl p hp
        refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
        rcases incl p rd with q | q | q
        · exact h.readable_not_stack q cs'
        · exact h.writable_not_stack q cs'
        · exact h.code_not_stack (zcode p q) cs'
      dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
      codePerm := h.adm.codePerm
      stackPerm := fun p hp => h.adm.stackPerm p (h.cstackR_sub x c b bl p hp)
      readPerm := fun p rd => by
        rcases incl p rd with q | q | q
        · exact h.adm.readPerm p q
        · exact (h.adm.writePerm p q).1
        · exact (h.adm.codePerm p (zcode p q)).1
      writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }
  have fetched := fetch_listed htr member e.link 0xd8 callR l_callR x c.rip c.live c.text
  have ra : (cenvR e x b).cpu.mem.readSize .q ((cenvR e x b).cpu.regs.get .rsp) = pcAt e.link 0xdd := by
    show (X86.step callR x).mem.readSize .q ((X86.step callR x).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvR e x b).cpu.mem.readSize .q ((cenvR e x b).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed htr member e.link 0xdd zeroD l_zeroI {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp96 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
    unfold SP; rw [← h.rsp_sub 88 (by omega), ← h.rsp_sub 96 (by omega)]; bv_omega
  have hR : ((cenvR e x b).cpu.regs.get .rsp).toNat + 8 + 96 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvR_rsp x c, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link x callR = some "ssz_level_root" := by
    simp only [callName, callR]
    rw [c.rip, callR_target]; exact congrArg some (ssz_level_leaf.calleeName_lr e.link h.adm.valid)
  obtain ⟨trace, f, run, P, hr, ex, G, R, fl', ft⟩ := call_piece (N := 5792) (Al := Allowed e m a) (C := CallOk)
    (spec := MerkleRec.rootSpec) eq c.live fetched rfl (cenvR e x b) rfl rfl
    ⟨adm, hB.symm⟩ notRet
    (by rw [callR, accessOf_call])
    (fun j hj => by
      rw [c.rsp, sp96, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [c.rsp, h.depth_sp]; omega)
    (h.cstackR_sub x c b bl) (by show MerkleRec.bRoot _ _ ≤ b; rw [hB])
    (depC_of hR (by rw [h.cenvR_rsp x c, toNat_ofNat_lt (by omega)]; show b ≤ _; omega) (by show 96 + b ≤ 5792; omega) r.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p ∨ code e.link p
      rcases incl p hp with q | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact Or.inr (Or.inr (zcode p q)))
    (fun p hp _ => ⟨inclW p hp, Or.inr (Or.inl (inclW p hp))⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ spec.callees; simp [spec])
    (fun c' hc => (show (MerkleRec.rootSpec).callees ⊆ spec.callees by decide) hc)
  have stepsle : trace.length ≤ topSteps m a := by
    have := G.steps; rw [hr] at this
    have e1 : MerkleRec.stRoot (mcR x) (la m a) = topSteps m a := by
      unfold MerkleRec.stRoot topSteps lvTop MerkleRec.rootLv
      rw [show Ssz.Contract.LevelRoot.D (mcR x) (la m a) = descriptorAt (mcR x) a.type from rfl,
        show (la m a).node = (descriptorAt m a.type).root from rfl, MerkleRec.levelsOf_same F.same]
    rw [← e1]; exact this
  have after_eq : ∀ p, ¬Ssz.Contract.LevelRoot.writable (mcR x) (la m a) p → ¬stack (cenvR e x b) p →
      f.mem.read p = mcR x p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have gres := G.result
  rw [hr] at gres
  obtain ⟨_, _, hres⟩ := res _ _ gres
  refine ⟨_, f, trace.length, stepsle, P, ⟨fl', ft, R.2.2.2, by rw [R.1, ra], ?_, ?_, ?_, ?_⟩⟩
  · rw [R.2.1, h.cenvR_rsp x c]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 96 + 8 = _; omega)
  · intro p lo hi
    have st' := h.stack_frame p (by omega) hi
    have ns' : ¬stack (cenvR e x b) p := fun cs' => by rw [h.cstackR_iff x c b bl] at cs'; omega
    have nw : ¬Ssz.Contract.LevelRoot.writable (mcR x) (la m a) p := fun q => h.writable_not_stack (inclW p q) st'
    rw [after_eq p nw ns', h.mcR_saved x c p (by omega)]
    exact c.saved p lo hi
  · intro p ns nw
    rw [after_eq p (fun q => nw (inclW p q)) (fun q => ns (h.cstackR_sub x c b bl p q)), h.mcR_off x c p ns]
    exact c.keep p ns (fun q => nw (h.pre_writable hb p q))
  · exact hres

end Setup

end Ssz.X86_64.ssz_hash_tree_root
