import SszProofs.X86_64.ssz_level_root.Final
import SszProofs.X86_64.ssz_level_root.CallARun

/-! `ssz_level_root` as one step of the joint induction: from the `EqualAt` of the
`ssz_subtree_root` callee (depth <> 64) and of the `ssz_progressive_root` callee (depth = 64) at every call
memory that `RangeSetup` / `ProgSetup` allow, with their stack bounds at most `bR - 112` and their step
bounds at most `T`, `ssz_level_root` meets `EqualAt` (contract `withBC`: stack bound `bR`) at its own entry.
The other callees (`ssz_active_fields_word`, `ssz_hash_pair`) are called through their `equal` theorems. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall
open Crypto.ARM64.Imported (DataAccess)

/-- What the joint induction gives for the `ssz_subtree_root` call (levels of depth other than 64). -/
def SubOk (m : Bytes) (a : Args) (N T : Nat) (bS sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat) : Prop :=
  ∀ mc r, RangeSetup m mc a r → (L m a).depth ≠ depthSpine →
    LocalCall.EqualAt (withBC Ssz.Contract.SubtreeRoot.spec bS) .x86_64 sbS (Sub.machineAt bS) mc (stArgs a r) ∧
    bS mc (stArgs a r) + 112 ≤ N ∧ sbS mc (stArgs a r) ≤ T

/-- What the joint induction gives for the `ssz_progressive_root` call (levels of depth 64). -/
def ProgOk (m : Bytes) (a : Args) (N T : Nat) (bP sbP : Bytes → Ssz.Contract.ProgressiveRoot.Args → Nat) : Prop :=
  ∀ mc r, ProgSetup m mc a r → (L m a).depth = depthSpine →
    LocalCall.EqualAt (withBC Ssz.Contract.ProgressiveRoot.spec bP) .x86_64 sbP (Prog.machineAt bP) mc
      (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) ∧
    bP mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) + 112 ≤ N ∧
    sbP mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) ≤ T

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem ctxApart : Apart a.ctx 64 (ctxSha m a.ctx) 88 := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The output of a run to the exit: the state `W` before the `ret`. -/
def ToRet (e : Env) (m : Bytes) (a : Args) (W : Cpu) : Prop :=
  W.ms = none ∧ W.rip = pcAt e.link 0xc4 ∧ W.flags.df = false ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
    (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = 0 ∧ Saved e W.mem ∧
    (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧ result m a Status.OK W.mem.read

/-- From the join at 0x58 (the data root is in `out`): the mixin dispatch, the mix-in (length or
active fields word, then `ssz_hash_pair`), and the exit up to the `ret`. -/
theorem from_d {f : Cpu} (hf : AfterD e m a f 0x58) :
    ∃ tr W n, RPiece e m a N f W tr n ∧ n ≤ 24 + afSteps + (38 + Crypto.X86_64.callSteps 64) ∧ ToRet e m a W := by
  have fin : ∀ {g : Cpu} {n : Nat} {tr : List (Val × Instr)}, RPiece e m a N f g tr n → Exit e g →
      (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) → result m a Status.OK g.mem.read →
      ∃ tr W, RPiece e m a N f W tr (n + 8) ∧ ToRet e m a W := by
    intro g n tr pg ex kp rs
    obtain ⟨tr', W, pw, l, r, d, sp, sv, ax, mm⟩ := h.post ex
    refine ⟨_, W, pg.append pw, l, r, d, sp, sv, ax, by rw [mm]; exact ex.saved, by rw [mm]; exact kp,
      by rw [mm]; exact rs⟩
  obtain ⟨tr2, g, p2, hg, -, -⟩ := h.mid hf
  have mx := (LevelWalk.level_mixin _ m a.node a.slot _ h.entry.2.1).1
  by_cases hm : (L m a).mixin = 0
  · rw [if_pos hm] at p2 hg
    obtain ⟨tr, W, pW, rest⟩ := fin p2 ⟨hg.live, hg.text, hg.df, hg.rip, hg.rsp, hg.saved⟩ hg.keep (hg.noMix hm)
    exact ⟨tr, W, _, pW, by omega, rest⟩
  · rw [if_neg hm] at p2 hg
    by_cases h1 : (L m a).mixin = 1
    · rw [if_pos h1] at hg
      obtain ⟨tr3, v, p3, cv⟩ := h.len_piece hg h1
      obtain ⟨tr4, f', k2, hk2, p4, hf'⟩ := h.hash_run cv h.ctxApart hm
      obtain ⟨tr, W, pW, rest⟩ := fin ((p2.append p3).append p4) ⟨hf'.live, hf'.text, hf'.df, hf'.rip, hf'.rsp, hf'.saved⟩
        hf'.keep hf'.res
      exact ⟨tr, W, _, pW, by omega, rest⟩
    · rw [if_neg h1] at hg
      have h2 : (L m a).mixin = 2 := by omega
      obtain ⟨tr3, v, p3, cv⟩ := h.af_piece hg
      obtain ⟨tr4, f2, kA, hkA, p4, hA⟩ := h.active_run cv h2
      obtain ⟨tr5, v2, p5, cv2⟩ := h.hash_piece hA.after hA.live hA.rip hA.text hA.df hA.rsp hA.rbx hA.r12 hA.r13
        hA.r14 hA.fr hA.xroot
      obtain ⟨tr6, f', k2, hk2, p6, hf'⟩ := h.hash_run cv2 h.ctxApart hm
      obtain ⟨tr, W, pW, rest⟩ := fin ((((p2.append p3).append p4).append p5).append p6)
        ⟨hf'.live, hf'.text, hf'.df, hf'.rip, hf'.rsp, hf'.saved⟩ hf'.keep hf'.res
      exact ⟨tr, W, _, pW, by omega, rest⟩

/-- The whole run up to the `ret`. -/
theorem to_ret (TS TP : Nat) (bS sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat) (hS : SubOk m a N TS bS sbS)
    (bP sbP : Bytes → Ssz.Contract.ProgressiveRoot.Args → Nat) (hP : ProgOk m a N TP bP sbP) :
    ∃ tr W n, RPiece e m a N e.cpu W tr n ∧ n ≤ 47 + TS + TP + afSteps + (38 + Crypto.X86_64.callSteps 64) ∧ ToRet e m a W := by
  obtain ⟨tr0, u, p0, c⟩ := h.head
  obtain ⟨tr1, v, p1, hd1, hd2⟩ := h.dispatch c
  by_cases hd : (L m a).depth = depthSpine
  · have cv := hd2 hd
    obtain ⟨tr2, w, p2, cw⟩ := h.spine_start cv
    obtain ⟨eqP, hb, hT⟩ := hP _ _ (h.prog_setup w cw) hd
    obtain ⟨tr3, f, k, hk, p3, hf⟩ := h.callP_run w cw hd bP sbP TP eqP hb hT
    obtain ⟨tr4, W, n, p4, hn, rest⟩ := h.from_d hf.toD
    exact ⟨_, W, _, (((p0.append p1).append p2).append p3).append p4, by omega, rest⟩
  · have cv := hd1 hd
    obtain ⟨eqS, hb, hT⟩ := hS _ _ (h.range_setup v cv) hd
    obtain ⟨tr3, f, k, hk, p3, hf⟩ := h.call_run v cv hd bS sbS TS eqS hb hT
    obtain ⟨tr4, p4⟩ := h.jmp_to_d hf
    obtain ⟨tr5, W, n, p5, hn, rest⟩ := h.from_d hf.toD
    exact ⟨_, W, _, (((p0.append p1).append p3).append p4).append p5, by omega, rest⟩

end Setup

/-- The step bound of `ssz_level_root` over bounds `TS`, `TP` on its `ssz_subtree_root` and `ssz_progressive_root` calls
(one of the two runs; 48 own instructions outside the callees, `ssz_active_fields_word` at most `afSteps`,
`ssz_hash_pair` at most `38 + callSteps 64`). -/
def stepsWith (TS TP : Nat) : Nat := 48 + TS + TP + afSteps + (38 + Crypto.X86_64.callSteps 64)

/-- **The induction step of `ssz_level_root`.** -/
theorem step (bR sbR : Bytes → Args → Nat) (m : Bytes) (a : Args) (ent : entry m a) (big : 688 ≤ bR m a)
    (TS TP : Nat) (bS sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat)
    (bP sbP : Bytes → Ssz.Contract.ProgressiveRoot.Args → Nat)
    (hS : SubOk m a (bR m a) TS bS sbS) (hP : ProgOk m a (bR m a) TP bP sbP)
    (hT : stepsWith TS TP ≤ sbR m a) :
    LocalCall.EqualAt (withBC spec bR) .x86_64 sbR (Root.machineAt bR) m a := by
  have core : ∀ e, Admissible level_root (Root.args a) (readable m a) (writable m a) e m → e.bound = bR m a →
      ∃ fin T', Ssz.X86_64.Run e.link e.cpu T' fin ∧ closes 0 T' = true ∧
        (withBC spec bR).Guarantees .x86_64 sbR (stack e) m a (project e fin T') ∧ Returned e fin ∧
        fin.flags.df = false := by
    intro e A hb
    have h : Setup e m a (bR m a) := ⟨ent, A, hb, big⟩
    obtain ⟨tr, W, n, P, hn, lW, pW, dW, rW, sW, aW, svW, kW, resW⟩ := h.to_ret TS TP bS sbS hS bP sbP hP
    have room := h.room
    have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [rW, h.return_read svW]
    have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
    have tW : TextLoaded e.link W.mem := h.adm.loaded.text.frame (fun p hp => by
      have c : code e.link p := Or.inl hp
      have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
      exact (kW p ns (fun w => h.adm.dataApart p w c)).trans (h.adm.memory p).symm)
    have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
      P.run.append (one_run lr member e.link 0xc4 retI l_ret W pW lW tW)
    have cl : closes 0 (tr ++ [(W.rip, retI)]) = true := by rw [P.closes 0 _]; rfl
    have finmem : (X86.step retI W).mem = W.mem := by rw [stR]
    have finrax : (X86.step retI W).regs.get .rax = 0 := by
      rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide), aW]
    have findf : (X86.step retI W).flags.df = false := by rw [stR]; exact dW
    have finret : Returned e (X86.step retI W) := by
      refine ⟨by rw [stR]; exact ra, by rw [stR]; simp [rW], fun g hg => ?_, by rw [stR]; exact dW⟩
      have : g ≠ .rsp := by intro c; subst c; simp [calleeSaved] at hg
      rw [stR]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm this)]; exact sW g hg
    generalize X86.step retI W = fin at run finmem finrax finret findf
    generalize hT' : tr ++ [(W.rip, retI)] = T' at run cl
    have obs : observe e.cpu (T'.map Prod.snd) = observe e.cpu (tr.map Prod.snd) ++ [(W, retI)] := by
      rw [← hT', List.map_append, observe_append, Run.final P.run]; rfl
    have retAcc : accessList [(W, retI)] = [⟨false, W.regs.get .rsp, 8⟩] := by
      simp [accessList, retI, accessOf_ret]
    have ret_none : ∀ w p, p ∉ dataBytes e w [(W, retI)] := by
      intro w p hp
      obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
      rw [retAcc] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      simp only at ns hj
      apply ns
      rw [rW, show e.cpu.regs.get .rsp = nv (e.cpu.regs.get .rsp).toNat by simp, nv_add, toNat_ofNat_lt (by omega)]
      apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
    refine ⟨fin, T', run, cl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, finret, findf⟩
    · show result m a (fin.regs.get .rax).toNat fin.mem.read
      rw [finrax, finmem]; exact resW
    · intro p hp
      rw [show (project e fin T').writes = dataBytes e true (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
        dataBytes_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have := P.safe true p hp; simp only [Allowed, if_true] at this; exact this
      · exact absurd hp (ret_none true p)
    · intro p hp
      rw [show (project e fin T').reads = dataBytes e false (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
        dataBytes_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have := P.safe false p hp; simp only [Allowed, Bool.false_eq_true, if_false] at this; exact this
      · exact absurd hp (ret_none false p)
    · intro p nw ns
      show fin.mem.read p = m p
      rw [finmem]; exact kW p ns nw
    · intro hs; exact absurd (by show (fin.regs.get .rax).toNat = 0; rw [finrax]; rfl) hs
    · intro c hc
      rw [show (project e fin T').calls = Machine.calls e.link (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
        calls_append] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact P.calls c hc
      · simp [Machine.calls, callName, retI] at hc
    · show stackUse e (observe e.cpu (T'.map Prod.snd)) ≤ bR m a
      apply stackUse_le
      intro x hx
      rw [obs] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact P.depth x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp only
        rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
        show (8 : Val).toNat ≤ bR m a; have := h.big; simp; omega
    · show T'.length ≤ sbR m a
      rw [← hT', List.length_append, P.len]; simp only [List.length_singleton]
      unfold stepsWith at hT; omega
  intro e adm
  obtain ⟨A, hb⟩ := adm
  obtain ⟨fin, T', run, cl, G, R, _⟩ := core e A hb
  refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
  obtain ⟨T'', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, R⟩

end Ssz.X86_64.ssz_level_root
