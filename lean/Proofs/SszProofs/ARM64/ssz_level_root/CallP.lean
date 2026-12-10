import SszProofs.ARM64.ssz_level_root.Call2

/-!
`ssz_level_root`: the BL to `ssz_progressive_root` (1312) and the whole callee, from
the induction hypothesis on the callee's `EqualAt` (cumulative stack bound), for a level of depth
64.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite.MeasureP Ssz.Proofs.Reference.CallSite.Bounds Ssz.Reference Ssz.Contract.L0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The induction hypothesis for `ssz_progressive_root` below a `ssz_level_root` call. -/
def IHProg (m : Bytes) (a : LevelRoot.Args) : Prop :=
  ∀ e' m' a', ProgressiveRoot.entry m' a' →
    measure4 (ProgressiveRoot.D m' a') a'.node .progressive < measure4 (LevelRoot.D m a) a.node .root →
    progM.admissible e' m' a' → EqualAt progSpec stProg progM e' m' a'

/-- The facts after the call of `ssz_progressive_root`. -/
structure ProgOut (e : Env) (m : Bytes) (a : LevelRoot.Args) (u f : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 1316
  sp : f.sp = S0 e.state
  regs : ∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = u.readReg64 (.gpr j)
  good : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
    (mkEvent e.sha (.bl 0x260#64) u :: evs)
  steps : evs.length ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst K (rootLv m a)
  out : rootAt (fun p => f.mem.read8 p) a.out =
    dataRoot (LevelRoot.D m a) m (valueFuel (LevelRoot.D m a)) (LevelRoot.L m a)
  walk : WalkOf m (valueLevel (LevelRoot.D m a) m a.node a.slot) (levelAt (fun p => f.mem.read8 p) a.level)
  noMix : (LevelRoot.L m a).mixin = 0 → LevelRoot.result m a Status.OK (fun p => f.mem.read8 p)
  kept : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → f.mem.read8 p = u.mem.read8 p
  work : SameBytes m (fun p => f.mem.read8 p) a.work 8
  ent : ProgressiveRoot.entry (fun p => u.mem.read8 p) (ProgressiveCall.prArgs a (rA e.state))
  adm : progM.admissible (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) (fun p => u.mem.read8 p)
    (ProgressiveCall.prArgs a (rA e.state))
  cw : DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))).state f evs

/-- The argument registers of the call of `ssz_progressive_root`, for a range at `r`. -/
theorem prog_args {u : State} {a : LevelRoot.Args} {r : Nat} (h0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level) (h2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 r)
    (h3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.work) (h4 : u.readReg64 (.gpr 4#5) = BitVec.ofNat 64 a.out) :
    ∀ i (h : i < (progArgs (ProgressiveCall.prArgs a r)).length),
      u.readReg64 (x i) = BitVec.ofNat 64 (progArgs (ProgressiveCall.prArgs a r))[i] := by
  intro i hi
  simp only [progArgs, ProgressiveCall.prArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem prog_fit {a : LevelRoot.Args} {r : Nat} (f : a.ctx < 2 ^ 64 ∧ a.level < 2 ^ 64 ∧ a.work < 2 ^ 64 ∧ a.out < 2 ^ 64)
    (hr : r < 2 ^ 64) : ∀ v ∈ progArgs (ProgressiveCall.prArgs a r), v < 2 ^ 64 := by
  intro v hv
  simp only [progArgs, ProgressiveCall.prArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h | h <;> rw [h]
  · exact f.1
  · exact f.2.1
  · exact hr
  · exact f.2.2.1
  · exact f.2.2.2

theorem prog_len (a : LevelRoot.Args) (r : Nat) : (progArgs (ProgressiveCall.prArgs a r)).length ≤ 30 := by
  simp only [progArgs, List.length_cons, List.length_nil]; omega

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args} {ret : BitVec 64}

theorem call_prog (he : LevelRoot.entry m a) (A : Adm e m a) (ih : IHProg m a) {u : State}
    (hsp : (LevelRoot.L m a).depth = depthSpine)
    (c0 : Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u)
    (po : BlOut e.base 1312 e.state u 0#64) :
    ∃ f evs, Seg e.base e.sha ret u f (mkEvent e.sha (.bl 0x260#64) u :: evs) ∧ ProgOut e m a u f evs := by
  have r := room he A
  have hb := bound he
  have al := A.spAligned
  have rs := prog_setup he A c0 po
  obtain ⟨entC, resC, rdC, wrC⟩ := LevelRootCall.progressiveRoot_call he rs hsp
  generalize hmc : (fun p => u.mem.read8 p) = mc at rs entC resC rdC wrC
  have hdesc : AgreeOn (descriptorBytes m a.desc) m mc := rs.agree.mono fun p hp => Or.inl (Or.inl hp)
  have hlv : progLv mc (ProgressiveCall.prArgs a (rA e.state)) = rootLv m a :=
    levelsOf_agree he.1.1 hdesc a.node
  have hmeas : measure4 (ProgressiveRoot.D mc (ProgressiveCall.prArgs a (rA e.state))) a.node .progressive <
      measure4 (LevelRoot.D m a) a.node .root := by
    show measure4 (descriptorAt mc a.desc) a.node .progressive < measure4 (descriptorAt m a.desc) a.node .root
    rw [Ssz.Proofs.Reference.CallSite.MeasureP.measure4_congr (D := descriptorAt m a.desc) .progressive (workNeed_agree he.1.1 hdesc a.node)]; exact measure4_root_prog _ _
  have spu : u.sp = e.state.sp - BitVec.ofNat 64 144 := by rw [po.sp, S0_eq]
  have pcT : u.pc + 0x260#64 = e.base + BitVec.ofNat 64 1920 := by rw [po.pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem u.mem := (enter_keep _).trans c0.keep
  have admC : progM.admissible (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) mc
      (ProgressiveCall.prArgs a (rA e.state)) := by
    rw [← hmc]
    refine callee_adm (k := 144) (L := fun p => Ssz.Layout.Within (rA e.state) 16 p) A keepT c0.linked c0.running
      (by omega) spu (by rw [hmc]; show tP _ = _; rw [hlv]) (by omega)
      (by rw [po.sp]; exact S0_aligned al r.1) pcT (prog_args (by rw [po.x0, reg0 A]) (by rw [po.x1, reg1 A])
        (by rw [po.x2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
        (by rw [po.x3, reg2 A]) (by rw [po.x4, reg3 A])) (prog_len _ _)
      (prog_fit (fit A) (S0 e.state + 96#64).isLt) ?_ ?_ ?_
    · intro p hp
      unfold Ssz.Layout.Within at hp
      rw [rA_toNat r.1] at hp
      omega
    · intro p hp
      rw [hmc] at hp
      rcases rdC p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · intro p hp; rw [hmc] at hp; exact wrC p hp
  have callee := ih _ _ _ entC hmeas admC
  have AC : Admissible 1920 (progArgs (ProgressiveCall.prArgs a (rA e.state))) (tP (rootLv m a))
      (ProgressiveRoot.readable mc (ProgressiveCall.prArgs a (rA e.state)))
      (ProgressiveRoot.writable mc (ProgressiveCall.prArgs a (rA e.state)))
      (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) mc := by
    have h : Admissible 1920 (progArgs (ProgressiveCall.prArgs a (rA e.state)))
        (progSpec.stackBound .arm64 mc (ProgressiveCall.prArgs a (rA e.state)))
        (progSpec.readable mc (ProgressiveCall.prArgs a (rA e.state)))
        (progSpec.writable mc (ProgressiveCall.prArgs a (rA e.state)))
        (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) mc := admC
    rw [progSpec_stack, progSpec_readable, progSpec_writable, hlv] at h
    exact h
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, po.sp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  have c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u := c0.widen (fun p hp => by
    rcases hp with h | h | h
    · exact h.elim
    · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
    · exact Or.inr (Or.inr h))
  obtain ⟨f, evs, sg, cf, fpc, fsp, fregs, g, unch, cwalk⟩ := step_lcall_x (ret := ret) c1 po.pc (by decide) i1312
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admC callee
    (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrC p h)
      · exact Or.inr (Or.inl (cstack p h)))
  have hroom := AC.stackRoom
  rw [callee_sp] at hroom
  have gR : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) false evs,
      ProgressiveRoot.readable mc (ProgressiveCall.prArgs a (rA e.state)) p ∨
        ProgressiveRoot.writable mc (ProgressiveCall.prArgs a (rA e.state)) p := by
    have h := g.reads; rw [progSpec_readable, progSpec_writable] at h; exact h
  have gW : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) true evs,
      ProgressiveRoot.writable mc (ProgressiveCall.prArgs a (rA e.state)) p := by
    have h := g.writes; rw [progSpec_writable] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) evs, c ∈ names := by
    have h := g.calls; rw [progSpec_callees] at h; exact h
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) evs ≤
      tP (rootLv m a) := by
    have h := g.stack; rw [progSpec_stack, hlv] at h; exact h
  have gT : evs.length ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst K (rootLv m a) := by
    have h := g.steps; unfold stProg at h; rw [hlv] at h; exact h
  have gRes : ProgressiveRoot.result mc (ProgressiveCall.prArgs a (rA e.state)) (project
      (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) f evs).status
      (fun p => f.mem.read8 p) := by
    have h := g.result; rw [progSpec_result] at h; exact h
  have gU : ∀ p, ¬ProgressiveRoot.writable mc (ProgressiveCall.prArgs a (rA e.state)) p →
      ¬stack (calleeEnv e.base e.sha (.bl 0x260#64) u (tP (rootLv m a))) p →
      f.mem.read8 p = u.mem.read8 p := by
    have h := unch; rw [progSpec_writable] at h; exact h
  clear g unch
  refine ⟨f, evs, sg, ⟨cf, ?_, by rw [fsp, po.sp], fregs, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (by rw [hmc]; exact entC),
    (by rw [hmc]; exact admC), cwalk⟩⟩
  · rw [fpc]
  · have gb : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 0x260#64) u] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h144 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by bv_omega
        rw [h144]; omega
      · rw [pcT, name_at 1920 _ name1920 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 144) (Bc := tP (rootLv m a)) inner gR gW gC gS ?_ ?_
        (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom (by have := hb.2.2.1; omega)
      · intro p hp hs
        rcases hp with h | h
        · rcases rdC p h with h' | h'
          · exact Or.inl h'
          · exfalso; apply hs; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; rw [rA_toNat r.1] at h'
            have := hb.2.1; omega
        · exact Or.inr (wrC p h)
      · intro p hp _; exact wrC p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · exact gT
  · exact (resC _ _ gRes).2.1
  · exact (resC _ _ gRes).2.2.1
  · exact (resC _ _ gRes).2.2.2.2
  · intro p hw hs
    exact gU p (fun w => hw (wrC p w)) (fun h => hs (inner.sub p h))
  · exact sameBytes_of_u64' (by
      have h4 : workSize (fun p => f.mem.read8 p) a.work = workSize mc a.work := gRes.2.2.2
      unfold workSize at h4
      rw [h4]; exact u64At_same rs.work)

end

end Ssz.ARM64.ssz_level_root
