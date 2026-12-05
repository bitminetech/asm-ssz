import SszProofs.ARM64.ssz_level_root.Call1

/-!
`ssz_level_root`: the BL to `ssz_subtree_root` (1132) and the whole callee, from
the induction hypothesis on the callee's `EqualAt` (cumulative stack bound).
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds Ssz.Reference Ssz.Contract.L0

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- The bytes the whole run may change, besides the frame record. -/
abbrev Wall (e : Env) (m : Bytes) (a : LevelRoot.Args) : BitVec 64 → Prop :=
  Wr e.state (LevelRoot.writable m a) (Bnd m a)

/-- The induction hypothesis for `ssz_subtree_root` below a `ssz_level_root` call. -/
def IHSub (m : Bytes) (a : LevelRoot.Args) : Prop :=
  ∀ e' m' a', SubtreeRoot.entry m' a' →
    measure (SubtreeRoot.D m' a') a'.node .subtree < measure (LevelRoot.D m a) a.node .root →
    subM.admissible e' m' a' → EqualAt subSpec stSub subM e' m' a'

/-- The facts after the call of `ssz_subtree_root`. -/
structure SubOut (e : Env) (m : Bytes) (a : LevelRoot.Args) (u f : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 1136
  sp : f.sp = S0 e.state
  regs : ∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = u.readReg64 (.gpr j)
  good : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
    (mkEvent e.sha (.bl 84#64) u :: evs)
  steps : evs.length ≤ subSteps cst K (rootLv m a)
  out : rootAt (fun p => f.mem.read8 p) a.out =
    subtreeRoot (LevelRoot.D m a) m (valueFuel (LevelRoot.D m a)) (LevelRoot.L m a) 0 (LevelRoot.L m a).depth
  walk : WalkOf m (valueLevel (LevelRoot.D m a) m a.node a.slot) (levelAt (fun p => f.mem.read8 p) a.level)
  noMix : (LevelRoot.L m a).mixin = 0 → LevelRoot.result m a Status.OK (fun p => f.mem.read8 p)
  kept : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → f.mem.read8 p = u.mem.read8 p

/-- The argument registers of the call of `ssz_subtree_root`, for a range at `r`. -/
theorem sub_args {u : State} {a : LevelRoot.Args} {r : Nat} (h0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level) (h2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 r)
    (h3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.work) (h4 : u.readReg64 (.gpr 4#5) = BitVec.ofNat 64 a.out) :
    ∀ i (h : i < (subArgs (LevelRootCall.stArgs a r)).length),
      u.readReg64 (x i) = BitVec.ofNat 64 (subArgs (LevelRootCall.stArgs a r))[i] := by
  intro i hi
  simp only [subArgs, LevelRootCall.stArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem sub_fit {a : LevelRoot.Args} {r : Nat} (f : a.ctx < 2 ^ 64 ∧ a.level < 2 ^ 64 ∧ a.work < 2 ^ 64 ∧ a.out < 2 ^ 64)
    (hr : r < 2 ^ 64) : ∀ v ∈ subArgs (LevelRootCall.stArgs a r), v < 2 ^ 64 := by
  intro v hv
  simp only [subArgs, LevelRootCall.stArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h | h <;> rw [h]
  · exact f.1
  · exact f.2.1
  · exact hr
  · exact f.2.2.1
  · exact f.2.2.2

theorem sub_len (a : LevelRoot.Args) (r : Nat) : (subArgs (LevelRootCall.stArgs a r)).length ≤ 30 := by
  simp only [subArgs, List.length_cons, List.length_nil]; omega

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args} {ret : BitVec 64}

theorem call_sub (he : LevelRoot.entry m a) (A : Adm e m a) (ih : IHSub m a) {u : State}
    (c0 : Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u) (po : PreOut e.base e.state u) :
    ∃ f evs, Seg e.base e.sha ret u f (mkEvent e.sha (.bl 84#64) u :: evs) ∧ SubOut e m a u f evs := by
  have r := room he A
  have hb := bound he
  have al := A.spAligned
  have rs := range_setup he A c0 po
  obtain ⟨entC, resC, rdC, wrC⟩ := LevelRootCall.subtreeRoot_call he rs
  generalize hmc : (fun p => u.mem.read8 p) = mc at rs entC resC rdC wrC
  have hdesc : AgreeOn (descriptorBytes m a.desc) m mc := rs.agree.mono fun p hp => Or.inl (Or.inl hp)
  have hlv : subLv mc (LevelRootCall.stArgs a (rA e.state)) = rootLv m a :=
    levelsOf_agree he.1.1 hdesc a.node
  have hmeas : measure (SubtreeRoot.D mc (LevelRootCall.stArgs a (rA e.state))) a.node .subtree <
      measure (LevelRoot.D m a) a.node .root := by
    show measure (descriptorAt mc a.desc) a.node .subtree < measure (descriptorAt m a.desc) a.node .root
    rw [measure_agree he.1.1 hdesc]; exact measure_root_sub _ _
  have spu : u.sp = e.state.sp - BitVec.ofNat 64 144 := by rw [po.sp, S0_eq]
  have pcT : u.pc + 84#64 = e.base + BitVec.ofNat 64 1216 := by rw [po.pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem u.mem := (enter_keep _).trans c0.keep
  have admC : subM.admissible (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) mc
      (LevelRootCall.stArgs a (rA e.state)) := by
    rw [← hmc]
    refine callee_adm (k := 144) (L := fun p => Ssz.Layout.Within (rA e.state) 16 p) A keepT c0.linked c0.running
      (by omega) spu (by rw [hmc]; show subStack .arm64 _ = _; rw [hlv]) (by omega)
      (by rw [po.sp]; exact S0_aligned al r.1) pcT (sub_args (by rw [po.x0, reg0 A]) (by rw [po.x1, reg1 A])
        (by rw [po.x2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
        (by rw [po.x3, reg2 A]) (by rw [po.x4, reg3 A])) (sub_len _ _)
      (sub_fit (fit A) (S0 e.state + 96#64).isLt) ?_ ?_ ?_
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
  have AC : Admissible 1216 (subArgs (LevelRootCall.stArgs a (rA e.state))) (subStack .arm64 (rootLv m a))
      (SubtreeRoot.readable mc (LevelRootCall.stArgs a (rA e.state)))
      (SubtreeRoot.writable mc (LevelRootCall.stArgs a (rA e.state)))
      (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) mc := by
    have h : Admissible 1216 (subArgs (LevelRootCall.stArgs a (rA e.state)))
        (subSpec.stackBound .arm64 mc (LevelRootCall.stArgs a (rA e.state)))
        (subSpec.readable mc (LevelRootCall.stArgs a (rA e.state)))
        (subSpec.writable mc (LevelRootCall.stArgs a (rA e.state)))
        (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) mc := admC
    rw [subSpec_stack, subSpec_readable, subSpec_writable, hlv] at h
    exact h
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, po.sp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  have c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u := c0.widen (fun p hp => by
    rcases hp with h | h | h
    · exact h.elim
    · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
    · exact Or.inr (Or.inr h))
  obtain ⟨f, evs, sg, cf, fpc, fsp, fregs, g, unch⟩ := step_lcall (ret := ret) c1 po.pc (by decide) i1132
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admC callee
    (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrC p h)
      · exact Or.inr (Or.inl (cstack p h)))
  have hroom := AC.stackRoom
  rw [callee_sp] at hroom
  have gR : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) false evs,
      SubtreeRoot.readable mc (LevelRootCall.stArgs a (rA e.state)) p ∨
        SubtreeRoot.writable mc (LevelRootCall.stArgs a (rA e.state)) p := by
    have h := g.reads; rw [subSpec_readable, subSpec_writable] at h; exact h
  have gW : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) true evs,
      SubtreeRoot.writable mc (LevelRootCall.stArgs a (rA e.state)) p := by
    have h := g.writes; rw [subSpec_writable] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) evs, c ∈ names := by
    have h := g.calls; rw [subSpec_callees] at h; exact h
  have gS : stackUse (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) evs ≤
      subStack .arm64 (rootLv m a) := by
    have h := g.stack; rw [subSpec_stack, hlv] at h; exact h
  have gT : evs.length ≤ subSteps cst K (rootLv m a) := by
    have h := g.steps; unfold stSub at h; rw [hlv] at h; exact h
  have gRes : SubtreeRoot.result mc (LevelRootCall.stArgs a (rA e.state)) (project
      (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) f evs).status
      (fun p => f.mem.read8 p) := by
    have h := g.result; rw [subSpec_result] at h; exact h
  have gU : ∀ p, ¬SubtreeRoot.writable mc (LevelRootCall.stArgs a (rA e.state)) p →
      ¬stack (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) p →
      f.mem.read8 p = u.mem.read8 p := by
    have h := unch; rw [subSpec_writable] at h; exact h
  clear g unch
  refine ⟨f, evs, sg, ⟨cf, ?_, by rw [fsp, po.sp], fregs, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [fpc]
  · have gb : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 84#64) u] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h144 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by bv_omega
        rw [h144]; omega
      · rw [pcT, name_at 1216 _ name1216 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 144) (Bc := subStack .arm64 (rootLv m a)) inner gR gW gC gS ?_ ?_
        (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom (by have := hb.1; omega)
      · intro p hp hs
        rcases hp with h | h
        · rcases rdC p h with h' | h'
          · exact Or.inl h'
          · exfalso; apply hs; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; rw [rA_toNat r.1] at h'
            have := hb.2; omega
        · exact Or.inr (wrC p h)
      · intro p hp _; exact wrC p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · exact gT
  · exact (resC _ _ gRes).2.1
  · exact (resC _ _ gRes).2.2.1
  · exact (resC _ _ gRes).2.2.2
  · intro p hw hs
    exact gU p (fun w => hw (wrC p w)) (fun h => hs (inner.sub p h))

end

end Ssz.ARM64.ssz_level_root
