import SszProofs.ARM64.ssz_level_root.Equal
import SszProofs.ARM64.MerkleRecPubCall

/-!
`call_sub_x`: `call_sub` that also gives the callee's entry, admissible entry and
walk, for the two-run proof. A copy of `call_sub` with more conclusions.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds Ssz.Reference Ssz.Contract.L0

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args} {ret : BitVec 64}

theorem call_sub_x (he : LevelRoot.entry m a) (A : Adm e m a) (ih : IHSub m a) {u : State}
    (c0 : Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u) (po : PreOut e.base e.state u) :
    ∃ f evs, Seg e.base e.sha ret u f (mkEvent e.sha (.bl 84#64) u :: evs) ∧ SubOut e m a u f evs ∧
      SubtreeRoot.entry (fun p => u.mem.read8 p) (LevelRootCall.stArgs a (rA e.state)) ∧
      subM.admissible (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) (fun p => u.mem.read8 p)
        (LevelRootCall.stArgs a (rA e.state)) ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))).state f evs := by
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
  have pcT : u.pc + 84#64 = e.base + BitVec.ofNat 64 5920 := by rw [po.pc]; bv_omega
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
  have AC : Admissible 5920 (subArgs (LevelRootCall.stArgs a (rA e.state))) (subStack .arm64 (rootLv m a))
      (SubtreeRoot.readable mc (LevelRootCall.stArgs a (rA e.state)))
      (SubtreeRoot.writable mc (LevelRootCall.stArgs a (rA e.state)))
      (calleeEnv e.base e.sha (.bl 84#64) u (subStack .arm64 (rootLv m a))) mc := by
    have h : Admissible 5920 (subArgs (LevelRootCall.stArgs a (rA e.state)))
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
  obtain ⟨f, evs, sg, cf, fpc, fsp, fregs, g, unch, cwalk⟩ := step_lcall_x (ret := ret) c1 po.pc (by decide) i5836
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
  refine ⟨f, evs, sg, ⟨cf, ?_, by rw [fsp, po.sp], fregs, ?_, ?_, ?_, ?_, ?_, ?_⟩, (by first | exact entC | (rw [← hmc]; exact entC) | (rw [hmc]; exact entC)),
    (by first | exact admC | (rw [← hmc]; exact admC) | (rw [hmc]; exact admC)), cwalk⟩
  · rw [fpc]
  · have gb : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 84#64) u] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h144 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by bv_omega
        rw [h144]; omega
      · rw [pcT, name_at 5920 _ name5920 (local_ne_sha (by decide) A.placed)]; simp [names]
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
