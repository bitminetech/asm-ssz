import SszProofs.ARM64.ssz_level_leaf.PackedFin
import SszProofs.ARM64.ssz_child_level.Equal
import SszProofs.Reference.CallSiteLeaf

/-!
The child path of `ssz_level_leaf` from the CBNZ (1028) through the call of
`ssz_child_level` (1120): X24 := work + 8, the arguments, the BL and the whole callee
(its `equal`), under `LeafCall.childLevel_call`.
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem cl_args {t : State} {a : LevelLeaf.Args} (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.index)
    (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (leafChildLevelAt a.work)) :
    ∀ i (h : i < (ssz_child_level.argList (LeafCall.clArgs a)).length),
      t.readReg64 (x i) = BitVec.ofNat 64 (ssz_child_level.argList (LeafCall.clArgs a))[i] := by
  intro i hi
  simp only [ssz_child_level.argList, LeafCall.clArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem cl_fit {a : LevelLeaf.Args} (f1 : a.ctx < 2 ^ 64) (f2 : a.level < 2 ^ 64) (f3 : a.index < 2 ^ 64)
    (f4 : leafChildLevelAt a.work < 2 ^ 64) : ∀ v ∈ ssz_child_level.argList (LeafCall.clArgs a), v < 2 ^ 64 := by
  intro v hv
  simp only [ssz_child_level.argList, LeafCall.clArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact f3
  · exact f4

theorem cl_len (a : LevelLeaf.Args) : (ssz_child_level.argList (LeafCall.clArgs a)).length ≤ 30 := by
  simp only [ssz_child_level.argList, List.length_cons, List.length_nil]; omega

/-- The own events from the CBNZ to the first BL. -/
def c1Tr (base S : BitVec 64) : List Event :=
  [pev base 1028 S, pev base 1100 S, pev base 1104 S, pev base 1108 S, pev base 1112 S, pev base 1116 S]

/-- The facts after the call of `ssz_child_level`. -/
structure ClOut (e : Env) (m : Bytes) (a : LevelLeaf.Args) (f : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 1124
  gapX : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = true → f.readReg64 (.gpr 0#5) ≠ 0#64
  okX : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false → f.readReg64 (.gpr 0#5) = 0#64
  x19 : f.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x22 : f.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.work
  x23 : f.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.out
  x24 : f.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (leafChildLevelAt a.work)
  good : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a) evs
  steps : evs.length ≤ 7 + cst.cl
  child : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false →
    HoldsLevel (fun p => f.mem.read8 p) (leafChildLevelAt a.work)
      (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).1
  w64 : HoldsU64 (fun p => f.mem.read8 p) (a.level + 64)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).2.1
  w72 : HoldsU64 (fun p => f.mem.read8 p) (a.level + 72)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).2.2
  kept : ∀ p, ¬(Ssz.Layout.Within (leafChildLevelAt a.work) levelSize p ∨ walkBytes a.level p) → ¬stack e p →
    f.mem.read8 p = m p

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem child_call (he : LevelLeaf.entry m a) (A : Adm e m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    {u : State} (c : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) u) (ho : HeadOut e.base e.state u) :
    ∃ f evs, Seg e.base e.sha (e.state.readReg64 (x 30)) u f evs ∧ ClOut e m a f evs := by
  have r := room he A
  have hb := bound he
  have al := A.spAligned
  have ft := fit A
  obtain ⟨_, e2, _, _, wE, wF⟩ := LeafCall.work_facts he hmode
  have cF : leafChildLevelAt a.work < 2 ^ 64 := by unfold levelSize at e2; omega
  have hv : (s0 e.state).mem.read64 (rL e.state + 0#64) = BitVec.ofNat 64 (u64At m (a.level + 0)) := by
    rw [show rL e.state + 0#64 = rL e.state + BitVec.ofNat 64 0 from rfl, rL_add A 0]
    exact level_val he A (by omega)
  have x9 : u.readReg64 (.gpr 9#5) ≠ 0#64 := by
    rw [ho.x9, hv, Nat.add_zero]
    intro h
    apply hmode
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m _)] at this
    exact this
  obtain ⟨u1, s1, c1, j1⟩ := step_cbnz_taken (ret := e.state.readReg64 (x 30)) (d := 1100) c ho.pc (by decide)
    i1028 (by decide) x9
  obtain ⟨u2, s2, c2, r2⟩ := step_addi (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i1100 (by decide)
    (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1104 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i1108 (by decide) (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i1112 (by decide) (by decide)
  obtain ⟨t, s6, c6, r6⟩ := step_mov (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i1116 (by decide) (by decide)
  -- registers at the BL
  have g2 : ∀ j : BitVec 5, j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2.other _ hj, j1.regs]
  have x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (leafChildLevelAt a.work) := by
    rw [r2.val, j1.regs, ho.x22]
    show e.state.readReg64 (.gpr 3#5) + BitVec.ofNat 64 8 = _
    rw [reg3 A, ofs]; rfl
  have gt : ∀ j : BitVec 5, j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 →
      t.readReg64 (.gpr j) = u2.readReg64 (.gpr j) := fun j h0 h1 h2 h3 => by
    rw [r6.other _ (fun h => h3 (by rw [h]; rfl)), r5.other _ (fun h => h2 (by rw [h]; rfl)),
      r4.other _ (fun h => h1 (by rw [h]; rfl)), r3.other _ (fun h => h0 (by rw [h]; rfl))]
  have t0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx := by
    rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.val, g2 _ (by decide), ho.x19]; exact reg0 A
  have t1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level := by
    rw [r6.other _ (by decide), r5.other _ (by decide), r4.val, r3.other _ (by decide), g2 _ (by decide), ho.x20]; exact reg1 A
  have t2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.index := by
    rw [r6.other _ (by decide), r5.val, r4.other _ (by decide), r3.other _ (by decide), g2 _ (by decide), ho.x21]; exact reg2 A
  have t3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (leafChildLevelAt a.work) := by
    rw [r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), x24]
  have tsp : t.sp = S0 e.state := c6.sp
  have tpc : t.pc = e.base + BitVec.ofNat 64 1120 := r6.pc
  -- the call memory is the entry memory outside the stack
  have tmem : ∀ p, ¬stack e p → t.mem.read8 p = m p := fun p hp => by
    rw [c6.same p (w0_empty r.1 p), m0_byte he A hp]
  have ha : AgreeOn (LevelLeaf.readable m a) m (fun p => t.mem.read8 p) := fun p hp =>
    tmem p (notStack A (Or.inl hp))
  obtain ⟨entC, resC, rdC, wrC⟩ := LeafCall.childLevel_call he hmode ha
  generalize hmc : (fun p => t.mem.read8 p) = mc at ha entC resC rdC wrC
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 96 := by rw [tsp, S0_eq]
  have pcT : t.pc + 0xfffffffffffffe10#64 = e.base + BitVec.ofNat 64 624 := by rw [tpc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem t.mem := (enter_keep _).trans c6.keep
  have admC : ssz_child_level.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffe10#64) t 128) mc
      (LeafCall.clArgs a) := by
    rw [← hmc]
    refine callee_adm (k := 96) (L := fun _ => False) A keepT c6.linked c6.running
      (by omega) spu (clStack_eq _ _ _) (by have := hb.1; exact this)
      (by rw [tsp]; exact S0_aligned al r.1) pcT (cl_args t0 t1 t2 t3) (cl_len _)
      (cl_fit ft.1 ft.2.1 ft.2.2.1 cF) (fun p hp => hp.elim) ?_ ?_
    · intro p hp
      rw [hmc] at hp
      exact Or.inl (rdC p hp)
    · intro p hp; rw [hmc] at hp; exact wrC p hp
  have callee := equal_at ssz_child_level.equal entC admC
  have AC : Admissible 624 (ssz_child_level.argList (LeafCall.clArgs a)) 128
      (ChildLevel.readable mc (LeafCall.clArgs a)) (ChildLevel.writable mc (LeafCall.clArgs a))
      (calleeEnv e.base e.sha (.bl 0xfffffffffffffe10#64) t 128) mc := by
    have h : Admissible 624 (ssz_child_level.argList (LeafCall.clArgs a))
        (ChildLevel.spec.stackBound .arm64 mc (LeafCall.clArgs a))
        (ChildLevel.readable mc (LeafCall.clArgs a)) (ChildLevel.writable mc (LeafCall.clArgs a))
        (calleeEnv e.base e.sha (.bl 0xfffffffffffffe10#64) t 128) mc := admC
    rw [clStack_eq] at h
    exact h
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffe10#64) t 128) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, tsp] at hp
    simp only [calleeEnv] at hp
    have := hb.1
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffffe10#64) t 128) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  have cW : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t := c6.widen (fun p hp => by
    rcases hp with h | h
    · exact h.elim
    · exact Or.inr ⟨by omega, h.2⟩)
  obtain ⟨f, evs, sg, cf, fpc, fsp, fregs, G, unch⟩ := step_lcall (ret := e.state.readReg64 (x 30)) cW tpc
    (by decide) i1120 (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admC callee
    (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrC p h)
      · exact Or.inr (cstack p h))
  have hroom := AC.stackRoom
  rw [callee_sp] at hroom
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffffe10#64) t 128) evs ≤ 128 := by
    have h := G.stack; rw [clStack_eq] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffffe10#64) t 128) evs, c ∈ names := by
    intro c hc
    have h := G.calls c hc
    have hl : ChildLevel.spec.callees = ["ssz_value_level"] := rfl
    rw [hl] at h
    simp only [List.mem_singleton] at h
    rw [h]; simp [names]
  have kept19 : ∀ n, 19 ≤ n → n ≤ 29 → Kept (BitVec.ofNat 5 n) := fun n h1 h2 => Or.inr (by
    simp only [BitVec.toNat_ofNat]; omega)
  have fR : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 24 → f.readReg64 (.gpr j) = u2.readReg64 (.gpr j) := by
    intro j h1 h2
    rw [fregs j (Or.inr ⟨h1, by omega⟩), gt j (by omega) (by omega) (by omega) (by omega)]
  have resG := resC _ _ G.result
  refine ⟨f, _, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans sg))))), ⟨cf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [fpc]
  · intro hg h0
    have := (resG.1 hg).1
    rw [project_status] at this
    have h0' : f.readReg64 (x 0) = 0#64 := h0
    rw [h0'] at this
    exact absurd this (by decide)
  · intro hg
    have := (resG.2 hg).1
    rw [project_status] at this
    exact BitVec.eq_of_toNat_eq (by show (f.readReg64 (x 0)).toNat = _; rw [this]; rfl)
  · rw [fR 19#5 (by decide) (by decide), g2 _ (by decide), ho.x19]; exact reg0 A
  · rw [fR 22#5 (by decide) (by decide), g2 _ (by decide), ho.x22]; exact reg3 A
  · rw [fR 23#5 (by decide) (by decide), g2 _ (by decide), ho.x23]; exact reg4 A
  · rw [fR 24#5 (by decide) (by decide), x24]
  · have d := S0_dist he A
    have g1 : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
        [pev e.base 1028 (S0 e.state), pev e.base (1100) (S0 e.state), pev e.base 1104 (S0 e.state),
          pev e.base 1108 (S0 e.state), pev e.base 1112 (S0 e.state), pev e.base 1116 (S0 e.state)] := by
      apply good_of_own
      intro ev hev
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ownOk_pev d
    have gb : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 0xfffffffffffffe10#64) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h96 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 96)).toNat = 96 := by bv_omega
        rw [h96]; exact hb.2
      · rw [pcT, name_at 624 _ name624 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 96) (Bc := 128) inner (fun p hp => G.reads p hp) (fun p hp => G.writes p hp)
        gC gS ?_ ?_ (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom hb.1
      · intro p hp _
        rcases hp with h | h
        · exact Or.inl (rdC p h)
        · exact Or.inr (wrC p h)
      · intro p hp _; exact wrC p hp
    have := g1.append (gb.append gc)
    simpa only [List.cons_append, List.nil_append, List.singleton_append] using this
  · have h : evs.length ≤ ssz_child_level.stepBound mc (LeafCall.clArgs a) := G.steps
    have hi : ChildLevel.idx mc (LeafCall.clArgs a) < 2 ^ 64 :=
      Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    have hu := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt mc
      ((ChildLevel.D mc (LeafCall.clArgs a)).nodeAddr (LeafCall.clArgs a).node + 8)
    have hs : ssz_child_level.stepBound mc (LeafCall.clArgs a) = 120 + 6 * ChildLevel.idx mc (LeafCall.clArgs a) +
        8 * Ssz.Layout.u64At mc ((ChildLevel.D mc (LeafCall.clArgs a)).nodeAddr (LeafCall.clArgs a).node + 8) := rfl
    rw [hs] at h
    have hc : cst.cl = 120 + 14 * 2 ^ 64 := rfl
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro hg; exact (resG.2 hg).2.1
  · by_cases hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = true
    · exact (resG.1 hg).2.2.1
    · exact (resG.2 (by simpa using hg)).2.2.1
  · by_cases hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = true
    · exact (resG.1 hg).2.2.2
    · exact (resG.2 (by simpa using hg)).2.2.2
  · intro p hw hs
    rw [unch p hw (fun h => hs (inner.sub p h))]
    exact tmem p hs

end

end Ssz.ARM64.ssz_level_leaf
