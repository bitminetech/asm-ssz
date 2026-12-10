import SszProofs.ARM64.ssz_level_root.MixSteps
import SszProofs.ARM64.ssz_active_fields_word.Equal
import SszProofs.ARM64.MerkleRecPubCall

/-!
`ssz_level_root` mixin 2: the arguments `(ctx, level.A, SP + 112)` (1352 to 1360), the BL to
`ssz_active_fields_word` (1364) and the whole callee, from `ssz_active_fields_word.equal`. The callee
writes the 32 bytes at `SP + 112` of this function's frame.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0 Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- `callee_adm` with the callee's writable bytes allowed in the caller's locals `L`. -/
theorem callee_adm_L {offC : Nat} {argsC : List Nat} {B : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    {Args' : Type} {spec' : Ssz.Contract.Spec Args'} {d : Nat} {argsF : Args' → List Nat} {ac : Args'}
    {t : State} {off : BitVec 64} {k Bc : Nat} {L : Address → Prop}
    (A : Admissible offC argsC B R W e m) (keepT : Keep e.state.mem t.mem) (linked : Linked e.base e.sha t.mem)
    (run : t.status = .Running) (hk : k ≤ B) (hsp : t.sp = e.state.sp - BitVec.ofNat 64 k)
    (hBcEq : spec'.stackBound .arm64 (fun p => t.mem.read8 p) ac = Bc) (hBc : k + Bc ≤ B) (al : t.sp.toNat % 16 = 0)
    (pcT : t.pc + off = e.base + BitVec.ofNat 64 d)
    (args : ∀ i (h : i < (argsF ac).length), t.readReg64 (x i) = BitVec.ofNat 64 (argsF ac)[i])
    (hi30 : (argsF ac).length ≤ 30)
    (fit : ∀ v ∈ argsF ac, v < 2 ^ 64)
    (hL : ∀ p, L p → e.state.sp.toNat - k ≤ p.toNat ∧ p.toNat < e.state.sp.toNat)
    (hR : ∀ p, spec'.readable (fun p => t.mem.read8 p) ac p → R p ∨ W p ∨ L p)
    (hW : ∀ p, spec'.writable (fun p => t.mem.read8 p) ac p → W p ∨ L p) :
    (machine spec' d argsF).admissible (calleeEnv e.base e.sha (.bl off) t Bc) (fun p => t.mem.read8 p) ac := by
  have room := A.stackRoom
  have hB := A.stackBytes
  have kS : k ≤ e.state.sp.toNat := by omega
  have tS : t.sp.toNat = e.state.sp.toNat - k := by rw [hsp]; exact sp_sub_toNat kS
  have inStack : ∀ p, e.state.sp.toNat - B ≤ p.toNat → p.toNat < e.state.sp.toNat → stack e p := by
    intro p h1 h2; unfold stack; rw [hB]; exact ⟨h1, h2⟩
  have Lstack : ∀ p, L p → stack e p := fun p hp => inStack p (by have := hL p hp; omega) (hL p hp).2
  have perm : ∀ p, stack e p → t.mem.canRead p 1 = true ∧ t.mem.canWrite p 1 = true := fun p hp =>
    ⟨(keepT p).1 (A.stackPerm p hp).1, by rw [(keepT p).2]; exact (A.stackPerm p hp).2⟩
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl off) t Bc) p → stack e p ∧ p.toNat < e.state.sp.toNat - k := by
    intro p hp
    unfold stack at hp
    rw [callee_sp] at hp
    simp only [calleeEnv] at hp
    rw [tS] at hp
    exact ⟨inStack p (by omega) (by omega), by omega⟩
  show Admissible d (argsF ac) (spec'.stackBound .arm64 (fun p => t.mem.read8 p) ac)
    (spec'.readable (fun p => t.mem.read8 p) ac) (spec'.writable (fun p => t.mem.read8 p) ac) _ _
  rw [hBcEq]
  exact
    { linked := by simp only [calleeEnv]; rw [exec_bl, setPC_mem, mem_writeReg64]; exact linked
      placed := A.placed
      running := by simp only [calleeEnv]; rw [exec_bl, setPC_status, status_writeReg64]; exact run
      pc := by simp only [calleeEnv]; rw [exec_bl, setPC_pc]; exact pcT
      memory := fun p => by rw [callee_mem]
      argRegs := fun i h => by
        have hne : BitVec.ofNat 5 i ≠ 30#5 := by
          intro e30
          have := congrArg BitVec.toNat e30
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
        rw [x, callee_reg _ _ _ _ _ _ hne]; exact args i h
      argFit := fit
      spAligned := by rw [callee_sp]; exact al
      stackBytes := rfl
      stackRoom := by rw [callee_sp, tS]; omega
      stackApart := fun p hp => by
        obtain ⟨hs, lt⟩ := cstack p hp
        obtain ⟨n1, n2, n3⟩ := A.stackApart p hs
        refine ⟨n1, fun r => ?_, fun w => ?_⟩
        · rcases hR p r with h | h | h
          · exact n2 h
          · exact n3 h
          · have := hL p h; omega
        · rcases hW p w with h | h
          · exact n3 h
          · have := hL p h; omega
      dataApart := fun p hp => by
        rcases hW p hp with h | h
        · exact A.dataApart p h
        · exact (A.stackApart p (Lstack p h)).1
      stackPerm := fun p hp => by
        rw [callee_mem]; exact perm p (cstack p hp).1
      readPerm := fun p hp => by
        rw [callee_mem]
        rcases hR p hp with h | h | h
        · exact (keepT p).1 (A.readPerm p h)
        · exact (keepT p).1 (A.writePerm p h).1
        · exact (perm p (Lstack p h)).1
      writePerm := fun p hp => by
        rw [callee_mem]
        rcases hW p hp with h | h
        · have w := A.writePerm p h
          exact ⟨(keepT p).1 w.1, by rw [(keepT p).2]; exact w.2⟩
        · exact perm p (Lstack p h) }

/-- The events from 1352 to the BL at 1364. -/
def afTr (base S L : BitVec 64) : List Event :=
  [pev base 1352 S, aev base 1356 S false (L + 16#64), pev base 1360 S]

structure AfPrep (base : BitVec 64) (S C N : BitVec 64) (t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 1364
  mem : u.mem = t.mem
  sp : u.sp = S
  x0 : u.readReg64 (.gpr 0#5) = C
  x1 : u.readReg64 (.gpr 1#5) = N
  x2 : u.readReg64 (.gpr 2#5) = S + 112#64
  other : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem af_prep {t : State} {C L : BitVec 64} (c : Ctx base sha s F18 W t)
    (pc : t.pc = base + BitVec.ofNat 64 1352)
    (h19 : t.readReg64 (.gpr 19#5) = C) (h20 : t.readReg64 (.gpr 20#5) = L)
    (okN : RdOk s W (L + 16#64)) :
    ∃ u, Seg base sha ret t u (afTr base s.sp L) ∧ Ctx base sha s F18 W u ∧
      AfPrep base s.sp C (s.mem.read64 (L + 16#64)) t u := by
  have tsp : t.sp = s.sp := c.sp
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i1352 (by decide) (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret) c1 r1.pc (by decide) i1356 (by decide) (by decide)
    (by rw [r1.other _ (by decide), h20]) okN
  obtain ⟨u3, s3, c3, r3⟩ := step_addi (ret := ret) c2 r2.pc (by decide) i1360 (by decide) (by decide)
  refine ⟨u3, ?_, c3, ⟨r3.pc, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans s3)
    simp only [afTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r3.mem, r2.mem, r1.mem]
  · rw [c3.sp]
  · rw [r3.other _ (by decide), r2.other _ (by decide), r1.val, h19]
  · rw [r3.other _ (by decide), r2.val]
  · rw [r3.val, readReg64_sp, c2.sp]; rfl
  · intro j h0 h1 h2
    rw [r3.other _ h2, r2.other _ h1, r1.other _ h0]

/-- The argument registers of the call of `ssz_active_fields_word`. -/
theorem af_args {t : State} {m : Bytes} {a : LevelRoot.Args} {xN : Nat}
    (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (LevelRoot.L m a).a)
    (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 xN) :
    ∀ i (h : i < (ssz_active_fields_word.argList (LevelRootCall.afArgs m a xN)).length),
      t.readReg64 (x i) = BitVec.ofNat 64 (ssz_active_fields_word.argList (LevelRootCall.afArgs m a xN))[i] := by
  intro i hi
  simp only [ssz_active_fields_word.argList, LevelRootCall.afArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2

theorem af_fit {m : Bytes} {a : LevelRoot.Args} {xN : Nat} (f1 : a.ctx < 2 ^ 64) (hx : xN < 2 ^ 64) :
    ∀ v ∈ ssz_active_fields_word.argList (LevelRootCall.afArgs m a xN), v < 2 ^ 64 := by
  intro v hv
  simp only [ssz_active_fields_word.argList, LevelRootCall.afArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h <;> rw [h]
  · exact f1
  · exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.level + 16)
  · exact hx

theorem af_len (m : Bytes) (a : LevelRoot.Args) (xN : Nat) :
    (ssz_active_fields_word.argList (LevelRootCall.afArgs m a xN)).length ≤ 30 := by
  simp only [ssz_active_fields_word.argList, List.length_cons, List.length_nil]; omega

theorem af_stack (m : Bytes) (a : ActiveFieldsWord.Args) : ActiveFieldsWord.spec.stackBound .arm64 m a = 0 := rfl

/-- The facts after the call of `ssz_active_fields_word`. -/
structure AfOut (e : Env) (m : Bytes) (a : LevelRoot.Args) (t g : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g
  pc : g.pc = e.base + BitVec.ofNat 64 1368
  sp : g.sp = S0 e.state
  regs : ∀ j : BitVec 5, Kept j → g.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  good : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
    (mkEvent e.sha (.bl 0x31c#64) t :: evs)
  steps : evs.length ≤ cst.af
  word : rootAt (fun p => g.mem.read8 p) (S0 e.state + 112#64).toNat =
    LevelRootCall.mixWordOf (LevelRoot.D m a) (LevelRoot.L m a)
  kept : ∀ p, ¬stack e p → g.mem.read8 p = t.mem.read8 p
  ent : ActiveFieldsWord.entry (fun p => t.mem.read8 p) (LevelRootCall.afArgs m a (S0 e.state + 112#64).toNat)
  adm : ssz_active_fields_word.machine.admissible (calleeEnv e.base e.sha (.bl 0x31c#64) t 0)
    (fun p => t.mem.read8 p) (LevelRootCall.afArgs m a (S0 e.state + 112#64).toNat)
  cw : DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0x31c#64) t 0).state g evs

abbrev xA (s : State) : Nat := (S0 s + 112#64).toNat

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args}

theorem xA_toNat {s : State} (h : 144 ≤ s.sp.toNat) : xA s = s.sp.toNat - 144 + 112 :=
  frame_toNat h (c := 112) (by omega)

theorem x_wall (he : LevelRoot.entry m a) (A : Adm e m a) {p : BitVec 64}
    (h : Ssz.Layout.Within (xA e.state) 32 p) : Wall e m a p := by
  have hr := room he A
  have hx := xA_toNat hr.1
  have hfit : xA e.state + 32 ≤ 2 ^ 64 := by rw [hx]; have := e.state.sp.isLt; omega
  have h' := (within_nat_iff hfit p).mpr h
  have e1 : BitVec.ofNat 64 (xA e.state) = S0 e.state + 112#64 := by
    unfold xA; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e1] at h'
  exact Or.inr (Or.inr (within112 h'))

theorem call_af (he : LevelRoot.entry m a) (A : Adm e m a) (hm2 : (LevelRoot.L m a).mixin = 2) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t)
    (pc : t.pc = e.base + BitVec.ofNat 64 1364) (sp : t.sp = S0 e.state)
    (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (LevelRoot.L m a).a)
    (h2 : t.readReg64 (.gpr 2#5) = S0 e.state + 112#64)
    (hs : LevelRootCall.ActiveSetup m (fun p => t.mem.read8 p) a (xA e.state)) :
    ∃ g evs, Seg e.base e.sha ret t g (mkEvent e.sha (.bl 0x31c#64) t :: evs) ∧ AfOut e m a t g evs := by
  have r := room he A
  have hb := bound he
  have haf : afStack .arm64 = 0 := rfl
  have al := A.spAligned
  obtain ⟨entA, resA, rdA, wrA⟩ := LevelRootCall.activeFields_call he hs hm2
  generalize hmh : (fun p => t.mem.read8 p) = mh at hs entA resA rdA wrA
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 144 := by rw [sp, S0_eq]
  have pcT : t.pc + 0x31c#64 = e.base + BitVec.ofNat 64 2160 := by rw [pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem t.mem := (enter_keep _).trans c.keep
  have xN : xA e.state = e.state.sp.toNat - 144 + 112 := xA_toNat r.1
  have admA : ssz_active_fields_word.machine.admissible (calleeEnv e.base e.sha (.bl 0x31c#64) t 0) mh
      (LevelRootCall.afArgs m a (xA e.state)) := by
    rw [← hmh]
    refine callee_adm_L (k := 144) (L := fun p => Ssz.Layout.Within (xA e.state) 32 p) A keepT c.linked c.running
      (by omega) spu (af_stack _ _) (by omega)
      (by rw [sp]; exact S0_aligned al r.1) pcT
      (af_args h0 h1 (by rw [h2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]))
      (af_len _ _ _)
      (af_fit (fit A).1 (S0 e.state + 112#64).isLt) ?_ ?_ ?_
    · intro p hp
      unfold Ssz.Layout.Within at hp
      rw [xN] at hp
      omega
    · intro p hp
      rw [hmh] at hp
      exact Or.inl (rdA p hp)
    · intro p hp
      rw [hmh] at hp
      exact Or.inr (wrA p hp)
  have callee := equal_at ssz_active_fields_word.equal entA admA
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0x31c#64) t 0) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, sp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0x31c#64) t 0) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  have inX : ∀ p, Ssz.Layout.Within (xA e.state) 32 p → stack e p := fun p hp => by
    unfold Ssz.Layout.Within at hp; rw [stack_iff A]; have := hb.2.1; omega
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch, cwalk⟩ := step_lcall_x (ret := ret) c pc (by decide) i1364
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admA callee
    (fun p hp => by
      rcases hp with h | h
      · exact x_wall he A (wrA p h)
      · exact Or.inr (Or.inl (cstack p h)))
  have gR := G.reads
  have gW := G.writes
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0x31c#64) t 0) evs, c ∈ names :=
    fun c hc => (List.not_mem_nil (G.calls c hc)).elim
  have gT : evs.length ≤ cst.af := by
    have h : evs.length ≤ ssz_active_fields_word.stepBound mh (LevelRootCall.afArgs m a (xA e.state)) := G.steps
    have lt := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt mh ((LevelRootCall.afArgs m a (xA e.state)).node + 8)
    simp only [ssz_active_fields_word.stepBound] at h
    have e1 : cst.af = 13 * 2 ^ 64 + 9 := rfl
    omega
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0x31c#64) t 0) evs ≤ 0 := G.stack
  have gRes : ActiveFieldsWord.result mh (LevelRootCall.afArgs m a (xA e.state))
      (project (calleeEnv e.base e.sha (.bl 0x31c#64) t 0) g evs).status (fun p => g.mem.read8 p) := G.result
  clear G
  refine ⟨g, evs, sg, ⟨cg, ?_, ?_, gregs, ?_, ?_, ?_, ?_,
    (by rw [hmh]; exact entA),
    (by rw [hmh]; exact admA), cwalk⟩⟩
  · rw [gpc]
  · rw [gsp, sp]
  · have gb : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 0x31c#64) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h144 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by bv_omega
        rw [h144]; omega
      · rw [pcT, name_at 2160 _ name2160 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 144) (Bc := 0) inner gR gW gC gS ?_ ?_
        (fun c hc => hc) r.1 (by rw [callee_sp, spu]) (Nat.zero_le _) (by omega)
      · intro p hp hs'
        rcases hp with h | h
        · exact Or.inl (rdA p h)
        · exact absurd (inX p (wrA p h)) hs'
      · intro p hp hs'
        exact absurd (inX p (wrA p hp)) hs'
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · exact gT
  · exact (resA _ _ gRes).2
  · intro p hp
    exact unch p (fun w => hp (inX p (wrA p w))) (fun h => hp (inner.sub p h))

end

end Ssz.ARM64.ssz_level_root
