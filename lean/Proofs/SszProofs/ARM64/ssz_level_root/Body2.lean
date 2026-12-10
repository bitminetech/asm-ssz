import SszProofs.ARM64.ssz_level_root.Mid

/-!
`ssz_level_root` from 1316 to its return: the mixin stage (no mixin, length, active fields word).
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut FlagOut pc_next subFlags flags_z)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args}

/-- The tail as `Fin`, from 1388. -/
theorem fin_tail (he : LevelRoot.entry m a) (A : Adm e m a) {g : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g) (pc : g.pc = e.base + BitVec.ofNat 64 1388)
    (res : LevelRoot.result m a Status.OK (fun p => g.mem.read8 p))
    (kept : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → g.mem.read8 p = m p) :
    ∃ fin, FinOut e m a g fin (pev e.base 1388 (S0 e.state) :: leaveTrace e.base 1392 (S0 e.state) 144) := by
  obtain ⟨fin, w, fm, ret, x0⟩ := tail he A c pc
  have fm' : (fun p => fin.mem.read8 p) = fun p => g.mem.read8 p := by rw [fm]
  refine ⟨fin, w, ret, x0, ?_, by simp [leaveTrace]; have h1 : cst.hp = 6293 := rfl; omega, by rw [fm']; exact res, fun p hw hs => by rw [fm]; exact kept p hw hs⟩
  have h := (good_of_own (names := names) (fun ev hev => by
    simp only [List.mem_singleton] at hev; subst hev; exact ownOk_pev' he A) :
      Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) [pev e.base 1388 (S0 e.state)]).append
    (good_leave he A)
  simpa only [List.singleton_append] using h

/-- The `Level` bytes are not `ssz_hash_pair`'s writable bytes. -/
theorem level_notHW (he : LevelRoot.entry m a) {mh : Bytes} {xN : Nat} (hctx : SameBytes m mh a.ctx 64)
    {p : Crypto.Baseline.Address} (hp : Ssz.Layout.Within a.level 80 p) :
    ¬HashPair.writable mh (LevelRootCall.hpArgs a xN) p := by
  obtain ⟨_, _, _, _, _, _, _, _, hOL, _, _, hL, _, _, _, _, _, _, _⟩ := id he
  obtain ⟨_, _, hLs, _⟩ := hL
  have hsha : ctxSha mh a.ctx = ctxSha m a.ctx := (ctx_fields_frame hctx).2.2.2.2.1
  intro hw
  unfold HashPair.writable at hw
  simp only [LevelRootCall.hpArgs, HashPair.sha, hsha] at hw
  unfold Ssz.Layout.Apart at hOL hLs; unfold levelSize at hOL hLs
  unfold Ssz.Layout.Within at hp
  rcases hw with hw | hw <;> unfold Ssz.Layout.Within at hw <;> omega

theorem ne_iff (a b : BitVec 64) : ConditionHolds .NE (subFlags a b) = !decide (a = b) := by
  simp only [ConditionHolds, flags_z]

theorem x_stack (he : LevelRoot.entry m a) (A : Adm e m a) {p : BitVec 64}
    (h : Ssz.Layout.Within (xA e.state) 32 p) : stack e p := by
  unfold Ssz.Layout.Within at h
  rw [stack_iff A]
  have := (bound he).2.1
  have hx := xA_toNat (room he A).1
  have r := room he A
  omega

theorem desc_pos (he : LevelRoot.entry m a) : 0 < (descriptorAt m a.desc).size := by
  have hv := he.1.1
  unfold DescriptorValid at hv
  obtain ⟨_, _, h3, _, h5, _, h7, _⟩ := hv
  have : 0 < Ssz.Layout.descFixed := by decide
  omega

theorem active_setup (he : LevelRoot.entry m a) (A : Adm e m a) {M : Bytes}
    (kept0 : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → M p = m p) (hw : SameBytes m M a.work 8) :
    LevelRootCall.ActiveSetup m M a (xA e.state) := by
  have r := room he A
  have al := A.spAligned
  have hxN := xA_toNat r.1
  have ctxF : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have descF : a.desc + (descriptorAt m a.desc).size ≤ 2 ^ 64 := he.1.1.2.1
  have xF : xA e.state + 32 ≤ 2 ^ 64 := by rw [hxN]; have := e.state.sp.isLt; omega
  refine ⟨fun p hp => kept0 p hp.2 (notStack A (Or.inl hp.1)), hw, ⟨by rw [hxN]; omega, xF⟩, ?_, ?_⟩
  · apply MerkleRec.apart_of_disjoint xF ctxF (by omega) (by omega)
    intro p h1 h2
    exact notStack A (Or.inl (Or.inl (Or.inr (Or.inl h2)))) (x_stack he A h1)
  · apply MerkleRec.apart_of_disjoint xF descF (by omega) (desc_pos he)
    intro p h1 h2
    exact notStack A (Or.inl (Or.inl (Or.inl h2))) (x_stack he A h1)

/-- The events of the hash call and the tail, and the callee's entry, admissible entry and walk. -/
def HashShape (e : Env) (m : Bytes) (a : LevelRoot.Args) (t : State) (evs : List Event) : Prop :=
  ∃ g evsH, evs = (mkEvent e.sha (.bl 0xfffffffffffffa98#64) t :: evsH) ++
      (pev e.base 1388 (S0 e.state) :: leaveTrace e.base 1392 (S0 e.state) 144) ∧
    HashPair.entry (fun p => t.mem.read8 p) (LevelRootCall.hpArgs a (xA e.state)) ∧
    ssz_hash_pair.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512)
      (fun p => t.mem.read8 p) (LevelRootCall.hpArgs a (xA e.state)) ∧
    DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512).state g evsH

/-- The facts after the hash call, to the return. -/
structure TailOut (e : Env) (m : Bytes) (a : LevelRoot.Args) (t fin : State) (evs : List Event) : Prop where
  walk : Walk e.base e.sha (e.state.readReg64 (x 30)) t fin evs
  ret : Returned e fin
  x0 : fin.readReg64 (x 0) = 0#64
  good : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) evs
  len : evs.length ≤ 9 + cst.hp
  res : LevelRoot.result m a Status.OK (fun p => fin.mem.read8 p)
  kept : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → fin.mem.read8 p = m p
  shape : HashShape e m a t evs

theorem mix_tail (he : LevelRoot.entry m a) (A : Adm e m a) (hmix : (LevelRoot.L m a).mixin ≠ 0) {f t : State}
    {evs1 : List Event} (mo : MidOut e m a f evs1)
    (ct : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) (pc : t.pc = e.base + BitVec.ofNat 64 1384)
    (sp : t.sp = S0 e.state)
    (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx) (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out)
    (h2 : t.readReg64 (.gpr 2#5) = S0 e.state + 112#64) (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.out)
    (hs : LevelRootCall.MixSetup m (fun p => t.mem.read8 p) a (xA e.state))
    (tbyte : ∀ p, ¬stack e p → t.mem.read8 p = f.mem.read8 p) :
    ∃ fin evs, TailOut e m a t fin evs := by
  obtain ⟨g, evsH, sh, ho⟩ := call_hash (ret := e.state.readReg64 (x 30)) he A hmix ct pc sp h0 h1 h2 h3 hs
  have walkG : WalkOf m (valueLevel (LevelRoot.D m a) m a.node a.slot) (levelAt (fun p => g.mem.read8 p) a.level) := by
    have hF : a.level + 96 ≤ 2 ^ 64 := by have := he.2.2.2.1; unfold Fits levelSize at this; exact this
    have eq : levelAt (fun p => g.mem.read8 p) a.level = levelAt (fun p => f.mem.read8 p) a.level := by
      apply levelAt_congr
      intro i hi
      have hp : Ssz.Layout.Within a.level 80 (addr (a.level + i)) := by
        unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hl : Ssz.Layout.Within a.level levelSize (addr (a.level + i)) := by
        unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega
      have ns := notStack A (Or.inl (Or.inr (Or.inl hl)))
      show g.mem.read8 _ = f.mem.read8 _
      rw [ho.kept _ (level_notHW he hs.ctxSame hp) ns, tbyte _ ns]
    rw [eq]; exact mo.walk
  obtain ⟨fin, w, ret, x0, gf, len, res, kept⟩ := fin_tail he A ho.ctx ho.pc (ho.res walkG)
    (fun p hw hs' => by
      rw [ho.kept p (fun h => hw (ho.wr p h)) hs', tbyte p hs']; exact mo.kept0 p hw hs')
  refine ⟨fin, _, ⟨sh.walk w, ret, x0, ?_, ?_, res, kept, g, evsH, rfl, ho.ent, ho.adm, ho.cw⟩⟩
  · have h := ho.good.append gf
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
  · have hl := ho.steps
    simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    have : cst.hp = 6293 := rfl
    omega

def MidShape (e : Env) (m : Bytes) (a : LevelRoot.Args) (evs2 : List Event) : Prop :=
  ((LevelRoot.L m a).mixin = 0 → evs2 = [aev e.base 1316 (S0 e.state) false (rL e.state + 48#64)] ++
      ([pev e.base 1320 (S0 e.state)] ++ (pev e.base 1388 (S0 e.state) :: leaveTrace e.base 1392 (S0 e.state) 144))) ∧
  ((LevelRoot.L m a).mixin = 1 → ∃ t evsT, evs2 = [aev e.base 1316 (S0 e.state) false (rL e.state + 48#64)] ++
      ([pev e.base 1320 (S0 e.state)] ++ ([pev e.base 1324 (S0 e.state)] ++ ([pev e.base 1328 (S0 e.state)] ++
      (lenTr e.base (S0 e.state) (rL e.state) ++ (prepTr e.base (S0 e.state) ++ evsT))))) ∧
    t.pc = e.base + BitVec.ofNat 64 1384 ∧ t.sp = S0 e.state ∧
    (∀ p, ¬LevelRoot.writable m a p → ¬stack e p → t.mem.read8 p = m p) ∧ HashShape e m a t evsT) ∧
  ((LevelRoot.L m a).mixin = 2 → ∃ tA g evsA t evsT, evs2 = [aev e.base 1316 (S0 e.state) false (rL e.state + 48#64)] ++
      ([pev e.base 1320 (S0 e.state)] ++ ([pev e.base 1324 (S0 e.state)] ++ ([pev e.base 1328 (S0 e.state)] ++
      (afTr e.base (S0 e.state) (rL e.state) ++ ((mkEvent e.sha (.bl 0x31c#64) tA :: evsA) ++
      (prepTr e.base (S0 e.state) ++ evsT)))))) ∧
    tA.pc = e.base + BitVec.ofNat 64 1364 ∧ tA.sp = S0 e.state ∧
    (∀ p, ¬LevelRoot.writable m a p → ¬stack e p → tA.mem.read8 p = m p) ∧
    ActiveFieldsWord.entry (fun p => tA.mem.read8 p) (LevelRootCall.afArgs m a (xA e.state)) ∧
    ssz_active_fields_word.machine.admissible (calleeEnv e.base e.sha (.bl 0x31c#64) tA 0)
      (fun p => tA.mem.read8 p) (LevelRootCall.afArgs m a (xA e.state)) ∧
    DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0x31c#64) tA 0).state g evsA ∧
    t.pc = e.base + BitVec.ofNat 64 1384 ∧ t.sp = S0 e.state ∧
    (∀ p, ¬LevelRoot.writable m a p → ¬stack e p → t.mem.read8 p = m p) ∧ HashShape e m a t evsT)

theorem after_mid (he : LevelRoot.entry m a) (A : Adm e m a) {f : State} {evs1 : List Event}
    (mo : MidOut e m a f evs1) :
    ∃ fin evs2, FinOut e m a f fin evs2 ∧ MidShape e m a evs2 := by
  have r := room he A
  have kept0 := mo.kept0
  have ok48 : RdOk (s0 e.state) (Wall e m a) (rL e.state + 48#64) := by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, rL_add A]; exact level_rd he A (by omega)
  obtain ⟨f1, s1, c1, r1⟩ := step_ld (ret := e.state.readReg64 (x 30)) mo.ctx mo.pc (by decide) i1316
    (by decide) (by decide) mo.x20 ok48
  have x9 : f1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (LevelRoot.L m a).mixin := by
    rw [r1.val, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, rL_add A, level_val he A (by omega)]; rfl
  obtain ⟨hml, hlen⟩ := Ssz.Proofs.Reference.LevelWalk.level_mixin _ m a.node a.slot _ he.2.1
  have own2 : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
      [aev e.base 1316 (S0 e.state) false (rL e.state + 48#64), pev e.base 1320 (S0 e.state)] := by
    apply good_of_own
    intro ev hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl
    · exact ownOk_level he A (k := 48) (by omega)
    · exact ownOk_pev' he A
  by_cases hmix : (LevelRoot.L m a).mixin = 0
  · obtain ⟨f2, s2, c2, j2⟩ := step_cbz_taken (ret := e.state.readReg64 (x 30)) (d := 1388) c1 r1.pc (by decide)
      i1320 (by decide) (by rw [x9, hmix])
    have m2 : f2.mem = f.mem := by rw [j2.mem, r1.mem]
    have m2' : (fun p => f2.mem.read8 p) = fun p => f.mem.read8 p := by rw [m2]
    obtain ⟨fin, w, ret, x0, g, len, res, kept⟩ := fin_tail he A c2 j2.pc (by rw [m2']; exact mo.noMix hmix)
      (fun p hw hs => by rw [m2]; exact kept0 p hw hs)
    refine ⟨fin, _, ⟨s1.walk (s2.walk w), ret, x0, ?_, ?_, res, kept⟩, ⟨fun _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩
    · have h := own2.append g
      simpa only [List.cons_append, List.nil_append] using h
    · simp [leaveTrace]
      have h1 : cst.hp = 6293 := rfl
      omega
  · have nz : f1.readReg64 (.gpr 9#5) ≠ 0#64 := by
      rw [x9]; intro h
      apply hmix
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    obtain ⟨f2, s2, c2, j2⟩ := step_cbz_next (ret := e.state.readReg64 (x 30)) c1 r1.pc (by decide) i1320 nz
    obtain ⟨f3, s3, c3, fl3⟩ := step_cmpi (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i1324
    have m3 : f3.mem = f.mem := by rw [fl3.mem, j2.mem, r1.mem]
    have g3 : ∀ j : BitVec 5, j ≠ 9#5 → f3.readReg64 (.gpr j) = f.readReg64 (.gpr j) := fun j hj => by
      rw [fl3.regs, j2.regs, r1.other _ hj]
    have x9' : f3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (LevelRoot.L m a).mixin := by
      rw [fl3.regs, j2.regs, x9]
    have e1 : ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 := by decide
    have x9f2 : f2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (LevelRoot.L m a).mixin := by rw [j2.regs, x9]
    rw [x9f2, e1] at fl3
    have own3 : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
        [pev e.base 1324 (S0 e.state), pev e.base 1328 (S0 e.state)] := by
      apply good_of_own
      intro ev hev
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl <;> exact ownOk_pev' he A
    have f19 : f3.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := by rw [g3 _ (by decide), mo.x19]
    have f20 : f3.readReg64 (.gpr 20#5) = rL e.state := by rw [g3 _ (by decide), mo.x20]
    have f22 : f3.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.out := by rw [g3 _ (by decide), mo.x22]
    have wS : ∀ i, i < 32 → f3.mem.canWrite ((s0 e.state).sp + 112#64 + BitVec.ofNat 64 i) 1 = true := by
      intro i hi
      rw [(c3.keep _).2, m0_eq, enter_canWrite]
      have e1 : (s0 e.state).sp + 112#64 + BitVec.ofNat 64 i =
          e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 (112 + i) := by
        show S0 e.state + 112#64 + BitVec.ofNat 64 i = _
        rw [S0_eq', BitVec.add_assoc, show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add]
      rw [e1]; exact (A.stackPerm _ (frame_byte he A (by omega))).2
    by_cases hm1 : (LevelRoot.L m a).mixin = 1
    · obtain ⟨f4, s4, c4, j4⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c3 fl3.pc (by decide) i1328
        (by rw [fl3.pstate, ne_iff, hm1]; decide)
      have m4 : f4.mem = f.mem := by rw [j4.mem, m3]
      have ok56 : RdOk (s0 e.state) (Wall e m a) (rL e.state + 56#64) := by
        rw [show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, rL_add A]; exact level_rd he A (by omega)
      obtain ⟨t1, sl, cl, lo⟩ := len_steps (ret := e.state.readReg64 (x 30)) (L := rL e.state) c4 j4.pc
        (by rw [j4.regs, f20]) (S0_aligned A.spAligned r.1) ok56 (fun i hi => by rw [j4.mem]; exact wS i hi)
        (fun p hp => Or.inr (Or.inr (within112 hp)))
      have hv : (s0 e.state).mem.read64 (rL e.state + 56#64) = BitVec.ofNat 64 (LevelRoot.L m a).length := by
        rw [show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, rL_add A, level_val he A (by omega)]; rfl
      have t1m : t1.mem = mixMem f.mem (S0 e.state) (BitVec.ofNat 64 (LevelRoot.L m a).length) := by
        rw [lo.mem, j4.mem, m3, hv]
      have g4 : ∀ j : BitVec 5, j ≠ 10#5 → t1.readReg64 (.gpr j) = f3.readReg64 (.gpr j) := fun j hj => by
        rw [lo.other j hj, j4.regs]
      obtain ⟨t2, sp2, cp2, po2⟩ := prep_steps (ret := e.state.readReg64 (x 30)) (C := BitVec.ofNat 64 a.ctx)
        (O := BitVec.ofNat 64 a.out) cl lo.pc (by rw [g4 _ (by decide), f19]) (by rw [g4 _ (by decide), f22])
      have t2m : t2.mem = mixMem f.mem (S0 e.state) (BitVec.ofNat 64 (LevelRoot.L m a).length) := by
        rw [po2.mem, t1m]
      have hs : LevelRootCall.MixSetup m (fun p => t2.mem.read8 p) a (xA e.state) := by
        rw [t2m]; exact mix_setup he A hm1 kept0 mo.out
      obtain ⟨fin, evsT, tl⟩ := mix_tail he A hmix mo cp2 po2.pc po2.sp po2.x0 po2.x1 po2.x2 po2.x3 hs
        (fun p hp => by rw [t2m]; exact mix_byte he A _ _ hp)
      refine ⟨fin, _, ⟨s1.walk (s2.walk (s3.walk (s4.walk (sl.walk (sp2.walk tl.walk))))), tl.ret, tl.x0, ?_, ?_,
        tl.res, tl.kept⟩, ⟨fun h => absurd h hmix, fun _ => ⟨t2, evsT, rfl, po2.pc, po2.sp, fun p hw hs => ?_, tl.shape⟩,
        fun h => absurd h (by omega)⟩⟩
      · have gl : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
            (lenTr e.base (s0 e.state).sp (rL e.state)) := by
          apply good_of_own
          intro ev hev
          simp only [lenTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl
          · exact ownOk_level he A (k := 56) (by omega)
          · exact ownOk_frame he A (c := 112) (by omega)
          · exact ownOk_frame he A (c := 120) (by omega)
          · exact ownOk_framePair he A (c := 128) (by omega)
          · exact ownOk_pev' he A
        have gp : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
            (prepTr e.base (s0 e.state).sp) := by
          apply good_of_own
          intro ev hev
          simp only [prepTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl <;> exact ownOk_pev' he A
        have h := own2.append (own3.append (gl.append (gp.append tl.good)))
        simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
      · have hl := tl.len
        simp only [List.length_append, List.length_cons, List.length_nil, lenTr, prepTr]
        omega
      · rw [t2m, mix_byte he A _ _ hs]; exact kept0 p hw hs
    · have hm2 : (LevelRoot.L m a).mixin = 2 := by omega
      obtain ⟨f4, s4, c4, j4⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 1352) c3 fl3.pc
        (by decide) i1328 (by decide) (by rw [fl3.pstate, ne_iff, hm2]; decide)
      have m4 : f4.mem = f.mem := by rw [j4.mem, m3]
      have ok16 : RdOk (s0 e.state) (Wall e m a) (rL e.state + 16#64) := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, rL_add A]; exact level_rd he A (by omega)
      obtain ⟨t1, sa, ca, ap⟩ := af_prep (ret := e.state.readReg64 (x 30)) (C := BitVec.ofNat 64 a.ctx)
        (L := rL e.state) c4 j4.pc (by rw [j4.regs, f19]) (by rw [j4.regs, f20]) ok16
      have hN : (s0 e.state).mem.read64 (rL e.state + 16#64) = BitVec.ofNat 64 (LevelRoot.L m a).a := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, rL_add A, level_val he A (by omega)]; rfl
      have t1m : t1.mem = f.mem := by rw [ap.mem, m4]
      obtain ⟨g, evsA, sg, ao⟩ := call_af (ret := e.state.readReg64 (x 30)) he A hm2 ca ap.pc ap.sp ap.x0
        (by rw [ap.x1, hN]) ap.x2
        (by
          have hh := active_setup he A (M := fun p => t1.mem.read8 p) (fun p hw hs => by
            rw [t1m]; exact kept0 p hw hs) (by
            rw [t1m]; exact mo.work)
          exact hh)
      have gm : ∀ p, ¬stack e p → g.mem.read8 p = f.mem.read8 p := fun p hp => by
        rw [ao.kept p hp, t1m]
      have g1 : ∀ j : BitVec 5, Kept j → g.readReg64 (.gpr j) = f3.readReg64 (.gpr j) := fun j hj => by
        rw [ao.regs j hj, ap.other j (fun h => by subst h; revert hj; unfold Kept; decide) (fun h => by subst h; revert hj; unfold Kept; decide)
          (fun h => by subst h; revert hj; unfold Kept; decide), j4.regs]
      obtain ⟨t2, sp2, cp2, po2⟩ := prep_steps (ret := e.state.readReg64 (x 30)) (C := BitVec.ofNat 64 a.ctx)
        (O := BitVec.ofNat 64 a.out) ao.ctx ao.pc (by rw [g1 _ kept19, f19]) (by rw [g1 _ kept22, f22])
      have hs : LevelRootCall.MixSetup m (fun p => t2.mem.read8 p) a (xA e.state) := by
        have hh := mix_setup_gen he A (M := fun p => t2.mem.read8 p) (fun p hw hs => by
            rw [po2.mem, gm p hs]; exact kept0 p hw hs) (by rw [po2.mem]; exact ao.word) (by
            rw [← mo.out]; apply rootAt_congr; intro i hi
            have hoF : a.out + 32 ≤ 2 ^ 64 := he.2.2.2.2.2.1.2
            have hp : Ssz.Layout.Within a.out 32 (addr (a.out + i)) := by
              unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            show t2.mem.read8 _ = f.mem.read8 _
            rw [po2.mem, gm _ (notStack A (Or.inr (Or.inl hp)))])
        exact hh
      obtain ⟨fin, evsT, tl⟩ := mix_tail he A hmix mo cp2 po2.pc po2.sp po2.x0 po2.x1 po2.x2 po2.x3 hs
        (fun p hp => by rw [po2.mem, gm p hp])
      refine ⟨fin, _, ⟨s1.walk (s2.walk (s3.walk (s4.walk (sa.walk (sg.walk (sp2.walk tl.walk)))))), tl.ret, tl.x0, ?_, ?_,
        tl.res, tl.kept⟩, ⟨fun h => absurd h hmix, fun h => absurd h (by omega), fun _ => ⟨t1, g, evsA, t2, evsT, rfl,
        ap.pc, ap.sp, fun p hw hs => ?_, ao.ent, ao.adm, ao.cw, po2.pc, po2.sp, fun p hw hs => ?_, tl.shape⟩⟩⟩
      · have ga : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
            (afTr e.base (s0 e.state).sp (rL e.state)) := by
          apply good_of_own
          intro ev hev
          simp only [afTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
          rcases hev with rfl | rfl | rfl
          · exact ownOk_pev' he A
          · exact ownOk_level he A (k := 16) (by omega)
          · exact ownOk_pev' he A
        have gp : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
            (prepTr e.base (s0 e.state).sp) := by
          apply good_of_own
          intro ev hev
          simp only [prepTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl <;> exact ownOk_pev' he A
        have h := own2.append (own3.append (ga.append (ao.good.append (gp.append tl.good))))
        simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
      · have hl := tl.len
        have hs' := ao.steps
        simp only [List.length_append, List.length_cons, List.length_nil, afTr, prepTr]
        omega
      · rw [t1m]; exact kept0 p hw hs
      · rw [po2.mem, gm p hs]; exact kept0 p hw hs

end

end Ssz.ARM64.ssz_level_root
