import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TRoot.Body

/-!
`ssz_level_root` from 1136 to its return, both paths.
-/

namespace Ssz.ARM64.ssz_level_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args}

theorem kept19 : Kept 19#5 := Or.inr ⟨by decide, by decide⟩
theorem kept20 : Kept 20#5 := Or.inr ⟨by decide, by decide⟩
theorem kept22 : Kept 22#5 := Or.inr ⟨by decide, by decide⟩

/-- The tail as `Fin`, from 1180. -/
theorem fin_tail (he : LevelRoot.entry m a) (A : Adm e m a) {g : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g) (pc : g.pc = e.base + BitVec.ofNat 64 1180)
    (res : LevelRoot.result m a Status.OK (fun p => g.mem.read8 p))
    (kept : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → g.mem.read8 p = m p) :
    ∃ fin, FinOut e m a g fin (pev e.base 1180 (S0 e.state) :: leaveTrace e.base 1184 (S0 e.state) 144) := by
  obtain ⟨fin, w, fm, ret, x0⟩ := tail he A c pc
  have fm' : (fun p => fin.mem.read8 p) = fun p => g.mem.read8 p := by rw [fm]
  refine ⟨fin, w, ret, x0, ?_, by simp [leaveTrace], by rw [fm']; exact res, fun p hw hs => by rw [fm]; exact kept p hw hs⟩
  have h := (good_of_own (names := names) (fun ev hev => by
    simp only [List.mem_singleton] at hev; subst hev; exact ownOk_pev' he A) :
      Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) [pev e.base 1180 (S0 e.state)]).append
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

theorem after_sub (he : LevelRoot.entry m a) (A : Adm e m a) {u f : State} {evs1 : List Event}
    (c0 : Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u) (po : PreOut e.base e.state u)
    (so : SubOut e m a u f evs1) : ∃ fin evs2, FinOut e m a f fin evs2 := by
  have r := room he A
  have f19 : f.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := by rw [so.regs _ kept19, po.x19, reg0 A]
  have f20 : f.readReg64 (.gpr 20#5) = rL e.state := by rw [so.regs _ kept20, po.x20]
  have f22 : f.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.out := by rw [so.regs _ kept22, po.x22, reg3 A]
  have kept0 : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → f.mem.read8 p = m p := fun p hw hs =>
    (so.kept p hw hs).trans (pre_byte he A c0 hs)
  have ok48 : RdOk (s0 e.state) (Wall e m a) (rL e.state + 48#64) := by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, rL_add A]; exact level_rd he A (by omega)
  obtain ⟨f1, s1, c1, r1⟩ := step_ld (ret := e.state.readReg64 (x 30)) so.ctx so.pc (by decide) i1136
    (by decide) (by decide) f20 ok48
  have x9 : f1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (LevelRoot.L m a).mixin := by
    rw [r1.val, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, rL_add A, level_val he A (by omega)]; rfl
  have ml : (LevelRoot.L m a).mixin < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.level + 48)
  have own2 : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
      [aev e.base 1136 (S0 e.state) false (rL e.state + 48#64), pev e.base 1140 (S0 e.state)] := by
    apply good_of_own
    intro ev hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl
    · exact ownOk_level he A (k := 48) (by omega)
    · exact ownOk_pev' he A
  by_cases hmix : (LevelRoot.L m a).mixin = 0
  · obtain ⟨f2, s2, c2, j2⟩ := step_cbz_taken (ret := e.state.readReg64 (x 30)) (d := 1180) c1 r1.pc (by decide)
      i1140 (by decide) (by rw [x9, hmix])
    have m2 : f2.mem = f.mem := by rw [j2.mem, r1.mem]
    have m2' : (fun p => f2.mem.read8 p) = fun p => f.mem.read8 p := by rw [m2]
    obtain ⟨fin, w, ret, x0, g, len, res, kept⟩ := fin_tail he A c2 j2.pc (by rw [m2']; exact so.noMix hmix)
      (fun p hw hs => by rw [m2]; exact kept0 p hw hs)
    refine ⟨fin, _, s1.walk (s2.walk w), ret, x0, ?_, ?_, res, kept⟩
    · have h := own2.append g
      simpa only [List.cons_append, List.nil_append] using h
    · simp [leaveTrace]
  · have nz : f1.readReg64 (.gpr 9#5) ≠ 0#64 := by
      rw [x9]; intro h
      apply hmix
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ml] at this
      exact this
    obtain ⟨f2, s2, c2, j2⟩ := step_cbz_next (ret := e.state.readReg64 (x 30)) c1 r1.pc (by decide) i1140 nz
    have m2 : f2.mem = f.mem := by rw [j2.mem, r1.mem]
    have g2 : ∀ j, f2.readReg64 (.gpr j) = f1.readReg64 (.gpr j) := j2.regs
    have ok56 : RdOk (s0 e.state) (Wall e m a) (rL e.state + 56#64) := by
      rw [show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, rL_add A]; exact level_rd he A (by omega)
    have wS : ∀ i, i < 32 → f2.mem.canWrite ((s0 e.state).sp + 112#64 + BitVec.ofNat 64 i) 1 = true := by
      intro i hi
      rw [(c2.keep _).2, m0_eq, enter_canWrite]
      have e1 : (s0 e.state).sp + 112#64 + BitVec.ofNat 64 i =
          e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 (112 + i) := by
        show S0 e.state + 112#64 + BitVec.ofNat 64 i = _
        rw [S0_eq', BitVec.add_assoc, show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add]
      rw [e1]; exact (A.stackPerm _ (frame_byte he A (by omega))).2
    obtain ⟨t, sm, ct, mo⟩ := mix_steps (ret := e.state.readReg64 (x 30)) (C := BitVec.ofNat 64 a.ctx)
      (O := BitVec.ofNat 64 a.out) c2 j2.pc
      (by rw [g2, r1.other _ (by decide), f19]) (by rw [g2, r1.other _ (by decide), f20])
      (by rw [g2, r1.other _ (by decide), f22]) (S0_aligned A.spAligned r.1) ok56 wS
      (fun p hp => Or.inr (Or.inr (within112 hp)))
    have hv : (s0 e.state).mem.read64 (rL e.state + 56#64) = BitVec.ofNat 64 (LevelRoot.L m a).length := by
      rw [show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, rL_add A, level_val he A (by omega)]; rfl
    have tmem : t.mem = mixMem f.mem (S0 e.state) (BitVec.ofNat 64 (LevelRoot.L m a).length) := by
      rw [mo.mem, m2, hv]
    have hs : LevelRootCall.MixSetup m (fun p => t.mem.read8 p) a (xA e.state) := by
      rw [tmem]; exact mix_setup he A kept0 so.out
    obtain ⟨g, evsH, sh, ho⟩ := call_hash (ret := e.state.readReg64 (x 30)) he A hmix ct mo.pc mo.sp mo.x0 mo.x1 mo.x2 mo.x3 hs
    have tbyte : ∀ p, ¬stack e p → t.mem.read8 p = f.mem.read8 p := fun p hp => by
      rw [tmem]; exact mix_byte he A _ _ hp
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
      rw [eq]; exact so.walk
    obtain ⟨fin, w, ret, x0, gf, len, res, kept⟩ := fin_tail he A ho.ctx ho.pc (ho.res walkG)
      (fun p hw hs' => by
        rw [ho.kept p (fun h => hw (ho.wr p h)) hs', tbyte p hs']; exact kept0 p hw hs')
    refine ⟨fin, _, s1.walk (s2.walk (sm.walk (sh.walk w))), ret, x0, ?_, ?_, res, kept⟩
    · have gm : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
          (mixTr e.base (s0 e.state).sp (rL e.state)) := by
        apply good_of_own
        intro ev hev
        simp only [mixTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ownOk_level he A (k := 56) (by omega)
        · exact ownOk_frame he A (c := 112) (by omega)
        · exact ownOk_frame he A (c := 120) (by omega)
        · exact ownOk_framePair he A (c := 128) (by omega)
        all_goals exact ownOk_pev' he A
      have h := own2.append (gm.append (ho.good.append gf))
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
    · have hl := ho.steps
      simp only [List.length_append, List.length_cons, List.length_nil, mixTr, leaveTrace]
      omega

end

end Ssz.ARM64.ssz_level_root.T
