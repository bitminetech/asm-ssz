import SszProofs.ARM64.ssz_level_leaf.ChildC
import SszProofs.ARM64.ssz_level_leaf.ChildG
import SszProofs.ARM64.MerkleRecSteps

/-!
`ssz_level_leaf` under the induction: from the `EqualAt` of `ssz_level_root` at every
smaller measure, `EqualAt` of `ssz_level_leaf` with the cumulative stack bound
`leafStack` and the step bound `leafSteps` (`leaf_step`, the `LeafStep` of `MerkleRec`).
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds Ssz.Proofs.Reference.CallSite.Measure
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem leafSteps_le (c : ProgressiveBounds.StepConstsP) (K : Nat) {l₁ l₂ : Nat} (h : l₁ ≤ l₂) :
    ProgressiveBounds.leafStepsP c K l₁ ≤ ProgressiveBounds.leafStepsP c K l₂ := by
  induction l₂ with
  | zero => have : l₁ = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases hn : l₁ ≤ n
    · exact Nat.le_trans (ih hn) (ProgressiveBounds.leafStepsP_mono c K n)
    · have : l₁ = n + 1 := by omega
      subst this; exact Nat.le_refl _

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem head (he : LevelLeaf.entry m a) (A : Adm e m a) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) e.state u
        (enterTrace e.base 976 e.state.sp 96 ++ headTr e.base e.state) ∧
      Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) u ∧ HeadOut e.base e.state u := by
  have r := room he A
  have ready : EnterReady e.base e.sha 976 96 e.state :=
    ⟨A.linked, A.running, A.pc, A.spAligned, by decide, by decide, r.1,
      fun k hk => (A.stackPerm _ (frame_byte he A hk)).2⟩
  obtain ⟨_, l7, st7⟩ := enter_run enter_code ready
  obtain ⟨_, pc7, _⟩ := enter_regs e.state 96
  have pc0 : (s0 e.state).pc = e.base + BitVec.ofNat 64 1004 := by
    rw [pc7, A.pc]; simp only [pc_next]
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) (s0 e.state) := Ctx.start l7 st7
  have okM : RdOk (s0 e.state) (W0 e.state) (rL e.state + 0#64) := by
    rw [show rL e.state + 0#64 = rL e.state + BitVec.ofNat 64 0 from rfl, rL_add A 0]
    have hF := level_fit he
    exact rdok0 A (by omega) (fun p hp => Or.inr (Or.inl (by
      unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))) (fun p _ => w0_empty r.1 p)
  obtain ⟨u, sg, cu, ho⟩ := pre (ret := e.state.readReg64 (x 30)) c0 pc0 okM
  exact ⟨u, (enter_seg enter_code ready).trans sg, cu, ho⟩

theorem good_head (he : LevelLeaf.entry m a) (A : Adm e m a) :
    Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
      (enterTrace e.base 976 e.state.sp 96 ++ headTr e.base e.state) := by
  have d := S0_dist he A
  have hF := level_fit he
  refine (good_enter he A).append (good_of_own fun ev hev => ?_)
  simp only [headTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
  any_goals exact ownOk_pev d
  refine ownOk_aev d (fun p hp => Or.inr (Or.inr ⟨fun h => (by cases h), fun _ => Or.inl (Or.inr (Or.inl ?_))⟩))
  rw [show rL e.state + 0#64 = rL e.state + BitVec.ofNat 64 0 from rfl, rL_add A 0,
    within_nat_iff (by omega)] at hp
  unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega

theorem leaf_step (he : LevelLeaf.entry m a) (adm : leafM.admissible e m a) (ih : IHRoot m a) :
    EqualAt leafSpec stLeaf leafM e m a := by
  have A := adm_of adm
  obtain ⟨u, sgH, c0, ho⟩ := head he A
  have gH := good_head he A
  have lenH : (enterTrace e.base 976 e.state.sp 96 ++ headTr e.base e.state).length = 13 := by
    simp [enterTrace, headTr]
  by_cases hp : (LevelLeaf.L m a).mode = modePacked
  · obtain ⟨fin, evs, w, rt, x0, G, len, res, kept⟩ := packed_path he A hp c0 ho
    refine leaf_finish he (sgH.walk w) (gH.append G) ?_ rt x0 res kept
    have h := ProgressiveBounds.steps_leaf_packed cst K (leafLv m a)
    have c : cst.leaf + cst.packed = 320 := rfl
    rw [List.length_append, lenH]
    unfold stLeaf
    omega
  · obtain ⟨f, evs1, sg1, co⟩ := child_call he A hp c0 ho
    have d := S0_dist he A
    have g0 : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a) [pev e.base 1124 (S0 e.state)] :=
      good_of_own fun ev hev => by simp only [List.mem_singleton] at hev; subst hev; exact ownOk_pev d
    have gb : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a) [pev e.base 1164 (S0 e.state)] :=
      good_of_own fun ev hev => by simp only [List.mem_singleton] at hev; subst hev; exact ownOk_pev d
    obtain ⟨l0, hl0⟩ : ∃ l, leafLv m a = l + 1 := ⟨leafLv m a - 1, by have := lv_pos he; omega⟩
    by_cases hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = true
    · obtain ⟨fin, evs, w, rt, x0, G, len, res, kept⟩ := gap_path he A hp hg co
      refine leaf_finish he (sgH.walk (sg1.walk w)) (gH.append (co.good.append G)) ?_ rt x0 res kept
      have h1 := co.steps
      have c : cst.leaf + cst.packed = 320 := rfl
      have h2 := ProgressiveBounds.steps_leaf_root cst K l0
      have c2 : cst.leaf = 64 := rfl
      simp only [List.length_append, lenH]
      unfold stLeaf
      rw [hl0]
      omega
    · have hg' : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false := by simpa using hg
      obtain ⟨f0, sg0, ck⟩ := cl_ok hg' co
      obtain ⟨t, evs2, sg2, len2, g2, mo⟩ := child_mid he A hp hg' ck
      obtain ⟨g, evs3, sg3, ro⟩ := child_root he A hp hg' ih mo
      obtain ⟨u, sgb, cb, jb⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1176) ro.ctx ro.pc (by decide)
        i1164 (by decide)
      obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A
        (frame_notW he A (Wc := LevelLeaf.writable m a) (fun p hp => notStack A (Or.inr hp)) (Bnd m a)) cb jb.pc
      have fm : (fun p => fin.mem.read8 p) = fun p => g.mem.read8 p := by rw [finMem, jb.mem]
      refine leaf_finish he (sgH.walk (sg1.walk (sg0.walk (sg2.walk (sg3.walk (sgb.walk wT))))))
        (gH.append (co.good.append (g0.append (g2.append (ro.good.append (gb.append (good_tail he A)))))))
        ?_ rt x0 ?_ (fun p hw hs => by rw [finMem, jb.mem]; exact ro.kept p hw hs)
      · obtain ⟨l, hl, hle⟩ := ro.lv
        have h1 := co.steps
        have h2 := ProgressiveBounds.steps_leaf_root cst K l
        have h3 := leafSteps_le cst K hl
        have c : cst.leaf = 64 := rfl
        simp only [List.length_append, List.length_cons, lenH, len2, leaveTrace, List.length_nil]
        unfold stLeaf
        omega
      · rw [fm]
        unfold LevelLeaf.result
        dsimp only
        rw [if_neg hp]
        exact ⟨rfl, ro.out, ro.w64, ro.w72, fun _ => ro.wsz⟩

end

/-- The step of `ssz_level_leaf` in the joint induction. -/
theorem leafStep : LeafStep := fun _ _ _ he adm ih => leaf_step he adm ih

end Ssz.ARM64.ssz_level_leaf
