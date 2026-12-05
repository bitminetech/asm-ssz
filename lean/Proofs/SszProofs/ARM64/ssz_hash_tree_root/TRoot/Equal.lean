import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TRoot.Body2

/-!
`ssz_level_root` under the induction: from the `EqualAt` of `ssz_subtree_root` at
every smaller measure, `EqualAt` of `ssz_level_root` with the cumulative stack
bound `rootStack` and the step bound `rootSteps`.
-/

namespace Ssz.ARM64.ssz_level_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args}

/-- The ENTER events and the prologue, towards the guarantees. -/
theorem good_head (he : LevelRoot.entry m a) (A : Adm e m a) :
    Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
      (enterTrace e.base 1056 e.state.sp 144 ++ preTr e.base e.state) := by
  have d := S0_dist he A
  have r := room he A
  have fp : e.state.sp + (0 - BitVec.ofNat 64 144) = S0 e.state := (S0_eq' _).symm
  have pr : ∀ c, c + 16 ≤ 96 → ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨
      Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p → stack e p ∨ image e p ∨
      ((true = true → LevelRoot.writable m a p) ∧
        (true = false → LevelRoot.readable m a p ∨ LevelRoot.writable m a p)) := by
    intro c hc p hp
    left
    rcases hp with hp | hp
    · exact frame_within he A (by omega : c + 8 ≤ 144) hp
    · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [e1] at hp
      exact frame_within he A (by omega : c + 8 + 8 ≤ 144) hp
  have pr0 := pr 0 (by omega)
  rw [BitVec.add_zero] at pr0
  apply good_of_own
  intro ev hev
  simp only [enterTrace, preTr, fp, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact ownOk_pairEvent (by simp) pr0
  · exact ownOk_plainEvent d
  · exact ownOk_pairEvent d (pr 16 (by omega))
  · exact ownOk_pairEvent d (pr 32 (by omega))
  · exact ownOk_pairEvent d (pr 48 (by omega))
  · exact ownOk_pairEvent d (pr 64 (by omega))
  · exact ownOk_pairEvent d (pr 80 (by omega))
  · exact ownOk_pev' he A
  · exact ownOk_pev' he A
  · exact ownOk_pev' he A
  · exact ownOk_pev' he A
  · exact ownOk_frame he A (c := 96) (by omega)
  · exact ownOk_level he A (k := 40) (by omega)
  · exact ownOk_frame he A (c := 104) (by omega)
  all_goals exact ownOk_pev' he A

/-- `EqualAt` from one known run with its guarantees. -/
theorem root_finish (he : LevelRoot.entry m a) {fn : State} {L : List Event}
    (walk : Walk e.base e.sha (e.state.readReg64 (x 30)) e.state fn L)
    (G : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) L)
    (len : L.length ≤ stRoot m a) (rt : Returned e fn) (x0 : fn.readReg64 (x 0) = 0#64)
    (res : LevelRoot.result m a Status.OK (fun p => fn.mem.read8 p))
    (kept : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → fn.mem.read8 p = m p) :
    EqualAt rootSpecT stRoot rootMT e m a := by
  have hst : (fn.readReg64 (x 0)).toNat = Status.OK := by rw [x0]; rfl
  refine ⟨⟨fn, _, _, walk.1, rfl⟩, ?_⟩
  rintro f' run ⟨evs', walk', hrun⟩
  obtain ⟨h1, h2⟩ := walk'.unique walk.1
  subst h1 h2 hrun
  refine ⟨?_, rt⟩
  exact
    { result := by erw [rootSpecT_result, project_status, hst]; exact res
      writes := fun p hp => by rw [rootSpecT_writable]; erw [project_writes] at hp; exact G.wr p hp
      reads := fun p hp => by rw [rootSpecT_readable, rootSpecT_writable]; erw [project_reads] at hp; exact G.rd p hp
      unchanged := fun p hw hs => by rw [rootSpecT_writable] at hw; erw [project_after]; exact kept p hw hs
      rollback := fun h => absurd (by erw [project_status, hst]; rfl) h
      calls := fun c hc => by rw [rootSpecT_callees]; erw [project_calls] at hc; exact G.cl c hc
      stack := by erw [rootSpecT_stack, project_stack]; exact stackUse_le G.st
      steps := by erw [project_steps]; exact len }

theorem root_step (he : LevelRoot.entry m a) (adm : rootMT.admissible e m a) (ih : IHSub m a) :
    EqualAt rootSpecT stRoot rootMT e m a := by
  have A := adm_of adm
  obtain ⟨u, sgH, c0, po⟩ := head (ret := e.state.readReg64 (x 30)) he A
  obtain ⟨f, evs1, sgS, so⟩ := call_sub (ret := e.state.readReg64 (x 30)) he A ih c0 po
  obtain ⟨fn, evs2, hF⟩ := after_sub he A c0 po so
  obtain ⟨w, rt, x0, g2, len2, res, kept⟩ := hF
  have walk := sgH.walk (sgS.walk w)
  have G := (good_head he A).append (so.good.append g2)
  refine root_finish he walk G ?_ rt x0 res kept
  have h1 := so.steps
  have h2 := steps_root_sub cst K (rootLv m a)
  simp only [List.length_append, List.length_cons, enterTrace, preTr, List.length_nil]
  unfold stRoot
  have : cst.root + cst.hp = 6357 := rfl
  omega

end

end Ssz.ARM64.ssz_level_root.T
