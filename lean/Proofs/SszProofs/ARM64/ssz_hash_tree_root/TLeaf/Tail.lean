import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Head

/-!
The end of `ssz_level_leaf`: `mov x0, #0` (1016), LEAVE and RET (1020), and the
guarantees of the ENTER and LEAVE events.
-/

namespace Ssz.ARM64.ssz_level_leaf.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem tail (he : LevelLeaf.entry m a) (A : Adm e m a) {W : BitVec 64 → Prop} {f : State}
    (hW : ∀ p, Within (e.state.sp + (0 - BitVec.ofNat 64 96)) 96 p → ¬W p)
    (c : Ctx e.base e.sha (s0 e.state) F18 W f) (pc : f.pc = e.base + BitVec.ofNat 64 1016) :
    ∃ fin, Walk e.base e.sha (e.state.readReg64 (x 30)) f fin
        (pev e.base 1016 (S0 e.state) :: leaveTrace e.base 1020 (S0 e.state) 96) ∧
      fin.mem = f.mem ∧ Returned e fin ∧ fin.readReg64 (x 0) = 0#64 := by
  have r := room he A
  obtain ⟨f1, s1, c1, r1⟩ := step_movz (ret := e.state.readReg64 (x 30)) c pc (by decide) i1016 (by decide)
    (by decide)
  obtain ⟨w, spF, regsF, r18, r0, memF⟩ := leave_ctx leave_code c1 r1.pc (S0_aligned A.spAligned r.1)
    hW (fun k hk => (A.stackPerm _ (frame_byte he A hk)).1) rfl
  refine ⟨_, s1.walk w, by rw [memF, r1.mem], ⟨?_, spF, fun k h1 h2 => regsF k h1 (by omega), r18⟩, ?_⟩
  · rw [w.back]; rfl
  · rw [r0]; show f1.readReg64 (.gpr 0#5) = _; rw [r1.val]; rfl

theorem pr_frame (he : LevelLeaf.entry m a) (A : Adm e m a) {w : Bool} : ∀ c, c + 16 ≤ 96 → ∀ p,
    Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨ Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p →
    stack e p ∨ image e p ∨ ((w = true → LevelLeaf.writable m a p) ∧
      (w = false → LevelLeaf.readable m a p ∨ LevelLeaf.writable m a p)) := by
  intro c hc p hp
  left
  rcases hp with hp | hp
  · exact frame_within he A (by omega : c + 8 ≤ 96) hp
  · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e1] at hp
    exact frame_within he A (by omega : c + 8 + 8 ≤ 96) hp

theorem good_enter (he : LevelLeaf.entry m a) (A : Adm e m a) :
    Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
      (enterTrace e.base 832 e.state.sp 96) := by
  have d := S0_dist he A
  have fp : e.state.sp + (0 - BitVec.ofNat 64 96) = S0 e.state := (S0_eq' _).symm
  have pr0 := pr_frame he A (w := true) 0 (by omega)
  rw [BitVec.add_zero] at pr0
  apply good_of_own
  intro ev hev
  simp only [enterTrace, fp, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pairEvent (by simp) pr0
  · exact ownOk_plainEvent d
  · exact ownOk_pairEvent d (pr_frame he A 16 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 32 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 48 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 64 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 80 (by omega))

theorem good_tail (he : LevelLeaf.entry m a) (A : Adm e m a) :
    Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
      (pev e.base 1016 (S0 e.state) :: leaveTrace e.base 1020 (S0 e.state) 96) := by
  apply good_of_own
  have d := S0_dist he A
  intro ev hev
  simp only [leaveTrace, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pev d
  · exact ownOk_pairEvent d (pr_frame he A 80 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 64 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 48 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 32 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 16 (by omega))
  · exact ownOk_pairEvent d (by
      have h := pr_frame he A (w := false) 0 (by omega)
      simpa only [BitVec.add_zero] using h)
  · apply ownOk_plainEvent
    have r := room he A
    have h : (e.state.sp - (S0 e.state + BitVec.ofNat 64 96)).toNat = 0 := by
      rw [S0_eq]; bv_omega
    rw [h]; exact Nat.zero_le _

/-- `EqualAt` from one known run with its guarantees. -/
theorem leaf_finish (he : LevelLeaf.entry m a) {fn : State} {L : List Event}
    (walk : Walk e.base e.sha (e.state.readReg64 (x 30)) e.state fn L)
    (G : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a) L)
    (len : L.length ≤ stLeaf m a) (rt : Returned e fn) (x0 : fn.readReg64 (x 0) = 0#64)
    (res : LevelLeaf.result m a Status.OK (fun p => fn.mem.read8 p))
    (kept : ∀ p, ¬LevelLeaf.writable m a p → ¬stack e p → fn.mem.read8 p = m p) :
    EqualAt leafSpecT stLeaf leafMT e m a := by
  have hst : (fn.readReg64 (x 0)).toNat = Status.OK := by rw [x0]; rfl
  refine ⟨⟨fn, _, _, walk.1, rfl⟩, ?_⟩
  rintro f' run ⟨evs', walk', hrun⟩
  obtain ⟨h1, h2⟩ := walk'.unique walk.1
  subst h1 h2 hrun
  refine ⟨?_, rt⟩
  exact
    { result := by erw [leafSpecT_result, project_status, hst]; exact res
      writes := fun p hp => by rw [leafSpecT_writable]; erw [project_writes] at hp; exact G.wr p hp
      reads := fun p hp => by rw [leafSpecT_readable, leafSpecT_writable]; erw [project_reads] at hp; exact G.rd p hp
      unchanged := fun p hw hs => by rw [leafSpecT_writable] at hw; erw [project_after]; exact kept p hw hs
      rollback := fun h => absurd (by erw [project_status, hst]; rfl) h
      calls := fun c hc => by rw [leafSpecT_callees]; erw [project_calls] at hc; exact G.cl c hc
      stack := by erw [leafSpecT_stack, project_stack]; exact stackUse_le G.st
      steps := by erw [project_steps]; exact len }

end

end Ssz.ARM64.ssz_level_leaf.T
