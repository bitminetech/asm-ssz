import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Start

/-!
The end of `ssz_subtree_root`: `mov x0, #0` (1672), LEAVE and RET (1676), the
guarantees of those events, and `EqualAt` from one known run (`sub_finish`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

/-- The events of the end. -/
def tailTr (base S : BitVec 64) : List Event := pev base 1672 S :: leaveTrace base 1676 S 128

theorem tail (he : SubtreeRoot.entry m a) (A : Adm e m a) {f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f) (pc : f.pc = e.base + BitVec.ofNat 64 1672) :
    ∃ fin, Walk e.base e.sha (e.state.readReg64 (x 30)) f fin (tailTr e.base (S0 e.state)) ∧
      fin.mem = f.mem ∧ Returned e fin ∧ fin.readReg64 (x 0) = 0#64 := by
  have r := room he A
  obtain ⟨f1, s1, c1, r1⟩ := step_movz (ret := e.state.readReg64 (x 30)) c pc (by decide) i1672 (by decide)
    (by decide)
  obtain ⟨w, spF, regsF, r18, r0, memF⟩ := leave_ctx leave_code c1 r1.pc (S0_aligned A.spAligned r.1)
    (frame_notW he A (fun p hp => notStack A (Or.inr hp)) (Bnd m a))
    (fun k hk => (A.stackPerm _ (frame_byte he A (by omega))).1) rfl
  refine ⟨_, s1.walk w, by rw [memF, r1.mem], ⟨?_, spF, fun k h1 h2 => regsF k h1 (by omega), r18⟩, ?_⟩
  · rw [w.back]; rfl
  · rw [r0]; show f1.readReg64 (.gpr 0#5) = _; rw [r1.val]; rfl

theorem good_tail (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) (tailTr e.base (S0 e.state)) := by
  apply good_of_own
  have d := S0_dist he A
  intro ev hev
  simp only [tailTr, leaveTrace, List.mem_cons, List.mem_nil_iff, or_false] at hev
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
    have h : (e.state.sp - (S0 e.state + BitVec.ofNat 64 128)).toNat = 0 := by
      rw [S0_eq]; bv_omega
    rw [h]; exact Nat.zero_le _

theorem tailTr_length (base S : BitVec 64) : (tailTr base S).length = 8 := rfl

/-- `EqualAt` from one known run with its guarantees. -/
theorem sub_finish {fn : State} {L : List Event}
    (walk : Walk e.base e.sha (e.state.readReg64 (x 30)) e.state fn L)
    (G : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) L)
    (len : L.length ≤ stSub m a) (rt : Returned e fn) (x0 : fn.readReg64 (x 0) = 0#64)
    (res : SubtreeRoot.result m a Status.OK (fun p => fn.mem.read8 p))
    (kept : ∀ p, ¬SubtreeRoot.writable m a p → ¬stack e p → fn.mem.read8 p = m p) :
    EqualAt subSpecT stSub subMT e m a := by
  have hst : (fn.readReg64 (x 0)).toNat = Status.OK := by rw [x0]; rfl
  refine ⟨⟨fn, _, _, walk.1, rfl⟩, ?_⟩
  rintro f' run ⟨evs', walk', hrun⟩
  obtain ⟨h1, h2⟩ := walk'.unique walk.1
  subst h1 h2 hrun
  refine ⟨?_, rt⟩
  exact
    { result := by erw [subSpecT_result, project_status, hst]; exact res
      writes := fun p hp => by rw [subSpecT_writable]; erw [project_writes] at hp; exact G.wr p hp
      reads := fun p hp => by rw [subSpecT_readable, subSpecT_writable]; erw [project_reads] at hp; exact G.rd p hp
      unchanged := fun p hw hs => by rw [subSpecT_writable] at hw; erw [project_after]; exact kept p hw hs
      rollback := fun h => absurd (by erw [project_status, hst]; rfl) h
      calls := fun c hc => by rw [subSpecT_callees]; erw [project_calls] at hc; exact G.cl c hc
      stack := by erw [subSpecT_stack, project_stack]; exact stackUse_le G.st
      steps := by erw [project_steps]; exact len }

end

end Ssz.ARM64.ssz_subtree_root.T
