import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Close5

/-!
The closing loop of `ssz_subtree_root` against `closeRun`: one turn (`close_turn`) and
all turns from `j` to `depth` (`close_loop`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem close_turn (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : CSt e m a s1 t j pend hc Fr) (hj : j < dp m a) :
    ∃ u evs p' h', Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧ CSt e m a s1 u (j + 1) p' h' Fr ∧
      closeRun Fr (mm m a) (dp m a) j pend hc = closeRun Fr (mm m a) (dp m a) (j + 1) p' h' ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧ evs.length ≤ 6325 := by
  have d := S0_dist he A
  obtain ⟨u1, s1', C1, x10⟩ := close_head he c1 so C hj
  have g1 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
      (closeHeadTr e.base (S0 e.state)) := good_of_own fun ev hev => by
    simp only [closeHeadTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> exact ownOk_pev d
  have g3 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
      (closeIncTr e.base (S0 e.state)) := good_of_own fun ev hev => by
    simp only [closeIncTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl <;> exact ownOk_pev d
  by_cases hb : (mm m a).testBit j
  · obtain ⟨u2, evs2, s2, C2, g2, l2⟩ := close_set he A hz c1 so C1 hj x10 hb
    obtain ⟨u, s3, C3⟩ := close_inc he c1 C2
    refine ⟨u, _, _, _, s1'.trans (s2.trans s3), C3, ?_, g1.append (g2.append g3), ?_⟩
    · rw [closeRun, if_pos hj, if_pos hb]
      cases pend <;> simp
    · simp only [List.length_append, closeHeadTr, closeIncTr, List.length_cons, List.length_nil]; omega
  · obtain ⟨u2, evs2, s2, C2, g2, l2⟩ := close_clear he A hz c1 so C1 hj x10 (by simpa using hb)
    obtain ⟨u, s3, C3⟩ := close_inc he c1 C2
    refine ⟨u, _, _, _, s1'.trans (s2.trans s3), C3, ?_, g1.append (g2.append g3), ?_⟩
    · rw [closeRun, if_pos hj, if_neg hb]
      cases pend <;> simp
    · simp only [List.length_append, closeHeadTr, closeIncTr, List.length_cons, List.length_nil]; omega

theorem close_loop (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1) {Fr : Frontier} :
    ∀ n j pend hc t, dp m a - j = n → j ≤ dp m a → CSt e m a s1 t j pend hc Fr →
      ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
        CSt e m a s1 u (dp m a) (closeRun Fr (mm m a) (dp m a) j pend hc).1
          (closeRun Fr (mm m a) (dp m a) j pend hc).2 Fr ∧
        Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧ evs.length ≤ n * 6325
  | 0, j, pend, hc, t, hn, hj, C => by
    have hjd : j = dp m a := by omega
    rw [closeRun, if_neg (by omega)]
    subst hjd
    exact ⟨t, [], Seg.nil _, C, Good.nil _ _ _ _ _, by simp⟩
  | n + 1, j, pend, hc, t, hn, hj, C => by
    obtain ⟨u1, evs1, p', h', s1', C1, hr, g1, l1⟩ := close_turn he A hz c1 so C (by omega)
    obtain ⟨u, evs2, s2, C2, g2, l2⟩ := close_loop he A hz c1 so n (j + 1) p' h' u1 (by omega) (by omega) C1
    rw [hr]
    refine ⟨u, _, s1'.trans s2, C2, g1.append g2, ?_⟩
    rw [List.length_append, Nat.succ_mul]
    omega

end

end Ssz.ARM64.ssz_subtree_root.T
