import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Merge

/-!
The exit of the merge loop of `ssz_subtree_root` (`merge_end`, bit `j` of `k` clear:
`tbz` to 6180) and the whole merge loop against `mergeRun` (`merge_loop`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.SubtreeArith
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def mergeEndTr (base S : BitVec 64) : List Event :=
  [aev base 6132 S false (S + 120#64), pev base 6136 S, pev base 6140 S]

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem merge_end (he : SubtreeRoot.entry m a) (A : Adm e m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1)
    {k j : Nat} {Fr : Frontier} {hc : ByteArray} (M : MSt e m a s1 t k j Fr hc)
    (hj : j < 64) (hb : k.testBit j = false) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (mergeEndTr e.base (S0 e.state)) ∧
      MEnd e m a s1 u k j Fr hc := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have sp0 : t.sp = S0 e.state := M.ctx.sp.trans hs1
  obtain ⟨u1, s1', c1', r1⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) M.ctx M.pc (by decide) i6132 (by decide)
    (by decide) (by rw [sp0]; exact al)
    (by rw [sp0]; exact frame_rd he A ((enter_keep _).trans (Ctx.trans c1 M.ctx fl18).keep) (c := 120) (by omega))
  rw [sp0, M.j] at r1
  rw [sp0] at s1'
  obtain ⟨u2, s2, c2, r2⟩ := step_lsrv (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i6136 (by decide)
    (by decide)
  rw [r1.val, r1.other _ (by decide), M.x26, shr_ofNat hj] at r2
  obtain ⟨u, s3, c3, j3⟩ := step_tbz_taken (ret := e.state.readReg64 (x 30)) (d := 6180) c2 r2.pc (by decide) i6140
    (by decide) (by rw [r2.val, bit_ofNat hj, hb])
  have mu : u.mem = t.mem := by rw [j3.mem, r2.mem, r1.mem]
  refine ⟨u, ?_, ⟨c3, j3.pc, ?_, by rw [mu]; exact M.j, inv_of_same he M.inv (fun p _ => by rw [mu])
    (by have w := M.inv.walk; rw [← mu] at w; exact w) (fun h => by have w := M.inv.lwz h; rw [← mu] at w; exact w),
    by rw [← M.h, mu]⟩⟩
  · have h := s1'.trans (s2.trans s3)
    rw [hs1] at h
    simpa only [mergeEndTr, List.cons_append, List.nil_append] using h
  · rw [j3.regs, r2.other _ (by decide), r1.other _ (by decide), M.x26]

theorem good_mergeEnd (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) (mergeEndTr e.base (S0 e.state)) := by
  have d := S0_dist he A
  apply good_of_own
  intro ev hev
  simp only [mergeEndTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl
  · exact ownOk_frame he A (c := 120) (by omega)
  · exact ownOk_pev d
  · exact ownOk_pev d

theorem merge_loop (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {k : Nat} (hk : k < mm m a) {Fr : Frontier} :
    ∀ n j hc t, k + 1 - 2 ^ j = n → k % 2 ^ j = 2 ^ j - 1 → MSt e m a s1 t k j Fr hc →
      ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
        MEnd e m a s1 u k (mergeRun Fr k j hc).1 Fr (mergeRun Fr k j hc).2 ∧
        Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧
        evs.length + 6305 * j ≤ 6305 * 64 + 3 := by
  have hk1 : k + 1 < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.merge_k_lt _ _ _ _ (cnt_lt m a) hk
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro j hc t hn h1 M
    have hj : j < 64 := Ssz.Proofs.Reference.MerkleWalkBounds.merge_j_lt k j h1 hk1
    by_cases hb : k.testBit j
    · have hge := Nat.ge_two_pow_of_testBit hb
      have hjd : j ≤ dp m a := bit_le he hk (by omega) hj
      have hb' : k / 2 ^ j % 2 = 1 := by rw [bit_eq] at hb; simpa using hb
      obtain ⟨u1, evs1, sg1, M1, g1, l1⟩ := merge_turn he A hz c1 so M hj hjd hb (by omega)
      have hp := pow_pos' j
      have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
      obtain ⟨u, evs2, sg2, E, g2, l2⟩ := ih (k + 1 - 2 ^ (j + 1)) (by omega) (j + 1) _ u1 rfl
        (low_step k j h1 hb') M1
      rw [mergeRun, dif_pos hb]
      refine ⟨u, _, sg1.trans sg2, E, g1.append g2, ?_⟩
      rw [List.length_append]
      omega
    · obtain ⟨u, sg, E⟩ := merge_end he A c1 M hj (by simpa using hb)
      rw [mergeRun, dif_neg hb]
      exact ⟨u, _, sg, E, good_mergeEnd he A, by simp only [mergeEndTr, List.length_cons, List.length_nil]; omega⟩

end

end Ssz.ARM64.ssz_subtree_root.T
