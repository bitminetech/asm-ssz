import SszProofs.ARM64.ssz_subtree_root.Store

/-!
The leaf loop of `ssz_subtree_root` (label 20) against `leafLoop`: one turn
(`leaf_turn`: leaf call, merge loop, store) and all turns from `k` to `m` (`leaf_loop`).
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.SubtreeArith
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem leaf_turn (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) (ih : IHLeaf m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {k : Nat} {Fr : Frontier} {hv : ByteArray} (L : LSt e m a s1 t k Fr hv) (hk : k < mm m a) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      LSt e m a s1 u (k + 1) (leafTurn (leafF m a) (lo m a) k Fr).1 (leafTurn (leafF m a) (lo m a) k Fr).2 ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧
      evs.length ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.leafStepsP cst K (subLv m a) + cst.loop := by
  have hk1 : k + 1 < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.merge_k_lt _ _ _ _ (cnt_lt m a) hk
  obtain ⟨u1, evs1, sg1, M1, g1, l1⟩ := turn_a he A hz ih c1 so L hk
  obtain ⟨u2, evs2, sg2, E2, g2, l2⟩ := merge_loop he A hz c1 so hk (k + 1 - 2 ^ 0) 0 _ u1 rfl
    (by simp [Nat.mod_one]) M1
  have hlow := mergeRun_low Fr k (k + 1 - 2 ^ 0) 0 (leafF m a (lo m a + k)) rfl (by simp [Nat.mod_one])
  generalize hr : mergeRun Fr k 0 (leafF m a (lo m a + k)) = r at E2 hlow
  obtain ⟨jf, hf⟩ := r
  simp only at E2 hlow
  have hj : jf < 64 := Ssz.Proofs.Reference.MerkleWalkBounds.merge_j_lt k jf hlow hk1
  have hjd : jf ≤ dp m a := bit_le he hk (by have := Nat.mod_le k (2 ^ jf); have := pow_pos' jf; omega) hj
  obtain ⟨u3, sg3, L3⟩ := store_part he A hz c1 so E2 hjd hk1
  have ht : leafTurn (leafF m a) (lo m a) k Fr = (setSlot Fr jf hf, hf) := by
    unfold leafTurn; rw [hr]
  rw [ht]
  refine ⟨u3, _, sg1.trans (sg2.trans sg3), L3, g1.append (g2.append (good_store he A hjd)), ?_⟩
  have c : cst.loop = 64 + 64 * (6293 + 32) := rfl
  simp only [List.length_append, storeTr, copyTr, List.length_cons, List.length_nil]
  omega

theorem leaf_loop (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) (ih : IHLeaf m a)
    {s1 : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1) :
    ∀ n k Fr hv t, mm m a - k = n → k ≤ mm m a → LSt e m a s1 t k Fr hv →
      ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
        LSt e m a s1 u (mm m a) (leafLoop (leafF m a) (lo m a) (mm m a) k Fr hv).1
          (leafLoop (leafF m a) (lo m a) (mm m a) k Fr hv).2 ∧
        Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧
        evs.length ≤ n * (Ssz.Proofs.Reference.CallSite.ProgressiveBounds.leafStepsP cst K (subLv m a) + cst.loop)
  | 0, k, Fr, hv, t, hn, hk, L => by
    have hkm : k = mm m a := by omega
    rw [leafLoop, if_neg (by omega)]
    subst hkm
    exact ⟨t, [], Seg.nil _, L, Good.nil _ _ _ _ _, by simp⟩
  | n + 1, k, Fr, hv, t, hn, hk, L => by
    obtain ⟨u1, evs1, sg1, L1, g1, l1⟩ := leaf_turn he A hz ih c1 so L (by omega)
    obtain ⟨u, evs2, sg2, L2, g2, l2⟩ := leaf_loop he A hz ih c1 so n (k + 1) _ _ u1 (by omega) (by omega) L1
    rw [leafLoop, if_pos (by omega)]
    refine ⟨u, _, sg1.trans sg2, L2, g1.append g2, ?_⟩
    rw [List.length_append, Nat.succ_mul]
    omega

end

end Ssz.ARM64.ssz_subtree_root
