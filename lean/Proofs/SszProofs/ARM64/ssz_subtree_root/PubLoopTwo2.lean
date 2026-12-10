import SszProofs.ARM64.ssz_subtree_root.PubLoopTwo

/-!
The leaf loop of `ssz_subtree_root` in both runs: the leaf call part (`turn_two`), one
leaf turn (`leaf_turn_two`) and all turns (`leaf_loop_two`).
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
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : SubtreeRoot.Args} {s1₁ s1₂ : State}

theorem turn_two (IL : ∀ (m : Bytes) (a : SubtreeRoot.Args), IHLeaf m a) (Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂) (ih : IHP m₁ a) {t₁ t₂ : State} {k : Nat} {Fr₁ Fr₂ : Frontier}
    {hv₁ hv₂ : ByteArray} (L₁ : LSt e₁ m₁ a s1₁ t₁ k Fr₁ hv₁) (L₂ : LSt e₂ m₂ a s1₂ t₂ k Fr₂ hv₂)
    (lv : LvEq a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p)) (hk : k < mm m₁ a) :
    ∃ u₁ u₂ evs₁ evs₂, Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ u₁ evs₁ ∧
      Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ u₂ evs₂ ∧
      MSt e₁ m₁ a s1₁ u₁ k 0 Fr₁ (leafF m₁ a (lo m₁ a + k)) ∧
      MSt e₂ m₂ a s1₂ u₂ k 0 Fr₂ (leafF m₂ a (lo m₂ a + k)) ∧
      SameEv e₁.sha evs₁ evs₂ ∧ LvEq a (fun p => u₁.mem.read8 p) (fun p => u₂.mem.read8 p) := by
  have P := Q.P
  have hk₂ : k < mm m₂ a := by rw [P.mm]; exact hk
  obtain ⟨t9₁, g₁, u₁, evs₁, sg₁, N₁, -, -, cx₁, pc₁, hx₁, lT₁, en₁, ad₁, cw₁, rs₁, l64₁, lU₁⟩ :=
    turn_a_x P.he₁ P.A₁ Q.hz (IL m₁ a) Q.c1₁ Q.so₁ L₁ hk
  obtain ⟨t9₂, g₂, u₂, evs₂, sg₂, N₂, -, -, cx₂, pc₂, hx₂, lT₂, en₂, ad₂, cw₂, rs₂, l64₂, lU₂⟩ :=
    turn_a_x P.he₂ P.A₂ Q.hz₂ (IL m₂ a) Q.c1₂ Q.so₂ L₂ hk₂
  have ne : t9₁.pc + 0xfffffffffffffd74#64 ≠ e₁.sha := by
    have h : t9₁.pc + 0xfffffffffffffd74#64 = e₁.base + BitVec.ofNat 64 976 := by rw [pc₁]; bv_omega
    rw [h]; exact local_ne_sha (by decide) P.A₁.placed
  obtain ⟨se, lvg⟩ := leaf_two P ih hk cx₁ cx₂ (by rw [pc₁, pc₂, P.hb]) ne hx₁ hx₂ (LvEq.keep lv lT₁ lT₂)
    en₁ en₂ ad₁ ad₂ cw₁ cw₂ rs₁ rs₂ l64₁ l64₂
  refine ⟨u₁, u₂, _, _, sg₁, sg₂, N₁, N₂, ?_, LvEq.keep lvg lU₁ lU₂⟩
  rw [← P.S0, ← P.hb]
  exact SameEv.append (SameEv.refl _ _) (SameEv.append se (SameEv.refl _ _))

theorem leaf_turn_two (IL : ∀ (m : Bytes) (a : SubtreeRoot.Args), IHLeaf m a) (Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂) (ih : IHP m₁ a) {t₁ t₂ : State} {k : Nat}
    {Fr₁ Fr₂ : Frontier} {hv₁ hv₂ : ByteArray} (L₁ : LSt e₁ m₁ a s1₁ t₁ k Fr₁ hv₁)
    (L₂ : LSt e₂ m₂ a s1₂ t₂ k Fr₂ hv₂)
    (lv : LvEq a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p)) (hk : k < mm m₁ a) :
    ∃ u₁ u₂ evs₁ evs₂ Fr₁' hv₁' Fr₂' hv₂', Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ u₁ evs₁ ∧
      Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ u₂ evs₂ ∧
      LSt e₁ m₁ a s1₁ u₁ (k + 1) Fr₁' hv₁' ∧ LSt e₂ m₂ a s1₂ u₂ (k + 1) Fr₂' hv₂' ∧
      SameEv e₁.sha evs₁ evs₂ ∧ LvEq a (fun p => u₁.mem.read8 p) (fun p => u₂.mem.read8 p) := by
  have P := Q.P
  have hk1 : k + 1 < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.merge_k_lt _ _ _ _ (cnt_lt m₁ a) hk
  obtain ⟨u1₁, u1₂, evs1₁, evs1₂, sg1₁, sg1₂, M₁, M₂, se1, lv1⟩ := turn_two IL Q ih L₁ L₂ lv hk
  obtain ⟨u2₁, u2₂, evs2₁, evs2₂, sg2₁, sg2₂, E₁, E₂, se2, lv2⟩ :=
    merge_loop_two Q hk (k + 1 - 2 ^ 0) 0 _ _ u1₁ u1₂ rfl (by simp [Nat.mod_one]) M₁ M₂ lv1
  have hlow := mergeRun_low Fr₁ k (k + 1 - 2 ^ 0) 0 (leafF m₁ a (lo m₁ a + k)) rfl (by simp [Nat.mod_one])
  generalize hr : mergeRun Fr₁ k 0 (leafF m₁ a (lo m₁ a + k)) = r at E₁ E₂ hlow
  obtain ⟨jf, hf⟩ := r
  simp only at E₁ E₂ hlow
  have hj : jf < 64 := Ssz.Proofs.Reference.MerkleWalkBounds.merge_j_lt k jf hlow hk1
  have hjd : jf ≤ dp m₁ a :=
    bit_le P.he₁ hk (by have := Nat.mod_le k (2 ^ jf); have := pow_pos' jf; omega) hj
  have hjd₂ : jf ≤ dp m₂ a := by rw [P.dp]; exact hjd
  obtain ⟨u₁, sg3₁, L3₁, mu₁⟩ := store_part_x P.he₁ P.A₁ Q.hz Q.c1₁ Q.so₁ E₁ hjd hk1
  obtain ⟨u₂, sg3₂, L3₂, mu₂⟩ := store_part_x P.he₂ P.A₂ Q.hz₂ Q.c1₂ Q.so₂ E₂ hjd₂ hk1
  refine ⟨u₁, u₂, _, _, _, _, _, _, sg1₁.trans (sg2₁.trans sg3₁), sg1₂.trans (sg2₂.trans sg3₂), L3₁, L3₂,
    se1.append (se2.append ?_),
    LvEq.keep lv2 (by rw [mu₁]; exact lvk_copy P.he₁ hjd _) (by rw [mu₂]; exact lvk_copy P.he₂ hjd₂ _)⟩
  rw [← P.S0, ← P.hb, P.hN]; exact SameEv.refl _ _

theorem leaf_loop_two (IL : ∀ (m : Bytes) (a : SubtreeRoot.Args), IHLeaf m a) (Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂) (ih : IHP m₁ a) :
    ∀ n k Fr₁ hv₁ Fr₂ hv₂ t₁ t₂, mm m₁ a - k = n → k ≤ mm m₁ a →
      LSt e₁ m₁ a s1₁ t₁ k Fr₁ hv₁ → LSt e₂ m₂ a s1₂ t₂ k Fr₂ hv₂ →
      LvEq a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p) →
      ∃ u₁ u₂ evs₁ evs₂ Fr₁' hv₁' Fr₂' hv₂', Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ u₁ evs₁ ∧
        Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ u₂ evs₂ ∧
        LSt e₁ m₁ a s1₁ u₁ (mm m₁ a) Fr₁' hv₁' ∧ LSt e₂ m₂ a s1₂ u₂ (mm m₂ a) Fr₂' hv₂' ∧
        SameEv e₁.sha evs₁ evs₂ ∧ LvEq a (fun p => u₁.mem.read8 p) (fun p => u₂.mem.read8 p)
  | 0, k, Fr₁, hv₁, Fr₂, hv₂, t₁, t₂, hn, hk, L₁, L₂, lv => by
    have hkm : k = mm m₁ a := by omega
    rw [Q.P.mm, ← hkm]
    exact ⟨t₁, t₂, [], [], Fr₁, hv₁, Fr₂, hv₂, Seg.nil _, Seg.nil _, L₁, L₂, SameEv.refl _ _, lv⟩
  | n + 1, k, Fr₁, hv₁, Fr₂, hv₂, t₁, t₂, hn, hk, L₁, L₂, lv => by
    obtain ⟨u1₁, u1₂, evs1₁, evs1₂, F1₁, h1₁, F1₂, h1₂, sg1₁, sg1₂, N₁, N₂, se1, lv1⟩ :=
      leaf_turn_two IL Q ih L₁ L₂ lv (by omega)
    obtain ⟨u₁, u₂, evs2₁, evs2₂, F₁, h₁, F₂, h₂, sg2₁, sg2₂, M₁, M₂, se2, lv2⟩ :=
      leaf_loop_two IL Q ih n (k + 1) F1₁ h1₁ F1₂ h1₂ u1₁ u1₂ (by omega) (by omega) N₁ N₂ lv1
    exact ⟨u₁, u₂, _, _, F₁, h₁, F₂, h₂, sg1₁.trans sg2₁, sg1₂.trans sg2₂, M₁, M₂, se1.append se2, lv2⟩

end

end Ssz.ARM64.ssz_subtree_root
