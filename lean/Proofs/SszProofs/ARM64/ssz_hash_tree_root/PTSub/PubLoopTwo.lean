import SszProofs.ARM64.ssz_hash_tree_root.PTSub.PubStoreX
import SszProofs.ARM64.ssz_hash_tree_root.PTSub.PubLeafTwo2
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Equal
/-!
The leaf loop of `ssz_subtree_root` in both runs: one merge turn (`merge_turn_two`), the
merge loop (`merge_loop_two`), the leaf call part (`turn_two`), one leaf turn
(`leaf_turn_two`) and all turns (`leaf_loop_two`). The relational invariant is the
one-run loop state in both runs with the same counters and `LvEq`.
-/

namespace Ssz.ARM64.ssz_subtree_root.T
open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.SubtreeArith
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The `EqualAt` of `ssz_level_leaf` at every measure (the jointT induction is proved). -/
theorem ihLeaf_all (m : Bytes) (a : SubtreeRoot.Args) : IHLeaf m a :=
  fun e' m' a' he' _ adm' => (jointT subStep Ssz.ARM64.ssz_level_leaf.T.leafStep _).2.2
    e' m' a' he' (Nat.lt_succ_self _) adm'

theorem mergeRun_bit {F : Frontier} {k j : Nat} {h : ByteArray} (hb : k.testBit j = true) :
    mergeRun F k j h = mergeRun F k (j + 1) (hashPair (F j) h) := by rw [mergeRun, dif_pos hb]

theorem mergeRun_nb {F : Frontier} {k j : Nat} {h : ByteArray} (hb : ¬k.testBit j = true) :
    mergeRun F k j h = (j, h) := by rw [mergeRun, dif_neg hb]

/-- The loop context of both runs. -/
structure L2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : SubtreeRoot.Args) (s1₁ s1₂ : State) : Prop where
  P : P2 e₁ e₂ m₁ m₂ a
  hz : lo m₁ a < cnt m₁ a
  c1₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) s1₁
  c1₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) s1₂
  so₁ : SOut e₁ m₁ a s1₁
  so₂ : SOut e₂ m₂ a s1₂

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : SubtreeRoot.Args} {s1₁ s1₂ : State}

theorem L2.hz₂ (Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂) : lo m₂ a < cnt m₂ a := by
  rw [Q.P.lo, Q.P.cnt]; exact Q.hz

theorem merge_turn_two (Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂) {t₁ t₂ : State} {k j : Nat} {Fr₁ Fr₂ : Frontier}
    {hc₁ hc₂ : ByteArray} (M₁ : MSt e₁ m₁ a s1₁ t₁ k j Fr₁ hc₁) (M₂ : MSt e₂ m₂ a s1₂ t₂ k j Fr₂ hc₂)
    (lv : LvEq a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p))
    (hj : j < 64) (hjd : j ≤ dp m₁ a) (hb : k.testBit j = true) (hk : k < 2 ^ 64) :
    ∃ u₁ u₂ evs₁ evs₂, Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ u₁ evs₁ ∧
      Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ u₂ evs₂ ∧
      MSt e₁ m₁ a s1₁ u₁ k (j + 1) Fr₁ (hashPair (Fr₁ j) hc₁) ∧
      MSt e₂ m₂ a s1₂ u₂ k (j + 1) Fr₂ (hashPair (Fr₂ j) hc₂) ∧
      SameEv e₁.sha evs₁ evs₂ ∧ LvEq a (fun p => u₁.mem.read8 p) (fun p => u₂.mem.read8 p) := by
  have P := Q.P
  obtain ⟨t7₁, g₁, u₁, evs₁, sg₁, N₁, -, -, cx₁, pc₁, en₁, ad₁, cw₁, lk₁⟩ :=
    merge_turn_x P.he₁ P.A₁ Q.hz Q.c1₁ Q.so₁ M₁ hj hjd hb hk
  obtain ⟨t7₂, g₂, u₂, evs₂, sg₂, N₂, -, -, cx₂, pc₂, en₂, ad₂, cw₂, lk₂⟩ :=
    merge_turn_x P.he₂ P.A₂ Q.hz₂ Q.c1₂ Q.so₂ M₂ hj (by rw [P.dp]; exact hjd) hb hk
  rw [P.hN] at en₂ ad₂
  have ne : t7₁.pc + 0xfffffffffffffa50#64 ≠ e₁.sha := by
    have h : t7₁.pc + 0xfffffffffffffa50#64 = e₁.base + BitVec.ofNat 64 0 := by rw [pc₁]; bv_omega
    rw [h]; exact local_ne_sha (by decide) P.A₁.placed
  refine ⟨u₁, u₂, _, _, sg₁, sg₂, N₁, N₂, ?_, LvEq.keep lv lk₁ lk₂⟩
  rw [← P.S0, ← P.hb]
  exact SameEv.append (SameEv.refl _ _) (SameEv.append
    (hash_two P cx₁ cx₂ (by rw [pc₁, pc₂, P.hb]) ne en₁ en₂ ad₁ ad₂ cw₁ cw₂) (SameEv.refl _ _))

theorem merge_loop_two (Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂) {k : Nat} (hk : k < mm m₁ a) {Fr₁ Fr₂ : Frontier} :
    ∀ n j hc₁ hc₂ t₁ t₂, k + 1 - 2 ^ j = n → k % 2 ^ j = 2 ^ j - 1 →
      MSt e₁ m₁ a s1₁ t₁ k j Fr₁ hc₁ → MSt e₂ m₂ a s1₂ t₂ k j Fr₂ hc₂ →
      LvEq a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p) →
      ∃ u₁ u₂ evs₁ evs₂, Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ u₁ evs₁ ∧
        Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ u₂ evs₂ ∧
        MEnd e₁ m₁ a s1₁ u₁ k (mergeRun Fr₁ k j hc₁).1 Fr₁ (mergeRun Fr₁ k j hc₁).2 ∧
        MEnd e₂ m₂ a s1₂ u₂ k (mergeRun Fr₁ k j hc₁).1 Fr₂ (mergeRun Fr₂ k j hc₂).2 ∧
        SameEv e₁.sha evs₁ evs₂ ∧ LvEq a (fun p => u₁.mem.read8 p) (fun p => u₂.mem.read8 p) := by
  have P := Q.P
  have hk1 : k + 1 < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.merge_k_lt _ _ _ _ (cnt_lt m₁ a) hk
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro j hc₁ hc₂ t₁ t₂ hn h1 M₁ M₂ lv
    have hj : j < 64 := Ssz.Proofs.Reference.MerkleWalkBounds.merge_j_lt k j h1 hk1
    by_cases hb : k.testBit j
    · have hge := Nat.ge_two_pow_of_testBit hb
      have hjd : j ≤ dp m₁ a := bit_le P.he₁ hk (by omega) hj
      have hb' : k / 2 ^ j % 2 = 1 := by rw [bit_eq] at hb; simpa using hb
      obtain ⟨u1₁, u1₂, evs1₁, evs1₂, sg1₁, sg1₂, N₁, N₂, se1, lv1⟩ :=
        merge_turn_two Q M₁ M₂ lv hj hjd hb (by omega)
      have hp := pow_pos' j
      have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
      obtain ⟨u₁, u₂, evs2₁, evs2₂, sg2₁, sg2₂, E₁, E₂, se2, lv2⟩ :=
        ih (k + 1 - 2 ^ (j + 1)) (by omega) (j + 1) _ _ u1₁ u1₂ rfl (low_step k j h1 hb') N₁ N₂ lv1
      rw [mergeRun_bit hb, mergeRun_bit hb]
      exact ⟨u₁, u₂, _, _, sg1₁.trans sg2₁, sg1₂.trans sg2₂, E₁, E₂, se1.append se2, lv2⟩
    · obtain ⟨u₁, sg₁, E₁, mu₁⟩ := merge_end_x P.he₁ P.A₁ Q.c1₁ M₁ hj (by simpa using hb)
      obtain ⟨u₂, sg₂, E₂, mu₂⟩ := merge_end_x P.he₂ P.A₂ Q.c1₂ M₂ hj (by simpa using hb)
      rw [mergeRun_nb hb, mergeRun_nb hb]
      refine ⟨u₁, u₂, _, _, sg₁, sg₂, E₁, E₂, ?_, LvEq.keep lv (LvK.of_eq mu₁) (LvK.of_eq mu₂)⟩
      rw [← P.S0, ← P.hb]; exact SameEv.refl _ _

end

end Ssz.ARM64.ssz_subtree_root.T