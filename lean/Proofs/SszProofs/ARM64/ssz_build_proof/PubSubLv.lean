import SszProofs.ARM64.ssz_build_proof.PubSubLvK
import SszProofs.ARM64.ssz_hash_tree_root.PubTMain

/-!
`ssz_build_proof` public trace: the `Level` bytes at the exit of `ssz_subtree_root` are equal
in both runs (`sub_lvEq`, the Prop `SubLvEq`). The proof follows `sub_pubT`: the head, then the
zero path, or the setup, the leaf loop (`leaf_loop_lv`, `leaf_loop_two` that also gives `LvEq`),
the closing loop and the end (`PubSubLvK`). `ihP_all` is the induction hypothesis from `qpT_all`.
-/

namespace Ssz.ARM64.ssz_subtree_root.T
open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.Measure
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The induction hypothesis of the subtree step, from the joint two-run induction. -/
theorem ihP_all (m : Bytes) (a : SubtreeRoot.Args) : IHP m a :=
  fun m' a' he' lt => (qpT_all (measure (LevelLeaf.D m' a') a'.node .leaf + 1)).2.2 m' a' he' (Nat.lt_succ_self _)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : SubtreeRoot.Args} {s1₁ s1₂ : State}

theorem leaf_loop_lv (Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂) (ih : IHP m₁ a) :
    ∀ n k Fr₁ hv₁ Fr₂ hv₂ t₁ t₂, mm m₁ a - k = n → k ≤ mm m₁ a →
      LSt e₁ m₁ a s1₁ t₁ k Fr₁ hv₁ → LSt e₂ m₂ a s1₂ t₂ k Fr₂ hv₂ →
      LvEq a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p) →
      ∃ u₁ u₂ evs₁ evs₂ Fr₁' hv₁' Fr₂' hv₂', Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ u₁ evs₁ ∧
        Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ u₂ evs₂ ∧
        LSt e₁ m₁ a s1₁ u₁ (mm m₁ a) Fr₁' hv₁' ∧ LSt e₂ m₂ a s1₂ u₂ (mm m₂ a) Fr₂' hv₂' ∧
        LvEq a (fun p => u₁.mem.read8 p) (fun p => u₂.mem.read8 p)
  | 0, k, Fr₁, hv₁, Fr₂, hv₂, t₁, t₂, hn, hk, L₁, L₂, lv => by
    have hkm : k = mm m₁ a := by omega
    rw [Q.P.mm, ← hkm]
    exact ⟨t₁, t₂, [], [], Fr₁, hv₁, Fr₂, hv₂, Seg.nil _, Seg.nil _, L₁, L₂, lv⟩
  | n + 1, k, Fr₁, hv₁, Fr₂, hv₂, t₁, t₂, hn, hk, L₁, L₂, lv => by
    obtain ⟨u1₁, u1₂, evs1₁, evs1₂, F1₁, h1₁, F1₂, h1₂, sg1₁, sg1₂, N₁, N₂, se1, lv1⟩ :=
      leaf_turn_two Q ih L₁ L₂ lv (by omega)
    obtain ⟨u₁, u₂, evs2₁, evs2₂, F₁, h₁, F₂, h₂, sg2₁, sg2₂, M₁, M₂, lv2⟩ :=
      leaf_loop_lv Q ih n (k + 1) F1₁ h1₁ F1₂ h1₂ u1₁ u1₂ (by omega) (by omega) N₁ N₂ lv1
    exact ⟨u₁, u₂, _, _, F₁, h₁, F₂, h₂, sg1₁.trans sg2₁, sg1₂.trans sg2₂, M₁, M₂, lv2⟩

/-- The `level` bytes after the head are as at entry. -/
theorem head_level {e : Env} {m : Bytes} (he : SubtreeRoot.entry m a) (A : Adm e m a) {u : State}
    (ho : HeadOut e.base e.state u) (i : Nat) (hi : i < 80) :
    u.mem.read8 (addr (a.level + i)) = m (addr (a.level + i)) := by
  have hF := level_fit he
  have hp : Ssz.Layout.Within a.level 80 (addr (a.level + i)) := byte_addr hi (by omega)
  have hr : SubtreeRoot.readable m a (addr (a.level + i)) :=
    Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))
  have ns := notStack A (Or.inl hr)
  rw [ho.mem, m0_byte he A ns]

end

end Ssz.ARM64.ssz_subtree_root.T
