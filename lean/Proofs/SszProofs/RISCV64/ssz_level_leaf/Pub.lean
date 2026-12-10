import SszProofs.RISCV64.ssz_level_leaf.PubD

/-! The two-run step of `ssz_level_leaf` (`MerkleRec.leaf_pub : LeafPubStep`).

Two runs from the same base and `sp` at memories that agree on `RdL` have the same `Level` and
index, so they take the same path.

- Packed: the same exit of the count test, the same copy source and count (`oneRunP`); every
  access is a function of the base, `sp` and the arguments.
- Not packed (`oneRunC`): the `ssz_child_level` calls have the same trace (`pubN`: the call
  memories agree on `RdC`, `rdC_agree`); the `ssz_level_root` calls have the same arguments
  (`rootArgs_same`) and the same trace (the induction hypothesis: the call memories agree on
  `RdR`, `rdR_agree`); every other access is a function of the base, `sp` and the arguments. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (packedCopyCount)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.Proofs.Reference.Frame (AgreeOn)

/-- **The two-run step of `ssz_level_leaf`.** -/
theorem _root_.Ssz.RISCV64.MerkleRec.leaf_pub : LeafPubStep := by
  intro b m₁ a ent₁ hb0 _hbs eqR pubR m₂ e₁ e₂ ent₂ adm₁ adm₂ hB hSP ag n₁ n₂ o₁ o₂ t₁ t₂ run₁ run₂
  have hb : 96 + 128 ≤ b := Nat.le_trans (stackT_leaf_child (leaf_stackT ent₁).1) hb0
  have adm₁' : Adm b e₁ m₁ a := adm₁
  have adm₂' : Adm b e₂ m₂ a := adm₂
  have hL : L m₂ a = L m₁ a := L_same ent₁ ag
  have hidx : idx m₂ a = idx m₁ a := idx_same ent₁ ag
  by_cases hp : (L m₁ a).mode = modePacked
  · have hp₂ : (L m₂ a).mode = modePacked := by rw [hL]; exact hp
    obtain ⟨u₁, A₁, N₁, ok₁, D₁⟩ := oneRunP ent₁ adm₁' (by omega) hp
    obtain ⟨u₂, A₂, N₂, ok₂, D₂⟩ := oneRunP ent₂ adm₂' (by omega) hp₂
    obtain ⟨evs₁, dr₁, da₁, dl₁, dc₁⟩ := D₁
    obtain ⟨evs₂, dr₂, da₂, dl₂, dc₂⟩ := D₂
    have v₁ := Ssz.RISCV64.runWith_unique run₁ dr₁
    have v₂ := Ssz.RISCV64.runWith_unique run₂ dr₂
    simp only [Prod.mk.injEq] at v₁ v₂
    obtain ⟨-, rfl⟩ := v₁
    obtain ⟨-, rfl⟩ := v₂
    have hsrc : srcOf m₂ a = srcOf m₁ a := by unfold srcOf; rw [hL, hidx]
    have hcnt : packedCopyCount (L m₂ a) (idx m₂ a) = packedCopyCount (L m₁ a) (idx m₁ a) := by rw [hL, hidx]
    rw [hsrc, hcnt] at da₂
    rw [hcnt] at dl₂
    have same : A₁ = A₂ ∧ N₁ = N₂ := by
      rcases ok₁ with ⟨hc₁, rfl, rfl⟩ | ⟨hc₁, rfl, rfl⟩ <;> rcases ok₂ with ⟨hc₂, rfl, rfl⟩ | ⟨hc₂, rfl, rfl⟩ <;>
        rw [hL, hidx] at hc₂
      · exact ⟨by simp only [toLoopLt_acc_A, toLoopP_acc_A, hB], rfl⟩
      · exact absurd hc₁ hc₂
      · exact absurd hc₂ hc₁
      · exact ⟨by simp only [toLoopGe_acc_A, toLoopP_acc_A, hB], rfl⟩
    obtain ⟨rfl, rfl⟩ := same
    refine ⟨?_, ?_, ?_⟩
    · show List.flatMap (·.1) t₁ = List.flatMap (·.1) t₂
      rw [da₁, da₂]
      simp only [pre_acc_A, finAcc, hB, hSP]
    · rw [dc₁, hB, dc₂]
    · rw [dl₁, dl₂]
  · have hm₂ : (L m₂ a).mode ≠ modePacked := by rw [hL]; exact hp
    have hg₂ : Ssz.Reference.childGap (D m₂ a) (L m₂ a) (idx m₂ a) = Ssz.Reference.childGap (D m₁ a) (L m₁ a) (idx m₁ a) := by
      rw [hL, hidx]; exact Ssz.Proofs.Reference.Frame.childGap_same (slotAgreeL ent₁ ag).same _ _
    by_cases hg : Ssz.Reference.childGap (D m₁ a) (L m₁ a) (idx m₁ a) = true
    · have hg₂' : Ssz.Reference.childGap (D m₂ a) (L m₂ a) (idx m₂ a) = true := by rw [hg₂]; exact hg
      obtain ⟨s₁, ec₁, tr₁, out₁, u₁, hs₁, heb₁, hsp₁, admc₁, hE₁, hrun₁, D₁⟩ := oneRunG ent₁ adm₁' hb hp hg
      obtain ⟨s₂, ec₂, tr₂, out₂, u₂, hs₂, heb₂, hsp₂, admc₂, hE₂, hrun₂, D₂⟩ := oneRunG ent₂ adm₂' hb hm₂ hg₂'
      obtain ⟨evs₁, dr₁, da₁, dl₁, dc₁⟩ := D₁
      obtain ⟨evs₂, dr₂, da₂, dl₂, dc₂⟩ := D₂
      have v₁ := Ssz.RISCV64.runWith_unique run₁ dr₁
      have v₂ := Ssz.RISCV64.runWith_unique run₂ dr₂
      simp only [Prod.mk.injEq] at v₁ v₂
      obtain ⟨-, rfl⟩ := v₁
      obtain ⟨-, rfl⟩ := v₂
      have hsp : sp1 e₂ = sp1 e₁ := by unfold sp1; rw [hSP]
      obtain ⟨Ca, Cc, Cl⟩ := ssz_child_level.pubN hE₁ hE₂ admc₁ admc₂ (by rw [heb₁, heb₂, hB])
        (by rw [hsp₁, hsp₂, hsp]) (rdC_agree ent₁ adm₁' adm₂' (by omega) ag hs₁ hs₂)
        (by rw [heb₁]; exact hrun₁) (by rw [heb₂]; exact hrun₂)
      rw [heb₁, hB] at Cc
      refine ⟨?_, ?_, ?_⟩
      · show List.flatMap (·.1) t₁ = List.flatMap (·.1) t₂
        rw [da₁, da₂, Ca]
        simp only [pre_acc_A, toChild_acc_A, toGapX_acc_A, finAcc, hB, hSP]
      · rw [dc₁, hB, dc₂, Cc]
      · rw [dl₁, dl₂, Cl]
    have hg' : Ssz.Reference.childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false := by simpa using hg
    have hg₂' : Ssz.Reference.childGap (D m₂ a) (L m₂ a) (idx m₂ a) = false := by rw [hg₂]; exact hg'
    have hRA : rootArgs m₂ a = rootArgs m₁ a := rootArgs_same ent₁ ag
    have hdesc : descriptorBytes m₂ a.desc = descriptorBytes m₁ a.desc := by
      funext p
      unfold descriptorBytes
      rw [(slotAgreeL ent₁ ag).same.size]
    have eqR₂ : ∀ mc, Ssz.Contract.LevelRoot.entry mc (rootArgs m₂ a) → AgreeOn (descriptorBytes m₂ a.desc) m₂ mc →
        EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine (b - 96)) mc (rootArgs m₂ a) := by
      rw [hRA]
      intro mc he hag
      refine eqR hp hg' mc he (fun p hp' => ?_)
      have hp2 : descriptorBytes m₂ a.desc p := by rw [hdesc]; exact hp'
      rw [hag p hp2]; exact (ag p (Or.inl (Or.inl hp'))).symm
    obtain ⟨s₁, ec₁, tr₁, out₁, s2₁, ec2₁, tr2₁, out2₁, u₁, hs₁, heb₁, hsp₁, admc₁, hE₁, hrun₁, heb2₁, hsp2₁,
      admr₁, hEr₁, RS₁, hrunr₁, D₁⟩ := oneRunC ent₁ adm₁' hb hp hg' (eqR hp hg')
    obtain ⟨s₂, ec₂, tr₂, out₂, s2₂, ec2₂, tr2₂, out2₂, u₂, hs₂, heb₂, hsp₂, admc₂, hE₂, hrun₂, heb2₂, hsp2₂,
      admr₂, hEr₂, RS₂, hrunr₂, D₂⟩ := oneRunC ent₂ adm₂' hb hm₂ hg₂' eqR₂
    obtain ⟨evs₁, dr₁, da₁, dl₁, dc₁⟩ := D₁
    obtain ⟨evs₂, dr₂, da₂, dl₂, dc₂⟩ := D₂
    have v₁ := Ssz.RISCV64.runWith_unique run₁ dr₁
    have v₂ := Ssz.RISCV64.runWith_unique run₂ dr₂
    simp only [Prod.mk.injEq] at v₁ v₂
    obtain ⟨-, rfl⟩ := v₁
    obtain ⟨-, rfl⟩ := v₂
    have hsp : sp1 e₂ = sp1 e₁ := by unfold sp1; rw [hSP]
    -- the `ssz_child_level` calls
    obtain ⟨Ca, Cc, Cl⟩ := ssz_child_level.pubN hE₁ hE₂ admc₁ admc₂ (by rw [heb₁, heb₂, hB])
      (by rw [hsp₁, hsp₂, hsp]) (rdC_agree ent₁ adm₁' adm₂' (by omega) ag hs₁ hs₂)
      (by rw [heb₁]; exact hrun₁) (by rw [heb₂]; exact hrun₂)
    rw [heb₁, hB] at Cc
    -- the `ssz_level_root` calls
    rw [hRA] at admr₂ hEr₂
    obtain ⟨Ra, Rc, Rl⟩ := pubR hp hg' (mcOf s2₁) hEr₁ RS₁.agree.desc (mcOf s2₂) ec2₁ ec2₂ hEr₂ admr₁ admr₂
      (by rw [heb2₁, heb2₂, hB]) (by rw [hsp2₁, hsp2₂, hsp]) (rdR_agree ent₁ ent₂ ag hp hg' RS₁ RS₂)
      _ _ _ _ tr2₁ tr2₂ (by rw [heb2₁]; exact hrunr₁) (by rw [heb2₂]; exact hrunr₂)
    rw [heb2₁, hB] at Rc
    refine ⟨?_, ?_, ?_⟩
    · show List.flatMap (·.1) t₁ = List.flatMap (·.1) t₂
      rw [da₁, da₂, Ca, Ra]
      simp only [pre_acc_A, toChild_acc_A, toRootX_acc_A, finAcc, hB, hSP]
    · rw [dc₁, hB, dc₂, Cc, Rc]
    · rw [dl₁, dl₂, Cl, Rl]

end Ssz.RISCV64.ssz_level_leaf
