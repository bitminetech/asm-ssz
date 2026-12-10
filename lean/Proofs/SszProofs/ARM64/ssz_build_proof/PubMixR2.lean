import SszProofs.ARM64.ssz_build_proof.PubMixR
import SszProofs.ARM64.ssz_build_proof.PubSpRoot
import SszProofs.ARM64.ssz_build_proof.PubSpineTurn
import SszProofs.Reference.FrameProof

/-!
`ssz_build_proof` public trace: the right mixin turn (3736 to 3804) with exact events
(`mix_right_x`, up to the BL), the final B (`mixB_x`) and the pair `Pr.mixRight`.
The tree turn calls `ssz_subtree_root` (3788); at depth 64 the spine turn calls
`ssz_progressive_root` (3800).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false


section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The right mixin turn of both runs. -/
theorem Pr.mixRight (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : Mx e₁ m₁ a P lv w i s used acc₁ t₁ u₁) (h₂ : Mx e₂ m₂ a P lv w i s used acc₂ t₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 3736) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 3736)
    (lv₀ : LvAll lv t₁ t₂) :
    (dN m₁ a - used - 1 ≠ 0 ∧ ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
        Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) g₁ ∧
        Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) g₂ ∧
        g₁.pc = e₁.base + BitVec.ofNat 64 4448 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4448) ∨
      (dN m₁ a - used - 1 = 0 ∧ ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
        Cr e₁ m₁ a P lv w i s (used + 1) (acc₁ ++ [Ssz.Reference.dataRoot (descriptorAt m₁ a.type) m₁
          (Ssz.Layout.valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s)]) g₁ ∧
        Cr e₂ m₂ a P lv w i s (used + 1) (acc₂ ++ [Ssz.Reference.dataRoot (descriptorAt m₁ a.type) m₁
          (Ssz.Layout.valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s)]) g₂ ∧
        g₁.pc = e₁.base + BitVec.ofNat 64 4364 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4364 ∧ LvAll lv g₁ g₂) := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have dd := dN_same pr
  have L0 : mr0Tr e₂.base e₂.state = mr0Tr e₁.base e₁.state := by unfold mr0Tr; rw [V.base, V.S0]
  have LT : mrTTr e₂.base e₂.state lv = mrTTr e₁.base e₁.state lv := by
    unfold mrTTr mrATr; rw [L0, V.base, V.S0]
  have LS : mrSTr e₂.base e₂.state lv = mrSTr e₁.base e₁.state lv := by
    unfold mrSTr mrATr; rw [L0, V.base, V.S0]
  have res₁ := mix_right_x pr.he₁ pr.A₁ big₁ h0 h₁ pc₁
  have res₂ := mix_right_x pr.he₂ pr.A₂ big₂ h0₂ h₂ pc₂
  rw [dd] at res₂
  rcases res₁ with ⟨hne₁, g₁, q₁, c₁, p₁⟩ | ⟨ht₁, r₁⟩
  · rcases res₂ with ⟨hne₂, g₂, q₂, c₂, p₂⟩ | ⟨ht₂, r₂⟩
    · have L : [pev e₂.base 3736 (S0 e₂.state)] = [pev e₁.base 3736 (S0 e₁.state)] := by rw [V.base, V.S0]
      rw [L] at q₂
      exact Or.inl ⟨hne₁, g₁, g₂, Two.of_eq q₁ q₂, c₁, c₂, p₁, p₂⟩
    · exact absurd ht₂ hne₁
  · rcases res₂ with ⟨hne₂, g₂, q₂, c₂, p₂⟩ | ⟨ht₂, r₂⟩
    · exact absurd ht₁ hne₂
    refine Or.inr ⟨ht₁, ?_⟩
    have hd₂ : (refL m₂ a i s).depth = (refL m₁ a i s).depth := by rw [refL_two SA]
    rcases r₁ with ⟨hP₁, g₁, q₁, c₁, p₁, m₁'⟩ | ⟨hP₁, r₁⟩
    · rcases r₂ with ⟨hP₂, g₂, q₂, c₂, p₂, m₂'⟩ | ⟨hP₂, r₂⟩
      · subst hP₁
        rw [L0] at q₂
        refine ⟨g₁, g₂, Two.of_eq q₁ q₂, c₁ _, c₂ _, p₁, p₂, fun k hk => ?_⟩
        rw [m₁', m₂']
        exact lv₀ k hk
      · omega
    · rcases r₂ with ⟨hP₂, g₂, q₂, c₂, p₂, m₂'⟩ | ⟨hP₂, r₂⟩
      · omega
      subst hP₁
      have eqr : Ssz.Reference.dataRoot (descriptorAt m₁ a.type) m₁ (Ssz.Layout.valueFuel (descriptorAt m₁ a.type))
          (refL m₁ a i s) = sibRoot m₁ a i s 0 (refL m₁ a i s).depth ∨
          Ssz.Reference.dataRoot (descriptorAt m₁ a.type) m₁ (Ssz.Layout.valueFuel (descriptorAt m₁ a.type))
          (refL m₁ a i s) = Ssz.Reference.proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) 0 0 := by
        by_cases hd : (refL m₁ a i s).depth = Ssz.Layout.depthSpine
        · right; simp only [Ssz.Reference.dataRoot, Ssz.Reference.proofSpineRoot, hd, ↓reduceIte]
        · left; simp only [Ssz.Reference.dataRoot, sibRoot, hd, ↓reduceIte]
      rcases r₁ with ⟨hd₁, g₁, q₁, at₁, p₁⟩ | ⟨hd₁, g₁, q₁, at₁, p₁⟩ <;>
        rcases r₂ with ⟨hd₂', g₂, q₂, at₂, p₂⟩ | ⟨hd₂', g₂, q₂, at₂, p₂⟩
      · rw [LT] at q₂
        rw [refL_two SA] at at₂
        obtain ⟨f₁, f₂, tw, C₁, C₂, fp₁, fp₂, lvf, -, -⟩ := Pr.callSub pr big₁ big₂ (j := 3788) (by decide) i3788
          (by decide) SA at₁ at₂ p₁ p₂ lv₀
        obtain ⟨k₁, s₁, D₁, d₁, e₁'⟩ := mixB_x pr.he₁ pr.A₁ C₁ (j := 3792) (by decide) i3792 (by decide) fp₁
        obtain ⟨k₂, s₂, D₂, d₂, e₂'⟩ := mixB_x pr.he₂ pr.A₂ C₂ (j := 3792) (by decide) i3792 (by decide) fp₂
        have L2 : [pev e₂.base 3792 (S0 e₂.state)] = [pev e₁.base 3792 (S0 e₁.state)] := by rw [V.base, V.S0]
        rw [L2] at s₂
        have hh : Ssz.Reference.dataRoot (descriptorAt m₁ a.type) m₁ (Ssz.Layout.valueFuel (descriptorAt m₁ a.type))
            (refL m₁ a i s) = sibRoot m₁ a i s 0 (refL m₁ a i s).depth := by
          simp only [Ssz.Reference.dataRoot, sibRoot, hd₁, ↓reduceIte]
        rw [hh]
        refine ⟨k₁, k₂, (Two.of_eq q₁ q₂).trans (tw.trans (Two.of_eq s₁ s₂)), D₁, D₂, d₁, d₂, fun k hk => ?_⟩
        rw [e₁', e₂']
        exact lvf k hk
      · omega
      · omega
      · rw [LS] at q₂
        obtain ⟨f₁, f₂, tw, C₁, C₂, fp₁, fp₂, lvf, -, -⟩ := Pr.callProg progLvEq pr big₁ big₂ (j := 3800) (by decide) i3800
          (by decide) at₁ at₂ p₁ p₂ lv₀
        obtain ⟨k₁, s₁, D₁, d₁, e₁'⟩ := mixB_x pr.he₁ pr.A₁ C₁ (j := 3804) (by decide) i3804 (by decide) fp₁
        obtain ⟨k₂, s₂, D₂, d₂, e₂'⟩ := mixB_x pr.he₂ pr.A₂ C₂ (j := 3804) (by decide) i3804 (by decide) fp₂
        have L2 : [pev e₂.base 3804 (S0 e₂.state)] = [pev e₁.base 3804 (S0 e₁.state)] := by rw [V.base, V.S0]
        rw [L2] at s₂
        have hh : Ssz.Reference.dataRoot (descriptorAt m₁ a.type) m₁ (Ssz.Layout.valueFuel (descriptorAt m₁ a.type))
            (refL m₁ a i s) = Ssz.Reference.proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) 0 0 := by
          simp only [Ssz.Reference.dataRoot, Ssz.Reference.proofSpineRoot, hd₁, ↓reduceIte]
        rw [hh]
        have T1 := Two.of_eq q₁ q₂
        have T2 := Two.of_eq s₁ s₂
        have T3 := T1.trans (tw.trans T2)
        rw [spRoot_two SA] at D₂
        exact ⟨k₁, k₂, T3, D₁, D₂, d₁, d₂, fun k hk => by rw [e₁', e₂']; exact lvf k hk⟩

end

end Ssz.ARM64.ssz_build_proof
