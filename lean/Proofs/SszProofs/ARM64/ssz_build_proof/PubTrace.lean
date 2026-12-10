import SszProofs.ARM64.ssz_build_proof.PubPass70

/-!
`ssz_build_proof` public trace: the end of a run and the assembly.

- `Pr.refuse_two`: a refusal label of the loop reached by both runs (the rest of both runs).
- `Pr.pass70_zero`, `Pr.pass70_one`: label 70 of pass 0 and of pass 1.
- `Pr.pass`: one pass from label 30 (`Pr.top` and `LevelsPair`).
- `Pr.rest`: the rest of both runs from the entries, from `LevelsPair`.
- `publicTrace_of_levels`: `publicTrace` from the level loop `LevelsPair` of both runs.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem dN_same (pr : Pr e₁ e₂ m₁ m₂ a) : dN m₂ a = dN m₁ a := by
  unfold dN; rw [index_same pr.he₁ pr.ag]

theorem Pr.fo₁ (pr : Pr e₁ e₂ m₁ m₂ a) :
    ∀ p, Within (e₁.state.sp + (0 - BitVec.ofNat 64 208)) 96 p → ¬Wall e₁ m₁ a p :=
  frame_out pr.A₁ (fun p h => notStack pr.A₁ (Or.inr h))

theorem Pr.fo₂ (pr : Pr e₁ e₂ m₁ m₂ a) :
    ∀ p, Within (e₂.state.sp + (0 - BitVec.ofNat 64 208)) 96 p → ¬Wall e₂ m₂ a p :=
  frame_out pr.A₂ (fun p h => notStack pr.A₂ (Or.inr h))

/-- A refusal label of the loop reached by both runs. -/
theorem Pr.refuse_two (pr : Pr e₁ e₂ m₁ m₂ a) {c : Nat} {g₁ g₂ : State}
    (cg₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) g₁)
    (cg₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) g₂)
    (ra : RefAt2 e₁ e₂ c g₁ g₂) : RestTwo e₁ e₂ g₁ g₂ := by
  have V := pr.vals
  rcases ra with ⟨-, p₁, p₂⟩ | ⟨-, p₁, p₂⟩ | ⟨-, p₁, p₂⟩ | ⟨-, p₁, p₂⟩ | ⟨-, p₁, p₂, -, -⟩
  · exact pr.status_two cg₁ cg₂ pr.fo₁ pr.fo₂ p₁ p₂ (by decide) (by decide) i4448 i4452 (by decide)
  · exact pr.status_two cg₁ cg₂ pr.fo₁ pr.fo₂ p₁ p₂ (by decide) (by decide) i4456 i4460 (by decide)
  · exact pr.status_two cg₁ cg₂ pr.fo₁ pr.fo₂ p₁ p₂ (by decide) (by decide) i4464 i4468 (by decide)
  · obtain ⟨u₁, s₁, c₁, r₁⟩ := hstep_movz (ret := ret e₁) cg₁ p₁ (by decide) i4472 (by decide) (by decide)
    obtain ⟨u₂, s₂, c₂, r₂⟩ := hstep_movz (ret := ret e₂) cg₂ p₂ (by decide) i4472 (by decide) (by decide)
    obtain ⟨fn₁, w₁, -⟩ := tail_end c₁ r₁.pc (al0 pr.A₁) pr.fo₁ (frame_perm pr.A₁)
    obtain ⟨fn₂, w₂, -⟩ := tail_end c₂ r₂.pc (al0 pr.A₂) pr.fo₂ (frame_perm pr.A₂)
    have W₁ := s₁.walk w₁
    have W₂ := s₂.walk w₂
    have hL : ([pev e₂.base 4472 (S0 e₂.state)] ++ leaveTrace e₂.base 4476 (S0 e₂.state) 208) =
        ([pev e₁.base 4472 (S0 e₁.state)] ++ leaveTrace e₁.base 4476 (S0 e₁.state) 208) := by
      rw [V.base, V.S0]
    rw [hL] at W₂
    exact ⟨fn₁, fn₂, _, _, W₁, W₂, SameEv.refl _ _⟩
  · obtain ⟨fn₁, w₁, -⟩ := tail_end cg₁ p₁ (al0 pr.A₁) pr.fo₁ (frame_perm pr.A₁)
    obtain ⟨fn₂, w₂, -⟩ := tail_end cg₂ p₂ (al0 pr.A₂) pr.fo₂ (frame_perm pr.A₂)
    have hL : leaveTrace e₂.base 4476 (S0 e₂.state) 208 = leaveTrace e₁.base 4476 (S0 e₁.state) 208 := by
      rw [V.base, V.S0]
    rw [hL] at w₂
    exact ⟨fn₁, fn₂, _, _, w₁, w₂, SameEv.refl _ _⟩

/-- Label 70 of pass 1: the jump to label 79 and the status OK end. -/
theorem Pr.pass70_one (pr : Pr e₁ e₂ m₁ m₂ a)
    (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {acc₁ acc₂ : List ByteArray} {lv₁ w₁ i₁ lv₂ w₂ i₂ : Nat} {s₁ : SlotRef} {s₂ : SlotRef} {g₁ g₂ : State}
    (c₁ : Cr e₁ m₁ a 1 lv₁ w₁ i₁ s₁ (dN m₁ a) acc₁ g₁) (pc₁ : g₁.pc = e₁.base + BitVec.ofNat 64 4364)
    (c₂ : Cr e₂ m₂ a 1 lv₂ w₂ i₂ s₂ (dN m₂ a) acc₂ g₂) (pc₂ : g₂.pc = e₂.base + BitVec.ofNat 64 4364) :
    RestTwo e₁ e₂ g₁ g₂ := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  rcases pass70_x pr.he₁ pr.A₁ big₁ h0 c₁ pc₁ with ⟨-, v₁, q₁, cv₁, pv₁⟩ | ⟨h, -⟩ | ⟨h, -⟩
  swap
  · exact absurd h (by decide)
  swap
  · exact absurd h (by decide)
  rcases pass70_x pr.he₂ pr.A₂ big₂ h0₂ c₂ pc₂ with ⟨-, v₂, q₂, cv₂, pv₂⟩ | ⟨h, -⟩ | ⟨h, -⟩
  swap
  · exact absurd h (by decide)
  swap
  · exact absurd h (by decide)
  have hL : p70a e₂.base e₂.state = p70a e₁.base e₁.state := by unfold p70a; rw [V.base, V.S0]
  rw [hL] at q₂
  have T : Two e₁ e₂ g₁ v₁ g₂ v₂ := Two.of_eq q₁ q₂
  exact T.rest (pr.status_two cv₁ cv₂ pr.fo₁ pr.fo₂ pv₁ pv₂ (by decide) (by decide) i4416 i4420 (by decide))

/-- Label 70 of pass 0: the branch size check: label 80, or label 30 of pass 1. -/
theorem Pr.pass70_zero (pr : Pr e₁ e₂ m₁ m₂ a)
    (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {acc₁ acc₂ : List ByteArray} {lv₁ w₁ i₁ lv₂ w₂ i₂ : Nat} {s₁ : SlotRef} {s₂ : SlotRef} {g₁ g₂ : State}
    (c₁ : Cr e₁ m₁ a 0 lv₁ w₁ i₁ s₁ (dN m₁ a) acc₁ g₁) (pc₁ : g₁.pc = e₁.base + BitVec.ofNat 64 4364)
    (c₂ : Cr e₂ m₂ a 0 lv₂ w₂ i₂ s₂ (dN m₂ a) acc₂ g₂) (pc₂ : g₂.pc = e₂.base + BitVec.ofNat 64 4364) :
    RestTwo e₁ e₂ g₁ g₂ ∨ ∃ v₁ v₂, Two e₁ e₂ g₁ v₁ g₂ v₂ ∧ At30 e₁ m₁ a 1 v₁ ∧ At30 e₂ m₂ a 1 v₂ := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have dd := dN_same pr
  have bb := branchSize_same pr.he₁ pr.ag
  rcases pass70_x pr.he₁ pr.A₁ big₁ h0 c₁ pc₁ with ⟨h, -⟩ | ⟨-, hb₁, v₁, q₁, cv₁, pv₁⟩ | ⟨-, hb₁, v₁, q₁, a₁⟩
  · exact absurd h (by decide)
  all_goals rcases pass70_x pr.he₂ pr.A₂ big₂ h0₂ c₂ pc₂ with ⟨h, -⟩ | ⟨-, hb₂, v₂, q₂, cv₂, pv₂⟩ | ⟨-, hb₂, v₂, q₂, a₂⟩
  all_goals first | exact absurd h (by decide) | skip
  · have hL : p70b e₂.base e₂.state a.branch = p70b e₁.base e₁.state a.branch := by unfold p70b; rw [V.base, V.S0]
    rw [hL] at q₂
    exact Or.inl ((Two.of_eq q₁ q₂).rest
      (pr.status_two cv₁ cv₂ pr.fo₁ pr.fo₂ pv₁ pv₂ (by decide) (by decide) i4424 i4428 (by decide)))
  · exfalso; rw [dd, bb] at hb₂; omega
  · exfalso; rw [dd, bb] at hb₂; omega
  · have hL : p70c e₂.base e₂.state a.branch = p70c e₁.base e₁.state a.branch := by
      unfold p70c p70b; rw [V.base, V.S0]
    rw [hL] at q₂
    exact Or.inr ⟨v₁, v₂, Two.of_eq q₁ q₂, a₁, a₂⟩

/-- One pass from label 30 of both runs (from `LevelsPair`). -/
theorem Pr.pass (pr : Pr e₁ e₂ m₁ m₂ a) (L : ∀ P f, LevelsPair e₁ e₂ m₁ m₂ a P f)
    (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0) {P : Nat}
    {t₁ t₂ : State} (h₁ : At30 e₁ m₁ a P t₁) (h₂ : At30 e₂ m₂ a P t₂) :
    ∃ g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧
      OutPair e₁ e₂ m₁ m₂ a P [] [] g₁ g₂
        (Ssz.Reference.proofLevels (descriptorAt m₁ a.type) m₁
          (Ssz.Layout.valueFuel (descriptorAt m₁ a.type)) (topL m₁ a) (index m₁ a) (dN m₁ a)) := by
  obtain ⟨g₁, g₂, T, a₁, a₂, hl₁, hl₂⟩ := pr.top big₁ big₂ h₁ h₂
  have hD := descSame_two pr.he₁ pr.ag
  have hda : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ :=
    fun p hp => (pr.ag p (Or.inl hp)).symm
  have hva : Ssz.Proofs.Reference.Frame.AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ :=
    fun p hp => (pr.ag p (Or.inr (Or.inl hp))).symm
  rw [hD.root, Ssz.Proofs.Reference.Frame.topSlot_frame pr.he₁.1.1 hda] at a₂
  obtain ⟨⟨hv, x, hx⟩, _⟩ := pr.he₁
  have SA := Ssz.Proofs.Reference.Frame.topAgree hv hx hda hva
  have hl := Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_root_le m₁ a.type hv
  have hn := (BuildProofCall.top_valid pr.he₁).1
  have h12 : Builder.maxLevels = 12 := rfl
  have hlev : levelsOf (descriptorAt m₁ a.type) (descriptorAt m₁ a.type).root ≤
      Ssz.Layout.valueFuel (descriptorAt m₁ a.type) := by
    unfold Ssz.Layout.valueFuel; omega
  have hl₂' := hl₂
  rw [hD.root, Ssz.Proofs.Reference.Frame.topSlot_frame pr.he₁.1.1 hda,
    Ssz.Proofs.Reference.Frame.valueLevel_frame SA] at hl₂'
  have lva : LvAll (a.scratch + 160) g₁ g₂ :=
    Ssz.ARM64.ssz_hash_tree_root.holdsLevel_bytes hl₁ hl₂'
  obtain ⟨g₁', g₂', T', O⟩ := L P _ big₁ big₂ h0 hlev SA a₁ a₂ lva
  rw [Nat.sub_zero] at O
  exact ⟨g₁', g₂', T.trans T', O⟩

end

end Ssz.ARM64.ssz_build_proof
