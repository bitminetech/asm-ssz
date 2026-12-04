import SszProofs.Reference.MerkleVar

/-!
`MerkleComposes`: for every valid descriptor and valid value, `ssz_level_root`
over the level that `ssz_value_level` writes for the caller's value is EthLib's
`hashTreeRoot`.

The proof is an induction on the fuel of the value readers
(`MerkleVar.all_ok`), split by kind: the packed kinds (`MerklePacked`,
`MerkleFixed`, `MerklePart`), the fixed and variable sequences (`MerkleSeq`,
`MerklePart`) and the containers (`MerkleFixed`, `MerkleVar`).
-/
namespace Ssz.Proofs.Reference.MerkleComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleSeq

theorem deepest_le_of (X : Nat) : ∀ (ds : List Desc), (∀ d ∈ ds, d.nesting ≤ X) → Desc.deepestNesting ds ≤ X
  | [], _ => by simp [Desc.deepestNesting]
  | d :: ds, h => by
    simp only [Desc.deepestNesting]
    have := deepest_le_of X ds (fun d' hd' => h d' (by simp [hd']))
    have := h d (by simp)
    omega

/-- The nesting of a node's EthLib type is at most the fuel that found it. -/
theorem desc_nesting (D : Descriptor) : ∀ (g i : Nat) (d : Desc), D.desc g i = some d → d.nesting ≤ g
  | 0, i, d, h => by simp [Descriptor.desc] at h
  | g + 1, i, d, h => by
    cases hn : D.node? i with
    | none => rw [Descriptor.desc, hn] at h; cases h
    | some n =>
    rw [desc_succ D g i n hn] at h
    split at h; · cases h; simp [Desc.nesting]
    split at h; · cases h; simp [Desc.nesting]
    split at h; · cases h; simp [Desc.nesting]
    split at h; · cases h; simp [Desc.nesting]
    split at h; · cases h; simp [Desc.nesting]
    split at h; · cases h; split <;> simp [Desc.nesting]
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ed, hed, rfl⟩ := h
      have := desc_nesting D g _ ed hed
      simp [Desc.nesting]; omega
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ed, hed, rfl⟩ := h
      have := desc_nesting D g _ ed hed
      split <;> (simp [Desc.nesting]; omega)
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨fs, _, ds, hds, rfl⟩ := h
      obtain ⟨hl, hget⟩ := option_mapM_spec _ _ ds hds
      have : Desc.deepestNesting ds ≤ g := by
        apply deepest_le_of
        intro d' hd'
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd'
        exact desc_nesting D g _ _ (hget k (by omega) hk)
      split <;> (simp only [Desc.nesting]; omega)
    · cases h

/-- `corr_root` at the type's own nesting as budget. -/
theorem root_of_corr (D : Descriptor) (m : Memory) (L : Level) (d : Desc) (v : Value) (h : Corr D m L d v)
    (f : Nat) (hf : d.nesting ≤ f) : hashTreeRootAt d.nesting d v = .ok (levelRoot D m f L) := by
  have hp := MerkleSeq.nesting_pos d
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨b', hb'⟩ : ∃ b', d.nesting = b' + 1 := ⟨d.nesting - 1, by omega⟩
  rw [hb']
  exact MerkleLevels.corr_root D m L d v h f' b' (by omega) (by omega)

/-- The L0 merkleization references compose to EthLib's `hashTreeRoot`. -/
theorem merkleComposes : Ssz.Proofs.Reference.MerkleComposes := by
  intro m d v desc value hdv hvv hdesc
  simp only
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hdv
  obtain ⟨_, _, hread⟩ := hvv
  have hnest := desc_nesting _ _ _ desc hdesc
  have hfuel : desc.nesting ≤ valueFuel (descriptorAt m d) := by
    unfold valueFuel; unfold Descriptor.fuel at hnest; omega
  have hall := MerkleVar.all_ok (descriptorAt m d) m hN (valueFuel (descriptorAt m d))
  show hashTreeRootAt desc.nesting desc value = _
  unfold readTop at hread
  cases hn : (descriptorAt m d).node? (descriptorAt m d).root with
  | none => rw [hn] at hread; cases hread
  | some n =>
  rw [hn] at hread
  dsimp only at hread
  simp only [Option.getD_some]
  split at hread
  · rename_i hs
    rw [if_pos hs]
    exact root_of_corr _ m _ desc value (hall.1 _ _ _ _ _ _ hread hdesc) _ hfuel
  · rename_i hs
    rw [if_neg hs]
    split at hread
    · exact root_of_corr _ m _ desc value (hall.2.2.1 _ _ _ _ _ _ _ _ (by decide) hread hdesc) _ hfuel
    · cases hread


end Ssz.Proofs.Reference.MerkleComposes
