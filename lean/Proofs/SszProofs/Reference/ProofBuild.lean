import SszProofs.Reference.ProofCorr
import SszProofs.Reference.ProofWalk

/-!
`ssz_build_proof` through its allowed calls: the walk `buildProofL0` over the
level `ssz_value_level` writes for the caller's value is the L2 adapter
`Reference.buildProof` (EthLib's `buildProof` with the checks of proofs.md),
refusals included.
-/
namespace Ssz.Proofs.Reference.ProofBuild

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.ProofNode Ssz.Proofs.Reference.ProofWalk

/-- The level `ssz_value_level` writes for the caller's valid value corresponds to it. -/
theorem corr_top (m : Memory) (d v : Nat) (desc : Desc) (value : Value) (hv : DescriptorValid m d)
    (hval : ValueValid m d v value) (hdesc : (descriptorAt m d).rootDesc = some desc) :
    Corr (descriptorAt m d) m
      (valueLevel (descriptorAt m d) m (descriptorAt m d).root (MerkleLinks.topSlot m d v)) desc value := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨_, _, hread⟩ := hval
  have hall := MerkleVar.all_ok (descriptorAt m d) m hN (valueFuel (descriptorAt m d))
  unfold MerkleLinks.topSlot
  unfold readTop at hread
  cases hn : (descriptorAt m d).node? (descriptorAt m d).root with
  | none => rw [hn] at hread; cases hread
  | some n =>
  rw [hn] at hread
  dsimp only at hread
  simp only [hn, Option.getD_some]
  split at hread
  · rename_i hs
    rw [if_pos hs]
    exact hall.1 _ _ _ _ _ _ hread hdesc
  · rename_i hs
    rw [if_neg hs]
    split at hread
    · exact hall.2.2.1 _ _ _ _ _ _ _ _ (by decide) hread hdesc
    · cases hread

theorem getBranchIndices_eq (k : Nat) (hk : 2 ≤ k) :
    getBranchIndices k = .ok ((List.range (Nat.log2 k)).map (sib k)) := by
  have h0 : Nat.log2 k ≠ 0 := by
    intro h; rw [Nat.log2_eq_iff (by omega)] at h; omega
  unfold getBranchIndices getPathIndices gindexLength gindexDepth
  simp [show ¬k < 1 by omega, h0, bind, Except.bind, pure, Except.pure, List.map_map, sib, gindexSibling]

theorem sib_bounds (k l : Nat) (hk : 2 ≤ k) (hl : l < Nat.log2 k) :
    2 ≤ sib k l ∧ Nat.log2 (sib k l) = Nat.log2 k - l := by
  have hlog := (Nat.log2_eq_iff (n := k) (k := Nat.log2 k) (by omega)).mp rfl
  generalize ht : Nat.log2 k = t at hlog hl ⊢
  obtain ⟨s, hs'⟩ : ∃ s, s = t - l := ⟨_, rfl⟩
  rw [← hs']
  have hs : 1 ≤ s := by omega
  have hy1 : 2 ^ s ≤ k >>> l := by
    rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos l), ← Nat.pow_add,
      show s + l = t by omega]
    exact hlog.1
  have hy2 : k >>> l < 2 ^ (s + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l), ← Nat.pow_add,
      show s + 1 + l = t + 1 by omega]
    exact hlog.2
  have hdiv : (k >>> l) / 2 ^ s = 1 := by
    apply Nat.le_antisymm
    · rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos s)]
      rw [Nat.pow_succ] at hy2; omega
    · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos s)]; omega
  have hbit : (sib k l).testBit s = true := by
    unfold sib
    rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq (x := k >>> l), hdiv]
    have : Nat.testBit 1 s = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 / 2 ^ s = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp [this]
    simp [this]
  have hlo : 2 ^ s ≤ sib k l := Nat.ge_two_pow_of_testBit hbit
  have hhi : sib k l < 2 ^ (s + 1) := Nat.xor_lt_two_pow hy2 (Nat.one_lt_two_pow (by omega))
  have h2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  refine ⟨by omega, ?_⟩
  rw [Nat.log2_eq_iff (by omega)]
  exact ⟨hlo, hhi⟩

theorem mapM_cons_error {α β ε : Type} (f : α → Except ε β) (a : α) (l : List α) (e : ε)
    (h : f a = .error e) : (a :: l).mapM f = .error e := by
  rw [List.mapM_cons, h]; rfl

/-- The walk of `ssz_build_proof` over the caller's level is EthLib's branch, with codes. -/
theorem walk_eq_buildProof (m : Memory) (d v : Nat) (desc : Desc) (value : Value) (hv : DescriptorValid m d)
    (hval : ValueValid m d v value) (hdesc : (descriptorAt m d).rootDesc = some desc) (k : Nat) (hk : 2 ≤ k) :
    walkLevel (descriptorAt m d) m (valueFuel (descriptorAt m d))
        (valueLevel (descriptorAt m d) m (descriptorAt m d).root (MerkleLinks.topSlot m d v)) k (Nat.log2 k) =
      withCodes (EthLib.Serialization.Ssz.buildProof desc value k) := by
  have hc := corr_top m d v desc value hv hval hdesc
  have hnest := MerkleComposes.desc_nesting _ _ _ desc hdesc
  generalize hD : descriptorAt m d = D at hc hnest ⊢
  generalize hL : valueLevel D m D.root (MerkleLinks.topSlot m d v) = L at hc ⊢
  have hvf : desc.nesting ≤ valueFuel D := by unfold valueFuel; unfold Descriptor.fuel at hnest; omega
  have hnode : ∀ l, l < Nat.log2 k →
      withCodes (nodeRoot desc value (sib k l)) = nodeLevel D m (valueFuel D) L (sib k l) (Nat.log2 k - l) := by
    intro l hl
    obtain ⟨h2, hlog⟩ := sib_bounds k l hk hl
    exact ProofCorr.node_corr D m L desc value hc (valueFuel D) _ (sib k l) _ h2 hlog hvf (by omega) hvf
  unfold EthLib.Serialization.Ssz.buildProof
  rw [getBranchIndices_eq k hk]
  simp only [bind, Except.bind]
  obtain ⟨hok, herr⟩ := walk_ok D m (valueFuel D) L k (Nat.log2 k)
  cases hw : walkLevel D m (valueFuel D) L k (Nat.log2 k) with
  | ok W =>
    obtain ⟨hlen, hW⟩ := hok W hw
    have : ((List.range (Nat.log2 k)).map (sib k)).mapM (nodeRoot desc value) = .ok W := by
      apply except_mapM_ok _ _ _ (by simp [hlen])
      intro l h₁ h₂
      have hl : l < Nat.log2 k := by simpa using h₁
      have := hnode l hl
      rw [hW l h₂] at this
      simp only [List.getElem_map, List.getElem_range]
      exact (withCodes_ok _ _).mp this
    rw [this]; rfl
  | error c =>
    obtain ⟨h1, h2⟩ := herr c hw
    have := hnode 0 (by omega)
    rw [Nat.sub_zero, h2] at this
    obtain ⟨e, he, hce⟩ := (withCodes_error _ _).mp this
    obtain ⟨t', ht'⟩ : ∃ t', Nat.log2 k = t' + 1 := ⟨Nat.log2 k - 1, by omega⟩
    rw [ht', List.range_succ_eq_map, List.map_cons, List.map_map, mapM_cons_error _ _ _ e he]
    simp [withCodes, hce]

/-- `ssz_build_proof` through its allowed calls is the L2 adapter, refusals included. -/
theorem buildProof_composes (m : Memory) (d v : Nat) (desc : Desc) (value : Value) (hv : DescriptorValid m d)
    (hval : ValueValid m d v value) (hdesc : (descriptorAt m d).rootDesc = some desc)
    (k : Nat) (scratchOk : Bool) (branchSize : Nat) :
    buildProofL0 (descriptorAt m d) m
        (valueLevel (descriptorAt m d) m (descriptorAt m d).root (MerkleLinks.topSlot m d v)) k scratchOk branchSize =
      Ssz.Reference.buildProof desc value k scratchOk branchSize := by
  unfold buildProofL0 Ssz.Reference.buildProof
  split; · rfl
  split; · rfl
  split; · rfl
  rename_i h0 h1 _
  rw [walk_eq_buildProof m d v desc value hv hval hdesc k (by omega)]
  rfl

end Ssz.Proofs.Reference.ProofBuild
