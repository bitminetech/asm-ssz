import SszProofs.Reference.DecodeComposesStep

/-!
`DecodeComposes`, verdict and cursor: one call of the walk (`decWalk` at
`valueFuel`) and `Reference.decodeValue` give the same refusal with the same code, or
both accept with the same `cursor.pos` and `cursor.next`.

Hypotheses beyond `DecodeWalkLink.DecodeComposes`:
- `FormOk`: the slot form the `ssz_decode_value` contract entry allows
  (`SSZ_FORM_PLACE`, or `NESTED`/`TOP` for a variable-size type). Without it the
  statement is false: a fixed-size node at `SSZ_FORM_NESTED` is `noCode` in the
  reference, while the walk reads it as a part.
- the node's EthLib type is well formed. `DescriptorValid` checks this only for the
  types the root reaches. An unreachable `ByteVector[0]` or `Bitvector[0]` node
  (SSZ size 0) is a refusal `noCode` in the reference (no part image), while the walk
  accepts scope 0 as a part.

What the stores write (`HoldsStores` against `HoldsWritten`) is not part of this
statement.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

theorem allValid_of (m : Memory) (d : Nat) (hv : DescriptorValid m d) : MerkleSeq.AllValid (descriptorAt m d) :=
  hv.2.2.2.2.2.2.2.2.1

theorem noEmpty_of (m : Memory) (d : Nat) (hv : DescriptorValid m d) : (descriptorAt m d).NoEmptyVector :=
  hv.2.2.2.2.2.2.2.2.2.2.2.1

theorem valueFuel_ge (D : Descriptor) (i k : Nat) (hk : k ≤ 2) : 2 * (D.nodesCount - i) + k ≤ valueFuel D := by
  unfold valueFuel; omega

/-- The walk of one call agrees with `decodeValue` on the verdict, the refusal code,
`cursor.pos` and `cursor.next`. -/
theorem decode_composes (m : Memory) (d i : Nat) (s : SlotRef) (scope pos next e : Nat)
    (hv : DescriptorValid m d) (hi : i < (descriptorAt m d).nodesCount) (hpe : pos ≤ e)
    (hform : FormOk (descriptorAt m d) i s)
    (hwf : ∃ dd, (descriptorAt m d).descOf i = some dd ∧ dd.wellFormed = .ok ()) :
    (∀ c, decodeValue (descriptorAt m d) m i s scope pos next e = .error c ↔
      decWalk (descriptorAt m d) m e (valueFuel (descriptorAt m d)) i s scope ⟨pos, next, []⟩ = .error c) ∧
    (∀ r, decodeValue (descriptorAt m d) m i s scope pos next e = .ok r →
      ∃ st, decWalk (descriptorAt m d) m e (valueFuel (descriptorAt m d)) i s scope ⟨pos, next, []⟩ = .ok st ∧
        st.pos = r.pos ∧ st.next = r.next) := by
  generalize hD : descriptorAt m d = D at hi hform hwf ⊢
  have hN : MerkleSeq.AllValid D := hD ▸ allValid_of m d hv
  have hE : D.NoEmptyVector := hD ▸ noEmpty_of m d hv
  obtain ⟨dd, hdd, hwd⟩ := hwf
  have hn : D.node? i = some (nodeRec D i) := by unfold Descriptor.node?; rw [if_pos hi]; rfl
  have hres := walkOk_all hpe hN hE (m := m) (valueFuel D) i s scope 0 D.fuel ⟨pos, next, []⟩ dd hi
    (by unfold needW; split <;> exact valueFuel_ge D i _ (by omega)) hform hdd hwd (by simp) (by omega)
  have hG : ∀ k, k ≤ 2 → 2 * (D.nodesCount - i) + k ≤ valueFuel D := fun k hk => valueFuel_ge D i k hk
  unfold decodeValue
  rw [show D.descOf i = some dd from hdd, hn]
  dsimp only
  simp only [dat] at hres
  cases hr : V010.deser dd (bytesAt m pos (e - pos)) 0 scope with
  | error f =>
    rw [hr] at hres
    simp only [Res] at hres
    rw [hres]
    dsimp only
    exact ⟨fun c => ⟨fun h => by injection h with h; rw [h], fun h => by injection h with h; rw [h]⟩,
      fun r h => by cases h⟩
  | ok vu =>
    obtain ⟨v, used⟩ := vu
    rw [hr] at hres
    obtain ⟨st', hw', hp', _, haft⟩ := hres
    rw [hw']
    try simp only [Nat.add_zero] at hp'
    unfold After at haft
    dsimp only
    by_cases hpl : s.form = formPlace
    · rw [if_pos hpl] at haft ⊢
      by_cases hs : (nodeRec D i).sszSize ≠ 0
      · rw [if_pos hs] at haft ⊢
        obtain ⟨hnx, img, himg, _⟩ := haft
        rw [himg _ (hG 2 (by omega))]
        refine ⟨fun c => ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun r h => ?_⟩
        cases h
        exact ⟨st', rfl, by simp [hp'], hnx⟩
      · rw [if_neg hs] at haft ⊢
        obtain ⟨⟨part, count⟩, hpc, hnx, hcont⟩ := haft
        by_cases hk : (nodeRec D i).kind = kindContainer
        · rw [if_pos hk]
          obtain ⟨himg, hc1, h8⟩ := hcont hk
          rw [himg _ (by rw [if_pos hk]; exact hG 1 (by omega))]
          refine ⟨fun c => ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun r h => ?_⟩
          cases h
          refine ⟨st', rfl, by simp [hp'], ?_⟩
          rw [hnx, roundUp8_of_mod _ h8]
        · rw [if_neg hk]
          rw [hpc _ (by rw [if_neg hk]; exact hG 1 (by omega))]
          refine ⟨fun c => ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun r h => ?_⟩
          cases h
          exact ⟨st', rfl, by simp [hp'], hnx⟩
    · rw [if_neg hpl] at haft ⊢
      obtain ⟨img, himg, hnx, _⟩ := haft
      rw [himg _ (by split <;> exact hG _ (by omega))]
      refine ⟨fun c => ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun r h => ?_⟩
      cases h
      exact ⟨st', rfl, by simp [hp'], hnx⟩

end Ssz.Proofs.Reference.DecodeComposes
