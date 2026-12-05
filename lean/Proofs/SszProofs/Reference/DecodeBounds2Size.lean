import SszProofs.Reference.DecodeBounds2Grow
import SszProofs.Reference.DecodeEntry2Top

/-!
`Grow` for every accepted call (`grow_all`), and the size `DE_TOP` measures:
at most `24 + 32 × count` for a variable-size root, `mem_size` for a fixed-size one
(`top_size`). Under the entry of `ssz_deserialize` or `ssz_deserialize_size` the
measured size is below 2^38 or is a u64 `mem_size`, so it is below 2^64
(`measured_size_lt_deserialize`, `measured_size_lt_deserializeSize`): `cursor.next − v`
(label 884) and the stored size do not wrap.
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

theorem grow_step (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F : Nat) (hG : GrowAt D m e pos0 F) :
    GrowAt D m e pos0 (F + 1) := by
  intro i s scope st st' h hw
  by_cases hs : (nodeRec D i).sszSize ≠ 0
  · obtain ⟨h1, h2⟩ := fixed_acc hN hE _ _ _ _ _ _ h hs hw
    have hpl := form_place h.1.1.2.1 hs
    refine ⟨by omega, ?_⟩
    rw [if_pos hpl]; omega
  have hs0 : (nodeRec D i).sszSize = 0 := by omega
  obtain ⟨⟨⟨hi, hform, hwf, hpe, hpart⟩, hp0, hb1, hb2, hsc⟩, hF⟩ := h
  have hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56 := ⟨hb1, hb2⟩
  have hsc' : scope < 2 ^ 64 := by rcases hsc with h | h <;> omega
  have hn := node_of_lt hi
  unfold needW at hF
  rw [decWalk_succ] at hw
  unfold decStep at hw
  obtain ⟨st'', hr, hp, hnx⟩ := finish_inv _ _ _ hw
  dsimp only at hr
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at hF
    simp only [hpl, ne_eq, not_true_eq_false, if_false, if_pos hs0] at hr
    obtain ⟨g1, g2⟩ := part_grow hN hE hb i hi hwf hs0 F (by omega) (fun _ => by omega) hG
      s.p s.b scope hsc' st st'' ⟨hp0, hpe⟩ hr
    refine ⟨by omega, ?_⟩
    rw [if_pos hpl]; omega
  · rw [if_neg hpl] at hF
    simp only [hpl, ne_eq, not_false_eq_true, if_true] at hr
    by_cases hk : (nodeRec D i).kind = kindContainer
    · simp only [if_pos hk] at hr
      obtain ⟨g1, g2, _⟩ := fields_grow hN hE hb i hi hwf hk hs0 F (by omega) hG s.p scope hsc'
        ({ st with next := s.p + (nodeRec D i).valueFixed }) st'' ⟨hp0, hpe⟩ (Nat.le_refl _) hr
      dsimp only at g1 g2
      refine ⟨by omega, ?_⟩
      rw [if_neg hpl, if_pos hk]; omega
    · simp only [if_neg hk] at hr
      obtain ⟨g1, g2⟩ := part_grow hN hE hb i hi hwf hs0 F (by omega) (fun h => absurd h hk) hG
        (s.p + 8) s.p scope hsc' ({ st with next := s.p + (nodeRec D i).valueFixed }) st'' ⟨hp0, hpe⟩ hr
      obtain ⟨dd, hdd, hwd⟩ := hwf
      have hkind := DecodeComposes.var_kinds hN D.fuel i dd hdd hwd _ hn hs0
      have h24 : (nodeRec D i).valueFixed = 24 := by
        apply var_vf24 hN i _ hn hs0
        rcases hkind with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact absurd h hk
      dsimp only at g1 g2
      refine ⟨by omega, ?_⟩
      rw [if_neg hpl, if_neg hk]; omega

/-- `Grow` for every accepted call meeting `CallOk`, at every fuel. -/
theorem grow_all (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) : ∀ F, GrowAt D m e pos0 F
  | 0 => fun _ _ _ _ _ _ hw => by simp [decWalk] at hw
  | F + 1 => grow_step hN hE F (grow_all hN hE F)

/-- The size `DE_TOP` gives: `mem_size` for a fixed-size root, at most `24 + 32 × count`
for a variable-size root. -/
theorem top_size (m : Memory) (d v start count : Nat) (hv : DescriptorValid m d) (hc : count < 2 ^ 64)
    (hend : start + count ≤ 2 ^ 56) (st : DState) (size : Nat)
    (h : deTopWalk (descriptorAt m d) m v start count = .ok (st, size)) :
    size = (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize ∨ size ≤ 24 + 32 * count := by
  have hco := top_callOk m d v start count hv hc hend
  generalize hD : descriptorAt m d = D at h hco
  have hN : MerkleSeq.AllValid D := hD ▸ allValid_of m d hv
  have hE : D.NoEmptyVector := hD ▸ noEmpty_of m d hv
  dsimp only at hco
  unfold deTopWalk at h
  dsimp only at h
  by_cases hs : (nodeRec D D.root).sszSize = 0
  · rw [if_neg (by simpa using hs)] at h
    simp only [ne_eq, hs, not_true_eq_false, if_false] at hco
    cases hw : decWalk D m (start + count) (valueFuel D) D.root ⟨v, v, formTop⟩ count ⟨start, 0, []⟩ with
    | error c => rw [hw] at h; cases h
    | ok st0 =>
      rw [hw] at h
      have hsz : size = st0.next - v := by
        dsimp only at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
        · split at h
          · cases h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
      have hg := grow_all (m := m) hN hE _ _ _ _ _ _ hco hw
      have hp := acc_pos hN hE _ _ _ _ _ _ hco hw
      obtain ⟨g1, g2⟩ := hg
      rw [if_neg (show ¬formTop = formPlace by decide)] at g2
      dsimp only at g2 hp
      right
      split at g2 <;> omega
  · rw [if_pos (by simpa using hs)] at h
    left
    split at h
    · cases h
    · cases hw : decWalk D m (start + count) (valueFuel D) D.root ⟨v, v, formPlace⟩ count
          ⟨start, v + (nodeRec D D.root).memSize, []⟩ with
      | error c => rw [hw] at h; cases h
      | ok st0 =>
        rw [hw] at h
        dsimp only at h
        split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm

theorem size_lt (m : Memory) (d v start count : Nat) (hv : DescriptorValid m d) (hc : count < 2 ^ 64)
    (hend : start + count ≤ 2 ^ 56) (st : DState) (size : Nat)
    (h : deTopWalk (descriptorAt m d) m v start count = .ok (st, size)) : size < 2 ^ 64 := by
  rcases top_size m d v start count hv hc hend st size h with h1 | h1
  · rw [h1]; exact MerkleWalkBounds.u64At_lt _ _
  · omega

/-- `ssz_deserialize_size`: the size its measure pass gives is below 2^64. -/
theorem measured_size_lt_deserializeSize (m : Memory) (a : Contract.DeserializeSize.Args)
    (he : Contract.DeserializeSize.entry m a) (st : DState) (size : Nat)
    (h : deTopWalk (descriptorAt m a.type) m 0 (a.serialized + byteListOffset m a.serialized)
      (byteListCount m a.serialized) = .ok (st, size)) : size < 2 ^ 64 := by
  obtain ⟨hdv, _, _, _, _, _, _, _, _, _, hend, _⟩ := he
  exact size_lt m a.type 0 _ _ hdv (MerkleWalkBounds.u64At_lt _ _) hend st size h

/-- `ssz_deserialize`: the size either pass gives is below 2^64. -/
theorem measured_size_lt_deserialize (m : Memory) (a : Contract.Deserialize.Args)
    (he : Contract.Deserialize.entry m a) (v : Nat) (st : DState) (size : Nat)
    (h : deTopWalk (descriptorAt m a.type) m v (a.serialized + byteListOffset m a.serialized)
      (byteListCount m a.serialized) = .ok (st, size)) : size < 2 ^ 64 := by
  obtain ⟨hdv, _, _, _, _, _, _, _, _, _, _, hend, _⟩ := he
  exact size_lt m a.type v _ _ hdv (MerkleWalkBounds.u64At_lt _ _) hend st size h

end Ssz.Proofs.Reference.DecodeEntry2
