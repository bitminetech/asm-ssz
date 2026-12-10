import SszProofs.Reference.TopComposesThm

/-!
`TopComposes`, verdict and size, for every valid descriptor and every encoding.
-/
namespace Ssz.Proofs.Reference.TopComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeComposes

theorem refTail_error (D : Descriptor) (c : Nat) : refTail D (.error c) = .error c := rfl

/-- `DE_TOP` agrees with `Reference.decode`: the same refusal with the same code; on
acceptance the size `topImageSize` states. -/
theorem top_composes (m : Memory) (d v start count : Nat) (hv : DescriptorValid m d) :
    Agree (Reference.decode (descriptorAt m d) (bytesAt m start count))
      (deTopWalk (descriptorAt m d) m v start count) := by
  generalize hD : descriptorAt m d = D
  have hN : MerkleSeq.AllValid D := hD ▸ allValid_of m d hv
  have hE : D.NoEmptyVector := hD ▸ noEmpty_of m d hv
  have hr : D.root < D.nodesCount := hD ▸ hv.2.2.2.2.2.2.2.1
  obtain ⟨dd, hdd, hwd⟩ : ∃ dd, D.rootDesc = some dd ∧ dd.wellFormed = .ok () := hD ▸ hv.2.2.2.2.2.2.2.2.2.2.1
  have hn : D.node? D.root = some (nodeRec D D.root) := by unfold Descriptor.node?; rw [if_pos hr]; rfl
  have hdec : Reference.decode D (bytesAt m start count) =
      refTail D (V010.decodeBytes dd (bytesAt m start count)) := by
    unfold Reference.decode refTail; rw [hdd]; rfl
  rw [hdec]
  have hsz : (bytesAt m start count).size = count := bytesAt_size m start count
  have hdat : dat m start (start + count) = bytesAt m start count := by
    show bytesAt m start (start + count - start) = _; rw [Nat.add_sub_cancel_left]
  have W := walkOk_all (m := m) (e := start + count) (pos0 := start) (by omega) hN hE (valueFuel D)
  have hfix := desc_fixed D hN _ _ dd hdd hwd
  have hv' := hN D.root hr
  have hd2 : D.desc (D.nodesCount + 1) D.root = some dd := hdd
  rw [desc_succ D D.nodesCount D.root _ hn] at hd2
  have shape := dd_shape D D.nodesCount _ dd hd2
  unfold deTopWalk
  dsimp only
  by_cases hs : (nodeRec D D.root).sszSize = 0
  · -- variable size: `SSZ_FORM_TOP`
    rw [if_neg (by simpa using hs)]
    have hres := W D.root ⟨v, v, formTop⟩ count 0 D.fuel ⟨start, 0, []⟩ dd hr
      (by unfold needW; dsimp only; rw [if_neg (by decide)]; exact valueFuel_ge D D.root 0 (by omega))
      (Or.inr ⟨hs, Or.inr rfl⟩) hdd hwd (by simp) (by omega)
    rw [hdat] at hres
    generalize decWalk D m (start + count) (valueFuel D) D.root ⟨v, v, formTop⟩ count ⟨start, 0, []⟩ = w at hres ⊢
    have hagree := var_tail D hn (start + count) start count v ⟨v, v, formTop⟩ rfl rfl hs rfl _ _ _ hres
      (decide ((nodeRec D D.root).kind = kindByteList ∨ (nodeRec D D.root).kind = kindBitList))
      (by
        intro hk val p hR
        have hk' : (nodeRec D D.root).kind = kindByteList ∨ (nodeRec D D.root).kind = kindBitList := by
          simpa using hk
        have hR' : V010.deser dd (bytesAt m start count) 0 (bytesAt m start count).size = .ok (val, p) := by
          rw [hsz]; exact hR
        rw [← hsz]
        apply deser_bytes_end _ dd _ val p hR'
        rcases shape with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨_, h⟩ | ⟨k, _⟩ | ⟨_, h⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨_, h⟩ | ⟨k, _⟩ | ⟨k, _⟩ <;>
          first
          | exact Or.inl ⟨_, h⟩
          | exact Or.inr (Or.inl ⟨_, h⟩)
          | exact Or.inr (Or.inr h)
          | (rcases hk' with hk' | hk' <;> rw [hk'] at k <;> exact absurd k (by decide)))
    rw [db_eq dd _ (fun w hw => by rw [hfix, hs] at hw; simp [szOf] at hw), hsz]
    cases w with
    | error c => simpa [varTail] using hagree
    | ok st => simpa [varTail] using hagree
  · rw [if_pos (by simpa using hs)]
    by_cases hearly : (nodeRec D D.root).kind ≠ kindContainer ∧ (nodeRec D D.root).kind ≠ kindVector ∧
        count ≠ (nodeRec D D.root).sszSize
    · rw [if_pos hearly]
      obtain ⟨k1, k2, k3⟩ := hearly
      rcases shape with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ |
        ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
      · have := (node_uint hv' hn k).1
        rw [if_neg (by rw [k]; decide)]
        unfold V010.decodeBytes; dsimp only; rw [hsz, if_pos (by omega)]; exact agree_error _
      · have := (node_bool hv' hn k).1
        rw [if_neg (by rw [k]; decide)]
        unfold V010.decodeBytes; dsimp only; unfold V010.boolBytes; rw [hsz, if_pos (by omega)]
        exact agree_error _
      · have := (node_byteVector hv' hn k).1
        rw [if_pos k]
        unfold V010.decodeBytes; dsimp only; rw [hsz, if_pos (by omega)]; exact agree_error _
      · exact absurd (node_byteList hv' hn k).1 hs
      · have := (node_bitVector hv' hn k).1
        rw [if_neg (by rw [k]; decide)]
        unfold V010.decodeBytes; dsimp only; rw [hsz, if_pos (by omega)]; exact agree_error _
      · exact absurd (node_bitList hv' hn k).1 hs
      · exact absurd k k2
      · exact absurd (node_list hv' hn k) hs
      · exact absurd k k1
      · exact absurd (node_bitList hv' hn k).1 hs
      · exact absurd (node_list hv' hn k) hs
      · exact absurd k k1
    · rw [if_neg hearly]
      have hres := W D.root ⟨v, v, formPlace⟩ count 0 D.fuel ⟨start, v + (nodeRec D D.root).memSize, []⟩ dd hr
        (by unfold needW; dsimp only; rw [if_pos rfl]; exact valueFuel_ge D D.root 1 (by omega))
        (Or.inl rfl) hdd hwd (by simp) (by omega)
      rw [hdat] at hres
      generalize decWalk D m (start + count) (valueFuel D) D.root ⟨v, v, formPlace⟩ count
        ⟨start, v + (nodeRec D D.root).memSize, []⟩ = w at hres ⊢
      have hagree := fixed_tail D hn (start + count) start count v ⟨v, v, formPlace⟩ rfl hs rfl _ _ _ hres
      rw [db_eq dd _ (fun w hw => by
        rw [hfix] at hw; simp only [szOf, if_neg hs, Option.some.injEq] at hw
        rcases shape with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, e, h⟩ | ⟨k, _⟩ |
          ⟨k, ns, fs, h⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, a, ns, fs, h⟩
        all_goals first
          | exact Or.inl ⟨e, _, h⟩
          | exact Or.inr (Or.inl ⟨ns, fs, h⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨a, ns, fs, h⟩))
          | exact absurd (node_bitList hv' hn k).1 hs
          | exact absurd (node_list hv' hn k) hs
          | (right; right; right; rw [hsz]; have := hearly; simp only [not_and, Classical.not_not] at this
             rw [← hw]; exact (this (by rw [k]; decide) (by rw [k]; decide)).symm)), hsz]
      cases w with
      | error c => simpa [fixTail] using hagree
      | ok st => simpa [fixTail] using hagree

end Ssz.Proofs.Reference.TopComposes
