import SszProofs.Reference.FrameMerkle

/-!
Frame lemmas, part 3b: the roots `levelRoot`, `leafRoot` and `subtreeRoot`.

A level the L0 entries accept corresponds to the EthLib value of its slot (`Corr`), and
the root of a corresponding level is EthLib's root of that value (`root_of_corr`). Under
`SlotAgree` the level corresponds to the same type and the same value in `m'`
(`corr_pair`), so its roots are the same in `m'` for every fuel of at least the number of
nodes (`levelRoot_frame`, `leafRoot_frame`, `subtreeRoot_frame`).
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleLevels
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleSeq Ssz.Contract.L0

/-- `MerkleLinks.corr_of_levelOf` with the type and the value named: the type of node `i`
and the value of the slot. -/
theorem corr_at (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (dd : Desc)
    (hdd : (descriptorAt m d).desc ((descriptorAt m d).nodesCount - i + 1) i = some dd) (v : Value)
    (hval : slotValue (descriptorAt m d) m i s = some v) : Corr (descriptorAt m d) m L dd v := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨⟨hi, _, _, _⟩, hw⟩ := hL
  generalize descriptorAt m d = D at hN hi hw hdd hval ⊢
  have hall := MerkleVar.all_ok D m hN (valueFuel D)
  apply MerkleLinks.corr_walk D m i s L dd v hw
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  unfold slotValue at hval
  rw [hn] at hval
  dsimp only at hval
  obtain ⟨p, b, form⟩ := s
  dsimp only at hval ⊢
  split at hval
  · rename_i hform
    subst hform
    split at hval
    · exact hall.1 _ _ _ _ _ _ hval hdd
    · rename_i hs
      have := hall.2.1 _ _ _ _ _ _ _ hval hdd
      have hvl : valueLevel D m i ⟨p, b, formPlace⟩ =
          partLevel D (depthOf D i) i (b + partOffset m p) (partCount m p) := by
        unfold depthOf
        simp [valueLevel, hn, show n.sszSize = 0 by omega]
      rw [hvl]; exact this
  · rename_i hform
    split at hval
    · split at hval
      · exact hall.2.2.1 _ _ _ _ _ _ _ _ hform hval hdd
      · cases hval
    · cases hval

/-- The two forms of a corresponding level: packed leaves, or leaves that are the roots of
nested values with gaps (`none`; only a POSITIONS level has them). -/
theorem corr_cases {D : Descriptor} {m : Memory} {L : Level} {dd : Desc} {v : Value} (h : Corr D m L dd v) :
    (∃ (depth a len mixin length : Nat) (lim : Option Nat) (mix : Option ByteArray), L = packedLevel depth a len mixin length ∧
        merkleLayout dd v = .ok ⟨.packed (packBytes (bytesAt m a len)), lim, mix⟩) ∨
    (L.mode ≠ modePacked ∧ ∃ (slots : List (Option (Desc × Value))) (lim : Option Nat) (mix : Option ByteArray),
        merkleLayout dd v = .ok ⟨.nested slots, lim, mix⟩ ∧ L.count = slots.length ∧
        (∀ k (hk : k < slots.length) p, slots[k] = some p →
          p.1.nesting + 1 ≤ dd.nesting ∧ childGap D L k = false ∧
            Corr D m (childLevel D m L k).1 p.1 p.2) ∧
        (∀ k (hk : k < slots.length), slots[k] = none → childGap D L k = true)) := by
  cases h with
  | packed d v depth a len mixin length cap mix hl _ _ _ _ =>
    exact Or.inl ⟨depth, a, len, mixin, length, some cap, mix, rfl, hl⟩
  | packedSpine d v depth a len mixin length mix hl _ _ =>
    exact Or.inl ⟨depth, a, len, mixin, length, none, mix, rfl, hl⟩
  | nested L d v pairs cap mix hl hmode hmode2 hcount _ _ _ _ hnest hchild =>
    refine Or.inr ⟨hmode, pairs.map some, some cap, mix, hl, by simpa using hcount, ?_, ?_⟩
    · intro k hk p hp
      have hk' : k < pairs.length := by simpa using hk
      simp only [List.getElem_map, Option.some.injEq] at hp
      subst hp
      exact ⟨hnest k hk', childGap_of_ne D L k hmode2, hchild k hk'⟩
    · intro k hk hp
      simp at hp
  | nestedSpine L d v pairs mix hl hmode hmode2 hcount _ _ hnest hchild =>
    refine Or.inr ⟨hmode, pairs.map some, none, mix, hl, by simpa using hcount, ?_, ?_⟩
    · intro k hk p hp
      have hk' : k < pairs.length := by simpa using hk
      simp only [List.getElem_map, Option.some.injEq] at hp
      subst hp
      exact ⟨hnest k hk', childGap_of_ne D L k hmode2, hchild k hk'⟩
    · intro k hk hp
      simp at hp
  | positions L d v slots w hl hmode hcount _ hmix hnest hgap hfield hchild =>
    exact Or.inr ⟨by rw [hmode]; decide, slots, none, some w, hl, hcount,
      fun k hk p hp => ⟨hnest k hk p hp, hfield k hk p hp, hchild k hk p hp⟩, hgap⟩

/-- Two levels that correspond to the same type and value, in two memories and views,
have the same leaves. -/
theorem corr_leaf_eq {D D' : Descriptor} {m m' : Memory} {L : Level} {dd : Desc} {v : Value}
    (c1 : Corr D m L dd v) (c2 : Corr D' m' L dd v) (f : Nat) (hf : dd.nesting ≤ f + 1) (k : Nat)
    (hk : k < L.count) : leafRoot D' m' f L k = leafRoot D m f L k := by
  rcases corr_cases c1 with ⟨depth, a, len, mixin, length, lim, mix, hL1, hl1⟩ |
    ⟨hm1, slots, lim, mix, hl1, hc1, hch1, hg1⟩
  · rcases corr_cases c2 with ⟨depth', a', len', mixin', length', lim', mix', hL2, hl2⟩ | ⟨hm2, _⟩
    · have ha : a' = a := by
        have := congrArg Level.a (hL2.symm.trans hL1); simpa [packedLevel] using this
      have hb : len' = len := by
        have := congrArg Level.b (hL2.symm.trans hL1); simpa [packedLevel] using this
      subst ha hb
      rw [hl1] at hl2
      simp only [Except.ok.injEq, MerkleLayout.mk.injEq, Leaves.packed.injEq] at hl2
      have hpk : packBytes (bytesAt m' a' len') = packBytes (bytesAt m a' len') := hl2.1.symm
      subst hL1
      rw [leafRoot_eq, leafRoot_eq]
      simp only [packedLevel, if_true]
      have hsz : k < (packBytes (bytesAt m a' len')).size := by
        rw [packBytes_size, bytesAt_size]; simpa [packedLevel] using hk
      have e1 := packedChunk_eq m' (packedLevel depth a' len' mixin length) k
        (by simp only [packedLevel]; rw [hpk]; exact hsz)
      have e2 := packedChunk_eq m (packedLevel depth a' len' mixin length) k (by simp only [packedLevel]; exact hsz)
      simp only [packedLevel] at e1 e2
      rw [e1, e2]; simp only [hpk]
    · exfalso; apply hm2; rw [hL1]; rfl
  · rcases corr_cases c2 with ⟨_, _, _, _, _, _, _, hL2, _⟩ | ⟨hm2, slots', lim', mix', hl2, hc2, hch2, hg2⟩
    · exfalso; apply hm1; rw [hL2]; rfl
    · rw [hl1] at hl2
      simp only [Except.ok.injEq, MerkleLayout.mk.injEq, Leaves.nested.injEq] at hl2
      have hp : slots' = slots := hl2.1.symm
      subst hp
      have hkp : k < slots'.length := by omega
      cases hs : slots'[k] with
      | none =>
        rw [leafRoot_of_gap D' m' f L k hm1 (hg2 k hkp hs), leafRoot_of_gap D m f L k hm1 (hg1 k hkp hs)]
      | some p =>
        obtain ⟨hn1, hgp1, hchild1⟩ := hch1 k hkp p hs
        obtain ⟨hn2, hgp2, hchild2⟩ := hch2 k hkp p hs
        rw [leafRoot_of_not_gap D' m' f L k hm1 hgp2, leafRoot_of_not_gap D m f L k hm1 hgp1]
        have r1 := MerkleComposes.root_of_corr D m _ _ _ hchild1 f (by omega)
        have r2 := MerkleComposes.root_of_corr D' m' _ _ _ hchild2 f (by omega)
        rw [r1] at r2
        exact (Except.ok.inj r2).symm

/-- Under `SlotAgree`, an accepted level corresponds to the same type and value in both
memories, a type of nesting at most the number of nodes plus one. -/
theorem corr_pair {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) :
    ∃ dd v, Corr (descriptorAt m d) m L dd v ∧ Corr (descriptorAt m' d) m' L dd v ∧
      dd.nesting ≤ (descriptorAt m d).nodesCount + 1 := by
  have hi := h.slot.1
  obtain ⟨dd, hdd⟩ := MerkleLinks.desc_exists (descriptorAt m d) (allValid_of h.valid)
    ((descriptorAt m d).nodesCount - i) i (by omega) hi
  obtain ⟨v, hval⟩ := Option.isSome_iff_exists.mp h.slot.2.1
  have c1 := corr_at m d i s L h.valid hL dd hdd v hval
  have hdd' : (descriptorAt m' d).desc ((descriptorAt m' d).nodesCount - i + 1) i = some dd := by
    rw [desc_same h.same, h.same.nodesCount]; exact hdd
  have hval' : slotValue (descriptorAt m' d) m' i s = some v := by rw [h.slotSame.value]; exact hval
  have c2 := corr_at m' d i s L (descriptorValid_frame h.valid h.desc) (levelOf_frame h hL) dd hdd' v hval'
  have hn := MerkleComposes.desc_nesting _ _ i dd hdd
  exact ⟨dd, v, c1, c2, by omega⟩

/-- `ssz_level_leaf`'s reference is the same in `m'`. -/
theorem leafRoot_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (f : Nat) (hf : (descriptorAt m d).nodesCount ≤ f) (k : Nat)
    (hk : k < L.count) : leafRoot (descriptorAt m' d) m' f L k = leafRoot (descriptorAt m d) m f L k := by
  obtain ⟨dd, v, c1, c2, hn⟩ := corr_pair h hL
  exact corr_leaf_eq c1 c2 f (by omega) k hk

/-- `ssz_subtree_root`'s reference is the same in `m'`. -/
theorem subtreeRoot_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (f : Nat) (hf : (descriptorAt m d).nodesCount ≤ f) (lo depth : Nat) :
    Reference.subtreeRoot (descriptorAt m' d) m' f L lo depth = Reference.subtreeRoot (descriptorAt m d) m f L lo depth := by
  unfold Reference.subtreeRoot
  exact MerkleLinks.subtreeWith_congr _ _ L.count (fun k hk => leafRoot_frame h hL f hf k hk) depth lo

/-- `ssz_level_root`'s reference is the same in `m'`. -/
theorem levelRoot_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (f : Nat) (hf : (descriptorAt m d).nodesCount + 1 ≤ f) :
    levelRoot (descriptorAt m' d) m' f L = levelRoot (descriptorAt m d) m f L := by
  obtain ⟨dd, v, c1, c2, hn⟩ := corr_pair h hL
  have r1 := MerkleComposes.root_of_corr _ m L dd v c1 f (by omega)
  have r2 := MerkleComposes.root_of_corr _ m' L dd v c2 f (by omega)
  rw [r1] at r2
  exact (Except.ok.inj r2).symm

/-- The contract fuel `valueFuel` is enough. -/
theorem valueFuel_ge (D : Descriptor) : D.nodesCount + 1 ≤ valueFuel D := by unfold valueFuel; omega

end Ssz.Proofs.Reference.Frame
