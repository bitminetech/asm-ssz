import SszProofs.Reference.GindexTurn

/-!
`step_rel`: one loop turn of `Reference.gindexWalk` against EthLib's step, for every
kind a valid descriptor node can have.
-/
namespace Ssz.Proofs.Reference.GindexRel

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.GindexArith Ssz.Proofs.Reference.GindexEth Ssz.Proofs.Reference.MerkleNodes
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.GindexStep
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleFixed Ssz.Proofs.Reference.GindexKinds
  Ssz.Proofs.Reference.GindexTurn

theorem step_rel (D : Descriptor) (hN : AllValid D) (st : GState) (d : Desc) (A : Nat) (hinv : Inv D st d A)
    (s : Nat) (last : Bool) : StepRel D st d A s last := by
  obtain ⟨hA, hrel, hcase⟩ := hinv
  rcases hcase with ⟨hp, hb⟩ | ⟨hp, g, hd⟩
  · refine Or.inl ⟨.noParts, ?_, walk_noParts D st s last (Or.inl hp)⟩
    rcases hb with rfl | ⟨w, rfl⟩ <;> rfl
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  cases hn : D.node? st.node with
  | none => simp [Descriptor.desc, hn] at hd
  | some n =>
  have hv := hN _ (node_lt hn)
  have hnr := nodeRec_eq hn
  rw [desc_succ D g _ n hn] at hd
  by_cases k1 : n.kind = kindUint
  · rw [if_pos k1] at hd; cases hd
    exact Or.inl ⟨.noParts, rfl, walk_noParts D st s last (Or.inr (by rw [hnr, k1]; decide))⟩
  rw [if_neg k1] at hd
  by_cases k2 : n.kind = kindBoolean
  · rw [if_pos k2] at hd; cases hd
    exact Or.inl ⟨.noParts, rfl, walk_noParts D st s last (Or.inr (by rw [hnr, k2]; decide))⟩
  rw [if_neg k2] at hd
  have hk : ¬n.kind ≤ kindBoolean := by
    apply not_basic ⟨k1, k2⟩
    intro h0
    rw [h0] at hd
    simp [kindByteVector, kindByteList, kindBitVector, kindBitList, kindVector, kindList, kindContainer] at hd
  have hlen : n.length < 2 ^ 64 := by have := len_lt D st.node; rwa [hnr] at this
  by_cases k3 : n.kind = kindByteVector
  · rw [if_pos k3] at hd; cases hd
    have hL : isListKind n.kind = false := by rw [k3]; rfl
    by_cases hs : s = stepLength
    · subst hs; exact len_other D st _ A last n hp hnr hk hL (byteVector_len _)
    have := byteVector_pos n.length s
    rw [show (31 : Nat) = 32 - 1 from rfl] at this
    exact packed_turn D st A s last n hA hrel hp hn hk hs 32 (by decide) (by rw [k3]; decide)
      (Or.inl ⟨Or.inl k3, rfl⟩) (node_byteVector hv hn k3).2.2 _ _ (Or.inr ⟨1, rfl⟩) (by rw [this, hL]; rfl)
  rw [if_neg k3] at hd
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4] at hd; cases hd
    have hL : isListKind n.kind = true := by rw [k4]; rfl
    by_cases hs : s = stepLength
    · subst hs; exact len_list D st _ A last n hrel hp hnr hk hL (byteList_len _)
    have := byteList_pos n.length s
    rw [show (31 : Nat) = 32 - 1 from rfl] at this
    exact packed_turn D st A s last n hA hrel hp hn hk hs 32 (by decide) (by rw [k4]; decide)
      (Or.inl ⟨Or.inr k4, rfl⟩) (node_byteList hv hn k4).2 _ _ (Or.inr ⟨1, rfl⟩) (by rw [this, hL]; rfl)
  rw [if_neg k4] at hd
  by_cases k5 : n.kind = kindBitVector
  · rw [if_pos k5] at hd; cases hd
    have hL : isListKind n.kind = false := by rw [k5]; rfl
    by_cases hs : s = stepLength
    · subst hs; exact len_other D st _ A last n hp hnr hk hL (bitVector_len _)
    have := bitVector_pos n.length s
    rw [show (255 : Nat) = 256 - 1 from rfl] at this
    exact packed_turn D st A s last n hA hrel hp hn hk hs 256 (by decide) (by rw [k5]; decide)
      (Or.inr ⟨by rw [k5]; decide, Or.inl k5, rfl⟩) (node_bitVector hv hn k5).2 _ _ (Or.inl rfl)
      (by rw [this, hL]; rfl)
  rw [if_neg k5] at hd
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6] at hd; cases hd
    have hL : isListKind n.kind = true := by rw [k6]; rfl
    by_cases hs : s = stepLength
    · subst hs; exact len_list D st _ A last n hrel hp hnr hk hL (bitList_len _)
    have := bitList_pos n.length s
    rw [show (255 : Nat) = 256 - 1 from rfl] at this
    exact packed_turn D st A s last n hA hrel hp hn hk hs 256 (by decide) (by rw [k6]; decide)
      (Or.inr ⟨by rw [k6]; decide, Or.inr k6, rfl⟩) (node_bitList hv hn k6).2 _ _ (Or.inl rfl)
      (by rw [this, hL]; rfl)
  rw [if_neg k6] at hd
  by_cases k7 : n.kind = kindVector
  · rw [if_pos k7] at hd
    obtain ⟨ed, hed, rfl⟩ := Option.map_eq_some_iff.mp hd
    have hL : isListKind n.kind = false := by rw [k7]; rfl
    by_cases hs : s = stepLength
    · subst hs; exact len_other D st _ A last n hp hnr hk hL (vector_len _ _)
    exact seq_turn D hN st A s last n hA hrel hp hn hk hs (Or.inl k7) g ed hed _
      (by rw [vector_pos, hL]; rfl)
  rw [if_neg k7] at hd
  by_cases k8 : n.kind = kindList
  · rw [if_pos k8] at hd
    obtain ⟨ed, hed, rfl⟩ := Option.map_eq_some_iff.mp hd
    have hL : isListKind n.kind = true := by rw [k8]; rfl
    by_cases hs : s = stepLength
    · subst hs; exact len_list D st _ A last n hrel hp hnr hk hL (list_len _ _)
    obtain ⟨en, hen⟩ := desc_node D g _ ed hed
    have hw1 := (elem_size D hN g _ en ed hen hed).2.1
    exact seq_turn D hN st A s last n hA hrel hp hn hk hs (Or.inr k8) g ed hed _
      (by rw [list_pos _ _ _ hw1, hL]; rfl)
  rw [if_neg k8] at hd
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9] at hd
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
    obtain ⟨fs, hfs, ds, hds, rfl⟩ := hd
    have hL : isListKind n.kind = false := by rw [k9]; rfl
    by_cases hs : s = stepLength
    · subst hs; exact len_other D st _ A last n hp hnr hk hL (container_len _ _)
    obtain ⟨hdl, hdget⟩ := option_mapM_spec _ _ ds hds
    have hfl := fieldsOf_length D n fs hfs
    obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, hc⟩ := hv
    rw [hn] at hn'; cases hn'
    have hfc := (hc k9).1
    have hleaf : gindexLeaf D st n s =
        if n.length ≤ s then .error Status.NO_SUCH_FIELD else .ok (s, (fieldRec D (n.element + s)).node, false) := by
      unfold gindexLeaf; rw [if_pos k9]
    have hrs := container_pos (fieldNames n.length) ds s
    by_cases hle : n.length ≤ s
    · rw [dif_neg (by omega)] at hrs
      exact err_pos D st _ A s last n hp hnr hk hs (.noSuchField s) (by rw [hleaf, if_pos hle]; rfl) hrs
    rw [dif_pos (by omega)] at hrs
    rw [if_neg hle] at hleaf
    have hdep : treeDepth n.chunks = depthFor ds.length := by
      rw [node_container (hN _ (node_lt hn)) hn k9, ← depthFor_eq_treeDepth, hdl, hfl]
    have hsf : (fieldRec D (n.element + s)).node = fs[s].node := by
      rw [← fieldRec_eq (by omega), fieldsOf_get D n fs hfs s (by omega)]
    refine finish_pos D st _ A s last n hA hrel hp hnr hk hs s _ false (ds[s]'(by omega)) hleaf ?_ ?_ ?_ ?_
    · rw [hdep]; have := le_pow_depth ds.length; omega
    · have := depth_le D st.node; rwa [hnr] at this
    · rw [toStep_pos s hs, hrs, hL, hdep]; rfl
    · refine Or.inr ⟨rfl, g, ?_⟩
      rw [hsf]
      have := hdget s (by omega) (by omega)
      exact this
  · rw [if_neg k9] at hd; cases hd

end Ssz.Proofs.Reference.GindexRel
