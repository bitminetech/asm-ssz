import SszProofs.Reference.GindexTurn
import SszProofs.Reference.GindexNodes
import SszProofs.Reference.GindexLayout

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

/-- `isListKind` of the kinds that are not lists. -/
theorem notCont {n : TypeNode} (h : n.kind ≠ kindContainer) : ¬(n.kind = kindContainer ∧ n.chunks = chunksSpine) :=
  fun hh => h hh.1

theorem step_rel (D : Descriptor) (hN : AllValid D) (st : GState) (d : Desc) (A : Nat) (hinv : Inv D st d A)
    (s : Nat) (last : Bool) (hs64 : s < 2 ^ 64) : StepRel D st d A s last := by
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
  by_cases k1 : n.kind = kindUint
  · have := GindexNodes.desc_uint D g _ n hn k1 d hd
    subst this
    exact Or.inl ⟨.noParts, rfl, walk_noParts D st s last (Or.inr (by rw [hnr, k1]; try decide))⟩
  by_cases k2 : n.kind = kindBoolean
  · have := GindexNodes.desc_bool D g _ n hn k2 d hd
    subst this
    exact Or.inl ⟨.noParts, rfl, walk_noParts D st s last (Or.inr (by rw [hnr, k2]; try decide))⟩
  have hk : ¬n.kind ≤ kindBoolean := by
    apply not_basic ⟨k1, k2⟩
    intro h0
    exact GindexNodes.desc_other D g _ n hn k1 k2 (by rw [h0]; decide) (by rw [h0]; decide)
      (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
      (by rw [h0]; decide) d hd
  have hlen : n.length < 2 ^ 64 := by have := len_lt D st.node; rwa [hnr] at this
  by_cases k3 : n.kind = kindByteVector
  · have := GindexNodes.desc_byteVector D g _ n hn k3 d hd
    subst this
    have hL : isListKind n.kind = false := by rw [k3]; rfl
    have hsp := GindexNodes.ne_spine_of_kind hv hn (by rw [k3]; decide) (by rw [k3]; decide) (by rw [k3]; decide)
    by_cases hs : s = stepLength
    · subst hs; exact len_other D st _ A last n hp hnr hk hL (byteVector_len _)
    by_cases hs2 : s = stepActiveFields
    · subst hs2
      exact act_other D st _ A last n hp hnr hk (notCont (by rw [k3]; decide)) (byteVector_active _)
    have := byteVector_pos n.length s
    rw [show (31 : Nat) = 32 - 1 from rfl] at this
    exact packed_turn D st A s last n hA hrel hp hn hk hs hs2 hsp 32 (by decide) (by rw [k3]; decide)
      (Or.inl ⟨Or.inl k3, rfl⟩) (node_byteVector hv hn k3).2.2 _ _ (Or.inr ⟨1, rfl⟩) (by rw [this, hL]; rfl)
  by_cases k4 : n.kind = kindByteList
  · have := GindexNodes.desc_byteList D g _ n hn k4 d hd
    subst this
    have hL : isListKind n.kind = true := by rw [k4]; rfl
    have hsp := GindexNodes.ne_spine_of_kind hv hn (by rw [k4]; decide) (by rw [k4]; decide) (by rw [k4]; decide)
    by_cases hs : s = stepLength
    · subst hs; exact len_list D st _ A last n hrel hp hnr hk hL (byteList_len _)
    by_cases hs2 : s = stepActiveFields
    · subst hs2
      exact act_other D st _ A last n hp hnr hk (notCont (by rw [k4]; decide)) (byteList_active _)
    have := byteList_pos n.length s
    rw [show (31 : Nat) = 32 - 1 from rfl] at this
    exact packed_turn D st A s last n hA hrel hp hn hk hs hs2 hsp 32 (by decide) (by rw [k4]; decide)
      (Or.inl ⟨Or.inr k4, rfl⟩) (node_byteList hv hn k4).2 _ _ (Or.inr ⟨1, rfl⟩) (by rw [this, hL]; rfl)
  by_cases k5 : n.kind = kindBitVector
  · have := GindexNodes.desc_bitVector D g _ n hn k5 d hd
    subst this
    have hL : isListKind n.kind = false := by rw [k5]; rfl
    have hsp := GindexNodes.ne_spine_of_kind hv hn (by rw [k5]; decide) (by rw [k5]; decide) (by rw [k5]; decide)
    by_cases hs : s = stepLength
    · subst hs; exact len_other D st _ A last n hp hnr hk hL (bitVector_len _)
    by_cases hs2 : s = stepActiveFields
    · subst hs2
      exact act_other D st _ A last n hp hnr hk (notCont (by rw [k5]; decide)) (bitVector_active _)
    have := bitVector_pos n.length s
    rw [show (255 : Nat) = 256 - 1 from rfl] at this
    exact packed_turn D st A s last n hA hrel hp hn hk hs hs2 hsp 256 (by decide) (by rw [k5]; decide)
      (Or.inr ⟨by rw [k5]; decide, Or.inl k5, rfl⟩) (node_bitVector hv hn k5).2 _ _ (Or.inl rfl)
      (by rw [this, hL]; rfl)
  by_cases k6 : n.kind = kindBitList
  · have hL : isListKind n.kind = true := by rw [k6]; rfl
    by_cases hsp : n.chunks = chunksSpine
    · have := GindexNodes.desc_bitList_spine D g _ n hn k6 hsp d hd
      subst this
      by_cases hs : s = stepLength
      · subst hs; exact len_list D st _ A last n hrel hp hnr hk hL (progressiveBitList_len _)
      by_cases hs2 : s = stepActiveFields
      · subst hs2
        exact act_other D st _ A last n hp hnr hk (notCont (by rw [k6]; decide)) (progressiveBitList_active _)
      exact bits_turn_spine D st A s last n hA hrel hp hn hk hs hs2 hs64 hsp k6 _ (progressiveBitList_pos s)
    · have := GindexNodes.desc_bitList_bounded D g _ n hn k6 hsp d hd
      subst this
      by_cases hs : s = stepLength
      · subst hs; exact len_list D st _ A last n hrel hp hnr hk hL (bitList_len _)
      by_cases hs2 : s = stepActiveFields
      · subst hs2
        exact act_other D st _ A last n hp hnr hk (notCont (by rw [k6]; decide)) (bitList_active _)
      have := bitList_pos n.length s
      rw [show (255 : Nat) = 256 - 1 from rfl] at this
      exact packed_turn D st A s last n hA hrel hp hn hk hs hs2 hsp 256 (by decide) (by rw [k6]; decide)
        (Or.inr ⟨by rw [k6]; decide, Or.inr k6, rfl⟩) ((node_bitList hv hn k6).2 hsp) _ _ (Or.inl rfl)
        (by rw [this, hL]; rfl)
  by_cases k7 : n.kind = kindVector
  · obtain ⟨ed, hed, rfl⟩ := GindexNodes.desc_vector D g _ n hn k7 d hd
    have hL : isListKind n.kind = false := by rw [k7]; rfl
    have hsp := GindexNodes.ne_spine_of_kind hv hn (by rw [k7]; decide) (by rw [k7]; decide) (by rw [k7]; decide)
    by_cases hs : s = stepLength
    · subst hs; exact len_other D st _ A last n hp hnr hk hL (vector_len _ _)
    by_cases hs2 : s = stepActiveFields
    · subst hs2
      exact act_other D st _ A last n hp hnr hk (notCont (by rw [k7]; decide)) (vector_active _ _)
    exact seq_turn D hN st A s last n hA hrel hp hn hk hs hs2 hsp (Or.inl k7) g ed hed _
      (by rw [vector_pos, hL]; rfl)
  by_cases k8 : n.kind = kindList
  · have hL : isListKind n.kind = true := by rw [k8]; rfl
    by_cases hsp : n.chunks = chunksSpine
    · obtain ⟨ed, hed, rfl⟩ := GindexNodes.desc_list_spine D g _ n hn k8 hsp d hd
      by_cases hs : s = stepLength
      · subst hs; exact len_list D st _ A last n hrel hp hnr hk hL (progressiveList_len _ _)
      by_cases hs2 : s = stepActiveFields
      · subst hs2
        exact act_other D st _ A last n hp hnr hk (notCont (by rw [k8]; decide)) (progressiveList_active _ _)
      exact seq_turn_spine D hN st A s last n hA hrel hp hn hk hs hs2 hs64 hsp k8 g ed hed _
        (progressiveList_pos ed s)
    · obtain ⟨ed, hed, rfl⟩ := GindexNodes.desc_list_bounded D g _ n hn k8 hsp d hd
      by_cases hs : s = stepLength
      · subst hs; exact len_list D st _ A last n hrel hp hnr hk hL (list_len _ _)
      by_cases hs2 : s = stepActiveFields
      · subst hs2
        exact act_other D st _ A last n hp hnr hk (notCont (by rw [k8]; decide)) (list_active _ _)
      obtain ⟨en, hen⟩ := desc_node D g _ ed hed
      have hw1 := (elem_size D hN g _ en ed hen hed).2.1
      exact seq_turn D hN st A s last n hA hrel hp hn hk hs hs2 hsp (Or.inr k8) g ed hed _
        (by rw [list_pos _ _ _ hw1, hL]; rfl)
  by_cases k9 : n.kind = kindContainer
  · have hL : isListKind n.kind = false := by rw [k9]; rfl
    by_cases hsp : n.chunks = chunksSpine
    · obtain ⟨fs, ds, hfs, hds, rfl⟩ := GindexNodes.desc_container_spine D g _ n hn k9 hsp d hd
      by_cases hs : s = stepLength
      · subst hs; exact len_other D st _ A last n hp hnr hk hL (progressiveContainer_len _ _ _)
      by_cases hs2 : s = stepActiveFields
      · subst hs2
        exact act_prog D st _ A last n hrel hp hnr hk ⟨k9, hsp⟩ (progressiveContainer_active _ _ _)
      obtain ⟨hdl, hdget⟩ := option_mapM_spec _ _ ds hds
      have hfl := fieldsOf_length D n fs hfs
      have hfc : n.element + n.length ≤ D.fieldsCount := by
        obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, hc, _⟩ := hv
        rw [hn] at hn'; cases hn'
        exact (hc k9).1
      by_cases hle : n.length ≤ s
      · have hrs := progressiveContainer_pos (Ssz.Reference.activeBits (fs.map TypeField.position))
          (fieldNames n.length) ds s
        rw [dif_neg (by omega)] at hrs
        exact err_pos D st _ A s last n hp hnr hk hs hs2 (.noSuchField s)
          (by rw [leaf_container_spine D st n s k9 hsp, if_pos hle]; rfl) hrs
      · have hvalid := GindexNodes.positions_valid hv hn k9 hsp fs hfs
        have hlt : s < (fs.map TypeField.position).length := by simp [hfl]; omega
        have hlp := GindexLayout.layoutPosition_activeBits (fs.map TypeField.position) hvalid.1 s hlt
        have hrs := progressiveContainer_pos (Ssz.Reference.activeBits (fs.map TypeField.position))
          (fieldNames n.length) ds s
        rw [dif_pos (by omega), hlp] at hrs
        have hfr : fieldRec D (n.element + s) = fs[s]'(by omega) := by
          rw [← fieldRec_eq (by omega), fieldsOf_get D n fs hfs s (by omega)]
        have hpos : (fs.map TypeField.position)[s]'hlt = (fieldRec D (n.element + s)).flags >>> fieldPositionShift := by
          rw [hfr, List.getElem_map, TypeField.position, Nat.shiftRight_eq_div_pow]
        have hc64 : (fs.map TypeField.position)[s]'hlt < 2 ^ 64 := by
          have := hvalid.2 _ (List.getElem_mem hlt)
          omega
        have hsf : (fieldRec D (n.element + s)).node = fs[s].node := by rw [hfr]
        have hed : D.desc g (fieldRec D (n.element + s)).node = some (ds[s]'(by omega)) := by
          rw [hsf]
          exact hdget s (by omega) (by omega)
        exact cont_turn_spine D st A s last n hA hrel hp hn hk hs hs2 hsp k9 (by omega) _ hpos.symm hc64 g _ hed _
          hrs
    · obtain ⟨fs, ds, hfs, hds, rfl⟩ := GindexNodes.desc_container_bounded D g _ n hn k9 hsp d hd
      by_cases hs : s = stepLength
      · subst hs; exact len_other D st _ A last n hp hnr hk hL (container_len _ _)
      by_cases hs2 : s = stepActiveFields
      · subst hs2
        exact act_other D st _ A last n hp hnr hk (fun hh => hsp hh.2) (container_active _ _)
      obtain ⟨hdl, hdget⟩ := option_mapM_spec _ _ ds hds
      have hfl := fieldsOf_length D n fs hfs
      obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, hc, _⟩ := hv
      rw [hn] at hn'; cases hn'
      have hfc := (hc k9).1
      have hleaf : gindexLeaf D st n s =
          if n.length ≤ s then .error Status.NO_SUCH_FIELD else .ok (s, (fieldRec D (n.element + s)).node, false) := by
        unfold gindexLeaf; rw [if_pos k9]
        by_cases hle : n.length ≤ s
        · simp [hle]
        · simp [hle, hsp]
      have hrs := container_pos (fieldNames n.length) ds s
      by_cases hle : n.length ≤ s
      · rw [dif_neg (by omega)] at hrs
        exact err_pos D st _ A s last n hp hnr hk hs hs2 (.noSuchField s) (by rw [hleaf, if_pos hle]; rfl) hrs
      rw [dif_pos (by omega)] at hrs
      rw [if_neg hle] at hleaf
      have hdep : treeDepth n.chunks = depthFor ds.length := by
        rw [node_container (hN _ (node_lt hn)) hn k9 hsp, ← depthFor_eq_treeDepth, hdl, hfl]
      have hsf : (fieldRec D (n.element + s)).node = fs[s].node := by
        rw [← fieldRec_eq (by omega), fieldsOf_get D n fs hfs s (by omega)]
      refine finish_pos D st _ A s last n hA hrel hp hnr hk hs hs2 hsp s _ false (ds[s]'(by omega)) hleaf ?_ ?_ ?_ ?_
      · rw [hdep]; have := le_pow_depth ds.length; omega
      · have := depth_le D st.node; rwa [hnr] at this
      · rw [toStep_pos s hs hs2, hrs, hL, hdep]; rfl
      · refine Or.inr ⟨rfl, g, ?_⟩
        rw [hsf]
        have := hdget s (by omega) (by omega)
        exact this
  · exfalso
    exact GindexNodes.desc_other D g _ n hn k1 k2 k3 k4 k5 k6 k7 k8 k9 d hd

end Ssz.Proofs.Reference.GindexRel
