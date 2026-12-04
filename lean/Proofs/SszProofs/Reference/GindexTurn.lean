import SszProofs.Reference.GindexKinds

/-!
`step_rel`: every loop turn of `Reference.gindexWalk` on a valid descriptor agrees
with EthLib's `Desc.resolveStep`.
-/
namespace Ssz.Proofs.Reference.GindexTurn

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.GindexArith Ssz.Proofs.Reference.GindexEth Ssz.Proofs.Reference.MerkleNodes
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.GindexStep
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleFixed Ssz.Proofs.Reference.GindexKinds

theorem desc_node (D : Descriptor) (g j : Nat) (ed : Desc) (hd : D.desc g j = some ed) :
    ∃ en, D.node? j = some en := by
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
    cases hj : D.node? j with
    | none => simp [Descriptor.desc, hj] at hd
    | some en => exact ⟨en, rfl⟩

theorem depth_le (D : Descriptor) (i : Nat) : treeDepth (nodeRec D i).chunks ≤ 64 :=
  treeDepth_le _ (by have := chunks_lt D i; omega)

/-- A leaf of a byte or bit kind: the same node, packed. -/
theorem leaf_packed (D : Descriptor) (st : GState) (n : TypeNode) (s q : Nat)
    (h9 : n.kind ≠ kindContainer) (hsp : n.chunks ≠ chunksSpine) (hq : (n.kind = kindByteVector ∨ n.kind = kindByteList) ∧ q = 32 ∨
      ¬(n.kind = kindByteVector ∨ n.kind = kindByteList) ∧ (n.kind = kindBitVector ∨ n.kind = kindBitList) ∧ q = 256) :
    gindexLeaf D st n s =
      if n.length ≤ s then .error Status.NO_SUCH_POSITION else .ok (s / q, st.node, true) := by
  unfold gindexLeaf
  rw [if_neg h9]
  by_cases hle : n.length ≤ s
  · rw [if_pos ⟨hsp, hle⟩, if_pos hle]
  · rw [if_neg (fun h => hle h.2), if_neg hle]
    rcases hq with ⟨hb, rfl⟩ | ⟨hb, hb', rfl⟩
    · rw [if_pos hb]
    · rw [if_neg hb, if_pos hb']

theorem leaf_seq (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat)
    (h9 : n.kind ≠ kindContainer) (hsp : n.chunks ≠ chunksSpine) (hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList))
    (hb' : ¬(n.kind = kindBitVector ∨ n.kind = kindBitList)) :
    gindexLeaf D st n s =
      if n.length ≤ s then .error Status.NO_SUCH_POSITION
      else .ok (s * (if (nodeRec D n.element).kind ≤ kindBoolean then (nodeRec D n.element).sszSize else 32) / 32
        % 2 ^ 64, n.element, false) := by
  unfold gindexLeaf
  rw [if_neg h9]
  by_cases hle : n.length ≤ s
  · rw [if_pos ⟨hsp, hle⟩, if_pos hle]
  · rw [if_neg (fun h => hle h.2), if_neg hle, if_neg hb, if_neg hb']

/-- A vector or list turn. -/
theorem seq_turn (D : Descriptor) (hN : AllValid D) (st : GState) (A s : Nat) (last : Bool) (n : TypeNode)
    (hA : 1 ≤ A) (hrel : Rel st.index st.over A) (hp : st.packed = false) (hn : D.node? st.node = some n)
    (hk : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields)
    (hsp : n.chunks ≠ chunksSpine) (k7 : n.kind = kindVector ∨ n.kind = kindList)
    (g : Nat) (ed : Desc) (hed : D.desc g n.element = some ed) (d : Desc)
    (hrs : d.resolveStep (.position s) =
      if n.length ≤ s then .error (.noSuchPosition s)
      else .ok (2 ^ (if isListKind n.kind then depthFor ((n.length * ed.itemLength + 31) / 32) + 1
        else depthFor ((n.length * ed.itemLength + 31) / 32)) + s * ed.itemLength / 32, some ed)) :
    StepRel D st d A s last := by
  have hnr := nodeRec_eq hn
  have hv := hN _ (node_lt hn)
  obtain ⟨en, hen⟩ := desc_node D g _ ed hed
  obtain ⟨hsz, hw1, hw32, hbas⟩ := elem_size D hN g _ en ed hen hed
  have h9 : n.kind ≠ kindContainer := by rcases k7 with k | k <;> rw [k] <;> decide
  have hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList) := by rcases k7 with k | k <;> rw [k] <;> decide
  have hb' : ¬(n.kind = kindBitVector ∨ n.kind = kindBitList) := by rcases k7 with k | k <;> rw [k] <;> decide
  have hleaf := leaf_seq D st n s h9 hsp hb hb'
  rw [nodeRec_eq hen, hsz] at hleaf
  by_cases hle : n.length ≤ s
  · rw [if_pos hle] at hrs
    exact err_pos D st d A s last n hp hnr hk hs hs2 (.noSuchPosition s) (by rw [hleaf, if_pos hle]; rfl) hrs
  rw [if_neg hle] at hrs hleaf
  have hlen : n.length < 2 ^ 64 := by have := len_lt D st.node; rwa [hnr] at this
  have hsw : s * ed.itemLength / 32 % 2 ^ 64 = s * ed.itemLength / 32 := by
    apply Nat.mod_eq_of_lt
    have := Nat.mul_le_mul_left s hw32
    omega
  rw [hsw] at hleaf
  obtain ⟨en', e, hen', he, hch'⟩ := node_seq hv hn k7
  have hch := hch' hsp
  rw [hen] at hen'; cases hen'
  have hchunks : n.chunks = (n.length * ed.itemLength + 31) / 32 := by
    rw [hch]
    by_cases hbk : Descriptor.isBasicKind en.kind = true
    · rw [if_pos hbk]
      have hcnt : D.nodesCount = (D.nodesCount - 1) + 1 := by have := node_lt hen; omega
      rw [hcnt] at he
      have := basic_ssz (hN _ (node_lt hen)) hen hbk _ e he
      rw [this, ← hsz]
      rw [hbas] at hbk
      simp only [decide_eq_true_eq] at hbk
      rw [if_pos hbk]
    · rw [if_neg hbk]
      rw [hbas] at hbk
      simp only [decide_eq_true_eq] at hbk
      rw [← hsz, if_neg hbk]
      omega
  have hdep : treeDepth n.chunks = depthFor ((n.length * ed.itemLength + 31) / 32) := by
    rw [hchunks, depthFor_eq_treeDepth]
  rw [← hdep] at hrs
  refine finish_pos D st d A s last n hA hrel hp hnr hk hs hs2 hsp _ n.element false ed hleaf ?_ ?_
    (by rw [toStep_pos s hs hs2]; exact hrs) (Or.inr ⟨rfl, g, hed⟩)
  · rw [hdep]; exact chunk_lt s n.length _ (by omega) hw1
  · have := depth_le D st.node; rwa [hnr] at this

/-- A byte or bit turn: `q` is 32 or 256 and `cnt` the chunk count. -/
theorem packed_turn (D : Descriptor) (st : GState) (A s : Nat) (last : Bool) (n : TypeNode)
    (hA : 1 ≤ A) (hrel : Rel st.index st.over A) (hp : st.packed = false) (hn : D.node? st.node = some n)
    (hk : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields)
    (hsp : n.chunks ≠ chunksSpine) (q : Nat) (hq0 : 0 < q) (h9 : n.kind ≠ kindContainer)
    (hq : (n.kind = kindByteVector ∨ n.kind = kindByteList) ∧ q = 32 ∨
      ¬(n.kind = kindByteVector ∨ n.kind = kindByteList) ∧ (n.kind = kindBitVector ∨ n.kind = kindBitList) ∧ q = 256)
    (hch : n.chunks = (n.length + (q - 1)) / q) (d child : Desc)
    (hc : child = .bool ∨ ∃ w, child = .uint w)
    (hrs : d.resolveStep (.position s) =
      if n.length ≤ s then .error (.noSuchPosition s)
      else .ok (2 ^ (if isListKind n.kind then depthFor ((n.length + (q - 1)) / q) + 1
        else depthFor ((n.length + (q - 1)) / q)) + s / q, some child)) :
    StepRel D st d A s last := by
  have hnr := nodeRec_eq hn
  have hleaf := leaf_packed D st n s q h9 hsp hq
  by_cases hle : n.length ≤ s
  · rw [if_pos hle] at hrs
    exact err_pos D st d A s last n hp hnr hk hs hs2 (.noSuchPosition s) (by rw [hleaf, if_pos hle]; rfl) hrs
  rw [if_neg hle] at hrs hleaf
  have hdep : treeDepth n.chunks = depthFor ((n.length + (q - 1)) / q) := by
    rw [hch, depthFor_eq_treeDepth]
  rw [← hdep] at hrs
  refine finish_pos D st d A s last n hA hrel hp hnr hk hs hs2 hsp _ st.node true child hleaf ?_ ?_
    (by rw [toStep_pos s hs hs2]; exact hrs) (Or.inl ⟨rfl, hc⟩)
  · rw [hdep]
    have := le_pow_depth ((n.length + (q - 1)) / q)
    have : s / q < (n.length + (q - 1)) / q := by
      rcases hq with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
    omega
  · have := depth_le D st.node; rwa [hnr] at this

/-! ## Progressive nodes: no position limit, the leaf goes on the spine -/

theorem leaf_packed_spine (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat)
    (h9 : n.kind ≠ kindContainer) (hsp : n.chunks = chunksSpine)
    (hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList)) (hb' : n.kind = kindBitVector ∨ n.kind = kindBitList) :
    gindexLeaf D st n s = .ok (s / 256, st.node, true) := by
  unfold gindexLeaf
  rw [if_neg h9, if_neg (fun h => h.1 hsp), if_neg hb, if_pos hb']

theorem leaf_seq_spine (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat)
    (h9 : n.kind ≠ kindContainer) (hsp : n.chunks = chunksSpine)
    (hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList))
    (hb' : ¬(n.kind = kindBitVector ∨ n.kind = kindBitList)) :
    gindexLeaf D st n s =
      .ok (s * (if (nodeRec D n.element).kind ≤ kindBoolean then (nodeRec D n.element).sszSize else 32) / 32
        % 2 ^ 64, n.element, false) := by
  unfold gindexLeaf
  rw [if_neg h9, if_neg (fun h => h.1 hsp), if_neg hb, if_neg hb']

theorem leaf_container_spine (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat)
    (h9 : n.kind = kindContainer) (hsp : n.chunks = chunksSpine) :
    gindexLeaf D st n s =
      if n.length ≤ s then .error Status.NO_SUCH_FIELD
      else .ok ((fieldRec D (n.element + s)).flags >>> fieldPositionShift, (fieldRec D (n.element + s)).node, false) := by
  unfold gindexLeaf
  rw [if_pos h9]
  by_cases hle : n.length ≤ s
  · rw [if_pos hle, if_pos hle]
  · rw [if_neg hle, if_neg hle]
    simp only [hsp, if_true]

/-- A progressive list turn: EthLib places chunk `s * w / 32` on the spine. -/
theorem seq_turn_spine (D : Descriptor) (hN : AllValid D) (st : GState) (A s : Nat) (last : Bool) (n : TypeNode)
    (hA : 1 ≤ A) (hrel : Rel st.index st.over A) (hp : st.packed = false) (hn : D.node? st.node = some n)
    (hk : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields) (hs64 : s < 2 ^ 64)
    (hsp : n.chunks = chunksSpine) (k8 : n.kind = kindList)
    (g : Nat) (ed : Desc) (hed : D.desc g n.element = some ed) (d : Desc)
    (hrs : d.resolveStep (.position s) = .ok (progressiveChunkGindex (s * ed.itemLength / 32), some ed)) :
    StepRel D st d A s last := by
  have hnr := nodeRec_eq hn
  obtain ⟨en, hen⟩ := desc_node D g _ ed hed
  obtain ⟨hsz, hw1, hw32, hbas⟩ := elem_size D hN g _ en ed hen hed
  have h9 : n.kind ≠ kindContainer := by rw [k8]; decide
  have hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList) := by rw [k8]; decide
  have hb' : ¬(n.kind = kindBitVector ∨ n.kind = kindBitList) := by rw [k8]; decide
  have hleaf := leaf_seq_spine D st n s h9 hsp hb hb'
  rw [nodeRec_eq hen, hsz] at hleaf
  have hc : s * ed.itemLength / 32 < 2 ^ 64 := by
    have := Nat.mul_le_mul_left s hw32
    omega
  rw [Nat.mod_eq_of_lt hc] at hleaf
  exact finish_spine D st d A s last n hA hrel hp hnr hk hs hs2 hsp _ n.element false ed hleaf hc
    (by rw [toStep_pos s hs hs2]; exact hrs) (Or.inr ⟨rfl, g, hed⟩)

/-- A progressive bit list turn: EthLib places chunk `s / 256` on the spine. -/
theorem bits_turn_spine (D : Descriptor) (st : GState) (A s : Nat) (last : Bool) (n : TypeNode)
    (hA : 1 ≤ A) (hrel : Rel st.index st.over A) (hp : st.packed = false) (hn : D.node? st.node = some n)
    (hk : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields) (hs64 : s < 2 ^ 64)
    (hsp : n.chunks = chunksSpine) (k6 : n.kind = kindBitList) (d : Desc)
    (hrs : d.resolveStep (.position s) = .ok (progressiveChunkGindex (s / 256), some .bool)) :
    StepRel D st d A s last := by
  have hnr := nodeRec_eq hn
  have h9 : n.kind ≠ kindContainer := by rw [k6]; decide
  have hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList) := by rw [k6]; decide
  have hb' : n.kind = kindBitVector ∨ n.kind = kindBitList := Or.inr k6
  have hleaf := leaf_packed_spine D st n s h9 hsp hb hb'
  exact finish_spine D st d A s last n hA hrel hp hnr hk hs hs2 hsp _ st.node true .bool hleaf (by omega)
    (by rw [toStep_pos s hs hs2]; exact hrs) (Or.inl ⟨rfl, Or.inl rfl⟩)


/-- A progressive container turn: the field at layout position `c` goes on the spine. -/
theorem cont_turn_spine (D : Descriptor) (st : GState) (A s : Nat) (last : Bool) (n : TypeNode)
    (hA : 1 ≤ A) (hrel : Rel st.index st.over A) (hp : st.packed = false) (hn : D.node? st.node = some n)
    (hk : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields)
    (hsp : n.chunks = chunksSpine) (k9 : n.kind = kindContainer) (hle : s < n.length)
    (c : Nat) (hc : (fieldRec D (n.element + s)).flags >>> fieldPositionShift = c) (hc64 : c < 2 ^ 64)
    (g : Nat) (ed : Desc) (hed : D.desc g (fieldRec D (n.element + s)).node = some ed) (d : Desc)
    (hrs : d.resolveStep (.position s) = .ok (progressiveChunkGindex c, some ed)) :
    StepRel D st d A s last := by
  have hnr := nodeRec_eq hn
  have hleaf := leaf_container_spine D st n s k9 hsp
  rw [if_neg (by omega), hc] at hleaf
  exact finish_spine D st d A s last n hA hrel hp hnr hk hs hs2 hsp c _ false ed hleaf hc64
    (by rw [toStep_pos s hs hs2]; exact hrs) (Or.inr ⟨rfl, g, hed⟩)

end Ssz.Proofs.Reference.GindexTurn
