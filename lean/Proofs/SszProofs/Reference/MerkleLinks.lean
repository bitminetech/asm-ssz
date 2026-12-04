import SszProofs.Reference.MerkleComposes

/-!
Composition links for the ISA proofs of the merkleization functions.

- `hashTreeRoot_composes`: `ssz_hash_tree_root`'s adapter result is `ssz_level_root`
  on the level `ssz_value_level` writes.
- `slotValid_root`: the caller's value is a valid slot of the root node, as the
  entry of `ssz_value_level` and `ssz_level_root` asks.
- `levelRoot_contract`: on every level the L0 entries accept, `ssz_level_root`'s
  reference with the contract fuel is the data root of the level (`dataRoot`: the
  subtree `ssz_subtree_root` computes, or the progressive spine `ssz_progressive_root`
  computes when the depth is `depthSpine`) with the length or the active fields word
  mixed in by `ssz_hash_pair`, with the same fuel. Every L0 contract states its result
  with the one fuel `valueFuel`; this theorem removes the step of fuel that
  `levelRoot_succ` shows. `levelRoot_contract_of_ne_spine` is the bounded form.
-/
namespace Ssz.Proofs.Reference.MerkleLinks

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleLevels
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleSeq

theorem subtreeWith_congr (leaf leaf' : Nat → ByteArray) (count : Nat)
    (h : ∀ k, k < count → leaf k = leaf' k) : ∀ d lo, subtreeWith leaf count lo d = subtreeWith leaf' count lo d
  | 0, lo => by
    unfold subtreeWith
    by_cases hc : count ≤ lo
    · simp [hc]
    · simp [hc, h lo (by omega)]
  | d + 1, lo => by
    unfold subtreeWith
    rw [subtreeWith_congr leaf leaf' count h d lo, subtreeWith_congr leaf leaf' count h d (lo + 2 ^ d)]

theorem spineWith_congr (leaf leaf' : Nat → ByteArray) (count : Nat)
    (h : ∀ k, k < count → leaf k = leaf' k) :
    ∀ n lo d, count - lo ≤ n → spineWith leaf count lo d = spineWith leaf' count lo d := by
  intro n
  induction n with
  | zero =>
    intro lo d hn
    rw [spineWith_of_le leaf d (by omega), spineWith_of_le leaf' d (by omega)]
  | succ n ih =>
    intro lo d hn
    by_cases hc : count ≤ lo
    · rw [spineWith_of_le leaf d hc, spineWith_of_le leaf' d hc]
    · rw [spineWith_of_lt leaf d (by omega), spineWith_of_lt leaf' d (by omega),
        subtreeWith_congr leaf leaf' count h d lo,
        ih (lo + 2 ^ d) (d + 2) (by have := Nat.two_pow_pos d; omega)]

/-- The data root of a level depends only on its leaves. -/
theorem dataRoot_congr (D : Descriptor) (m : Memory) (f f' : Nat) (L : Level)
    (h : ∀ k, k < L.count → leafRoot D m f L k = leafRoot D m f' L k) :
    dataRoot D m f L = dataRoot D m f' L := by
  unfold dataRoot
  by_cases hd : L.depth = depthSpine
  · rw [if_pos hd, if_pos hd]
    exact spineWith_congr _ _ _ h L.count 0 0 (by omega)
  · rw [if_neg hd, if_neg hd]
    exact subtreeWith_congr _ _ _ h _ _

/-- On a level that corresponds to a value, the leaves do not depend on the fuel. -/
theorem corr_leaf_stable (D : Descriptor) (m : Memory) :
    ∀ (L : Level) (d : Desc) (v : Value), Corr D m L d v →
      ∀ f f', d.nesting ≤ f + 1 → d.nesting ≤ f' + 1 →
        ∀ k, k < L.count → leafRoot D m f L k = leafRoot D m f' L k := by
  intro L d v h
  induction h with
  | packed d v depth a len mixin length cap mix hl room hdepth hcap hmix =>
    intro f f' _ _ k _
    rw [leafRoot_eq, leafRoot_eq]
    simp [packedLevel]
  | packedSpine d v depth a len mixin length mix hl hdepth hmix =>
    intro f f' _ _ k _
    rw [leafRoot_eq, leafRoot_eq]
    simp [packedLevel]
  | nested L d v pairs cap mix hl hmode hmode2 hcount hdepth hcap room hmix hnest hchild ih =>
    intro f f' hf hf' k hk
    have hk' : k < pairs.length := by omega
    have hn := hnest k hk'
    have hp := nesting_pos pairs[k].1
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
    rw [leafRoot_eq, leafRoot_eq, if_neg hmode, if_neg hmode, childGap_of_ne D L k hmode2,
      levelRoot_succ, levelRoot_succ,
      dataRoot_congr D m g g' _ (ih k hk' g g' (by omega) (by omega))]
  | nestedSpine L d v pairs mix hl hmode hmode2 hcount hdepth hmix hnest hchild ih =>
    intro f f' hf hf' k hk
    have hk' : k < pairs.length := by omega
    have hn := hnest k hk'
    have hp := nesting_pos pairs[k].1
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
    rw [leafRoot_eq, leafRoot_eq, if_neg hmode, if_neg hmode, childGap_of_ne D L k hmode2,
      levelRoot_succ, levelRoot_succ,
      dataRoot_congr D m g g' _ (ih k hk' g g' (by omega) (by omega))]
  | positions L d v slots w hl hmode hcount hdepth hmix hnest hgap hfield hchild ih =>
    intro f f' hf hf' k hk
    have hk' : k < slots.length := by omega
    have hnp : L.mode ≠ modePacked := by rw [hmode]; decide
    cases hs : slots[k] with
    | none =>
      rw [leafRoot_of_gap D m f L k hnp (hgap k hk' hs), leafRoot_of_gap D m f' L k hnp (hgap k hk' hs)]
    | some p =>
      have hn := hnest k hk' p hs
      have hp := nesting_pos p.1
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
      rw [leafRoot_of_not_gap D m (g + 1) L k hnp (hfield k hk' p hs),
        leafRoot_of_not_gap D m (g' + 1) L k hnp (hfield k hk' p hs), levelRoot_succ, levelRoot_succ,
        dataRoot_congr D m g g' _ (ih k hk' p hs g g' (by omega) (by omega))]

/-- On a level that corresponds to a value, `ssz_subtree_root` does not depend on the fuel. -/
theorem corr_subtree_stable (D : Descriptor) (m : Memory) (L : Level) (d : Desc) (v : Value)
    (h : Corr D m L d v) (f f' : Nat) (hf : d.nesting ≤ f + 1) (hf' : d.nesting ≤ f' + 1) (lo dd : Nat) :
    subtreeRoot D m f L lo dd = subtreeRoot D m f' L lo dd :=
  subtreeWith_congr _ _ _ (corr_leaf_stable D m L d v h f f' hf hf') dd lo

/-! ## Every node of a valid descriptor has an EthLib type -/

theorem option_mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, ∃ y, f x = some y) → ∃ ys, l.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := option_mapM_some f l (fun x' hx' => h x' (by simp [hx']))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys, bind, pure]⟩

theorem node_some (D : Descriptor) (i : Nat) (hi : i < D.nodesCount) : ∃ n, D.node? i = some n := by
  unfold Descriptor.node?; simp [hi]

theorem desc_exists (D : Descriptor) (hN : AllValid D) :
    ∀ N i, D.nodesCount ≤ N + i → i < D.nodesCount → ∃ d, D.desc (N + 1) i = some d := by
  intro N
  induction N with
  | zero => intro i h hi; omega
  | succ N ih =>
    intro i h hi
    obtain ⟨n, hn⟩ := node_some D i hi
    have hv := hN i hi
    obtain ⟨n', info, hn', hinfo, _, _, _, _, _, _, hord, hcont, _⟩ := hv
    rw [hn] at hn'; cases hn'
    rw [desc_succ D (N + 1) i n hn]
    by_cases k1 : n.kind = kindUint
    · rw [if_pos k1]; exact ⟨_, rfl⟩
    rw [if_neg k1]
    by_cases k2 : n.kind = kindBoolean
    · rw [if_pos k2]; exact ⟨_, rfl⟩
    rw [if_neg k2]
    by_cases k3 : n.kind = kindByteVector
    · rw [if_pos k3]; exact ⟨_, rfl⟩
    rw [if_neg k3]
    by_cases k4 : n.kind = kindByteList
    · rw [if_pos k4]; exact ⟨_, rfl⟩
    rw [if_neg k4]
    by_cases k5 : n.kind = kindBitVector
    · rw [if_pos k5]; exact ⟨_, rfl⟩
    rw [if_neg k5]
    by_cases k6 : n.kind = kindBitList
    · rw [if_pos k6]; exact ⟨_, rfl⟩
    rw [if_neg k6]
    by_cases k7 : n.kind = kindVector
    · rw [if_pos k7]
      obtain ⟨h1, h2⟩ := hord (Or.inl k7)
      obtain ⟨ed, hed⟩ := ih n.element (by omega) h2
      exact ⟨_, by rw [hed]; rfl⟩
    rw [if_neg k7]
    by_cases k8 : n.kind = kindList
    · rw [if_pos k8]
      obtain ⟨h1, h2⟩ := hord (Or.inr k8)
      obtain ⟨ed, hed⟩ := ih n.element (by omega) h2
      exact ⟨_, by rw [hed]; rfl⟩
    rw [if_neg k8]
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9]
      obtain ⟨_, fs, hfs, hfo, _⟩ := hcont k9
      obtain ⟨ds, hds⟩ := option_mapM_some (fun f => D.desc (N + 1) f.node) fs (fun f hf => by
        obtain ⟨h1, h2⟩ := hfo f hf
        exact ih f.node (by omega) h2)
      exact ⟨_, by rw [hfs, Option.bind_some, hds]; rfl⟩
    · rw [if_neg k9]
      rw [Descriptor.fuel, info_succ D _ i n hn, if_neg k2, if_neg k1, if_neg k3, if_neg k4, if_neg k5,
        if_neg k6, if_neg (by omega), if_neg k9] at hinfo
      cases hinfo

/-! ## Walk fields -/

/-- The walk fields of a level as `ssz_value_level` writes it. -/
def WalkZero (L : Level) : Prop := L.walkI = 0 ∧ (L.mode = modeVariable → L.walkV = L.b)

theorem packed_wz (depth a len mixin length : Nat) : WalkZero (packedLevel depth a len mixin length) :=
  ⟨rfl, fun h => by simp [packedLevel, modePacked, modeVariable] at h⟩

theorem elements_wz (D : Descriptor) (depth e start count mixin length : Nat) :
    WalkZero (elementsLevel D depth e start count mixin length) := by
  unfold elementsLevel
  dsimp only
  split
  · exact packed_wz _ _ _ _ _
  split
  · exact ⟨rfl, fun h => by simp [modeFixed, modeVariable] at h⟩
  · exact ⟨rfl, fun _ => rfl⟩

theorem fields_wz (D : Descriptor) (depth i start : Nat) : WalkZero (fieldsLevel D depth i start) := by
  unfold fieldsLevel
  dsimp only
  split
  · exact ⟨rfl, fun h => by simp [modePositions, modeVariable] at h⟩
  · exact ⟨rfl, fun h => by simp [modeFields, modeVariable] at h⟩

theorem part_wz (D : Descriptor) (depth i part count : Nat) : WalkZero (partLevel D depth i part count) := by
  unfold partLevel
  dsimp only
  split; · exact fields_wz _ _ _ _
  split; · exact packed_wz _ _ _ _ _
  split; · exact packed_wz _ _ _ _ _
  split
  · exact elements_wz _ _ _ _ _ _ _
  · exact elements_wz _ _ _ _ _ _ _

theorem value_wz (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : WalkZero (valueLevel D m i s) := by
  unfold valueLevel
  dsimp only
  split
  · split
    · exact fields_wz _ _ _ _
    · exact part_wz _ _ _ _ _
  split
  · split; · exact fields_wz _ _ _ _
    split
    · exact elements_wz _ _ _ _ _ _ _
    · exact packed_wz _ _ _ _ _
  · exact part_wz _ _ _ _ _

theorem childLevel_var (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modeVariable)
    (hw : L.walkI ≤ k → L.walkV = walkFrom m L.walkI L.b) :
    (childLevel D m L k).1 =
      valueLevel D m (D.nodeIndex L.a) ⟨walkFrom m k L.b, walkFrom m k L.b, formNested⟩ := by
  unfold childLevel
  rw [if_neg (by rw [hm]; decide), if_pos hm]
  by_cases h : L.walkI ≤ k
  · simp only [h, if_true]
    rw [hw h, ← walkFrom_add, Nat.add_sub_cancel' h]
  · simp only [h, if_false, Nat.sub_zero]

/-- A level whose walk fields `ssz_child_level` moved describes the same value. -/
theorem corr_walk (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (L : Level) (d : Desc) (v : Value)
    (hw : Contract.L0.WalkOf m (valueLevel D m i s) L) (h : Corr D m (valueLevel D m i s) d v) :
    Corr D m L d v := by
  rcases hw with rfl | ⟨hm, k, hk, rfl⟩
  · exact h
  · obtain ⟨hw0, hwv⟩ := value_wz D m i s
    generalize hW : valueLevel D m i s = W at h hm hk hw0 hwv
    cases h with
    | packed d v depth a len mixin length cap mix hl room hdepth hcap hmix =>
      exact absurd hm (by simp [packedLevel, modePacked, modeVariable])
    | packedSpine d v depth a len mixin length mix hl hdepth hmix =>
      exact absurd hm (by simp [packedLevel, modePacked, modeVariable])
    | nested _ d v pairs cap mix hl hmode hmode2 hcount hdepth hcap room hmix hnest hchild =>
      refine Corr.nested ({ W with walkI := k, walkV := walkFrom m k W.b }) d v pairs cap mix hl hmode hmode2
        hcount hdepth hcap room (by exact hmix) hnest ?_
      intro k' hk'
      have := hchild k' hk'
      rw [childLevel_var D m _ k' hm (fun _ => by rw [hwv hm, hw0]; rfl)] at this
      rw [childLevel_var D m ({ W with walkI := k, walkV := walkFrom m k W.b }) k' hm (fun _ => rfl)]
      exact this
    | nestedSpine _ d v pairs mix hl hmode hmode2 hcount hdepth hmix hnest hchild =>
      refine Corr.nestedSpine ({ W with walkI := k, walkV := walkFrom m k W.b }) d v pairs mix hl hmode hmode2
        hcount hdepth (by exact hmix) hnest ?_
      intro k' hk'
      have := hchild k' hk'
      rw [childLevel_var D m _ k' hm (fun _ => by rw [hwv hm, hw0]; rfl)] at this
      rw [childLevel_var D m ({ W with walkI := k, walkV := walkFrom m k W.b }) k' hm (fun _ => rfl)]
      exact this
    | positions _ d v slots w hl hmode hcount hdepth hmix hnest hgap hfield hchild =>
      exact absurd hm (by rw [hmode]; decide)

/-! ## Levels the L0 entries accept -/

/-- Every level that the L0 merkleization entries accept (`LevelOf`) describes an
EthLib value of the node's type, of nesting at most `nodesCount + 1`. -/
theorem corr_of_levelOf (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (hv : DescriptorValid m d)
    (hL : Contract.L0.LevelOf (descriptorAt m d) m i s L) :
    ∃ dd v, Corr (descriptorAt m d) m L dd v ∧ dd.nesting ≤ (descriptorAt m d).nodesCount + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨⟨hi, hsome, _, _⟩, hw⟩ := hL
  generalize hD : descriptorAt m d = D at hN hi hsome hw ⊢
  obtain ⟨dd, hdd⟩ := desc_exists D hN (D.nodesCount - i) i (by omega) hi
  have hnest := MerkleComposes.desc_nesting D _ i dd hdd
  refine ⟨dd, ?_⟩
  have hall := MerkleVar.all_ok D m hN (valueFuel D)
  obtain ⟨v, hval⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨v, ?_, by omega⟩
  apply corr_walk D m i s L dd v hw
  obtain ⟨n, hn⟩ := node_some D i hi
  unfold Contract.L0.slotValue at hval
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

/-- `ssz_level_root` with the contract fuel is the data root of the level (the subtree of
`ssz_subtree_root`, or the spine of `ssz_progressive_root` at depth `depthSpine`) with the
length or the active fields word mixed in by `ssz_hash_pair`, on every level the L0 entries
accept. -/
theorem levelRoot_contract (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (hv : DescriptorValid m d)
    (hL : Contract.L0.LevelOf (descriptorAt m d) m i s L) :
    levelRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L =
      if L.mixin = 1 then
        hashPair (dataRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L) (lengthWord L.length)
      else if L.mixin = 2 then
        hashPair (dataRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L)
          (activeWordOf ((descriptorAt m d).positionsOf
            (((descriptorAt m d).node? ((descriptorAt m d).nodeIndex L.a)).getD default)))
      else dataRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L := by
  obtain ⟨dd, v, hc, hn⟩ := corr_of_levelOf m d i s L hv hL
  generalize hD : descriptorAt m d = D at hc hn ⊢
  have hvf : valueFuel D = (4 * D.nodesCount + 7) + 1 := by unfold valueFuel; omega
  have hst := dataRoot_congr D m (4 * D.nodesCount + 7) (valueFuel D) L
    (fun k hk => corr_leaf_stable D m L dd v hc (4 * D.nodesCount + 7) (valueFuel D) (by omega) (by omega) k hk)
  rw [hvf, levelRoot_succ, ← hvf, hst]

/-- The bounded form of `levelRoot_contract`: a level below `depthSpine` that mixes in
nothing or its length. -/
theorem levelRoot_contract_of_ne_spine (m : Memory) (d i : Nat) (s : SlotRef) (L : Level)
    (hv : DescriptorValid m d) (hL : Contract.L0.LevelOf (descriptorAt m d) m i s L)
    (hd : L.depth ≠ depthSpine) (h2 : L.mixin ≠ 2) :
    levelRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L =
      if L.mixin = 1 then
        hashPair (subtreeRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L 0 L.depth) (lengthWord L.length)
      else subtreeRoot (descriptorAt m d) m (valueFuel (descriptorAt m d)) L 0 L.depth := by
  rw [levelRoot_contract m d i s L hv hL, dataRoot_of_ne_spine _ _ _ _ hd]
  by_cases h1 : L.mixin = 1
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, if_neg h2]

/-! ## The caller's value -/

/-- The slot of the caller's value: in-place storage for a fixed-size type, else a
value with its size header (`SSZ_FORM_TOP`). -/
def topSlot (m : Memory) (d v : Nat) : SlotRef :=
  let D := descriptorAt m d
  ⟨v, v, if ((D.node? D.root).getD default).sszSize ≠ 0 then formPlace else formTop⟩

/-- The caller's valid value is a valid slot of the root node. -/
theorem slotValid_root (m : Memory) (d v : Nat) (value : Value) (hv : DescriptorValid m d)
    (hval : ValueValid m d v value) :
    Contract.L0.SlotValid (descriptorAt m d) m (descriptorAt m d).root (topSlot m d v) := by
  obtain ⟨_, _, _, _, _, _, _, hroot, _, _⟩ := hv
  obtain ⟨h8, hfits, hread⟩ := hval
  unfold topSlot
  generalize hD : descriptorAt m d = D at hroot hfits hread ⊢
  obtain ⟨n, hn⟩ := node_some D D.root hroot
  unfold readTop at hread
  unfold topExtent at hfits
  rw [hn] at hread hfits
  dsimp only at hread hfits
  refine ⟨hroot, ?_, ?_, ?_⟩
  · unfold Contract.L0.slotValue
    rw [hn]
    dsimp only
    by_cases hs : n.sszSize ≠ 0
    · rw [if_pos hs] at hread; simp [hs, hread, formPlace, hn]
    · rw [if_neg hs] at hread
      split at hread
      · rename_i hle
        simp [show n.sszSize = 0 by omega, hle, hread, formTop, formPlace, formNested, hn]
      · cases hread
  · unfold Contract.L0.SlotAligned
    simp only [hn, Option.getD_some]
    by_cases hs : n.sszSize ≠ 0
    · simp [hs]
    · simp only [hs, if_false, show formTop ≠ formPlace by decide, false_and]
      exact ⟨h8, h8, fun h => absurd h (by decide)⟩
  · unfold Contract.L0.SlotFits
    simp only [hn, Option.getD_some]
    by_cases hs : n.sszSize ≠ 0
    · rw [if_pos hs] at hfits
      simpa [hs] using (And.intro (Nat.le_of_lt hfits) hfits : Fits v n.memSize ∧ v + n.memSize < 2 ^ 64)
    · rw [if_neg hs] at hfits
      simpa [hs, formTop, formPlace] using
        (And.intro (Nat.le_of_lt hfits) hfits : Fits v (u64At m v) ∧ v + u64At m v < 2 ^ 64)

/-- `ssz_hash_tree_root`'s adapter result is `ssz_level_root` with the contract fuel on
the level `ssz_value_level` writes for the caller's value. -/
theorem hashTreeRoot_composes (m : Memory) (d v : Nat) (desc : Desc) (value : Value) (hv : DescriptorValid m d)
    (hval : ValueValid m d v value) (hdesc : (descriptorAt m d).rootDesc = some desc) :
    Ssz.Reference.hashTreeRoot desc value =
      .ok (levelRoot (descriptorAt m d) m (valueFuel (descriptorAt m d))
        (valueLevel (descriptorAt m d) m (descriptorAt m d).root (topSlot m d v))) := by
  unfold Ssz.Reference.hashTreeRoot
  rw [MerkleComposes.merkleComposes m d v desc value hv hval hdesc]
  rfl

end Ssz.Proofs.Reference.MerkleLinks
