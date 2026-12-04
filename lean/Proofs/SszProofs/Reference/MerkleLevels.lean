import SszProofs.Reference.MerklePacked

/-!
The nested modes of `MerkleComposes`: a level whose leaves are roots of child
levels against EthLib's nested layout, the child levels of the fixed, variable
and fields modes, and the layouts of sequences.
-/
namespace Ssz.Proofs.Reference.MerkleSeqAux

open EthLib.Serialization.Ssz

theorem nesting_pos (d : Desc) : 1 ≤ d.nesting := by
  cases d <;> simp [Desc.nesting]

end Ssz.Proofs.Reference.MerkleSeqAux

namespace Ssz.Proofs.Reference.MerkleLevels

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase

/-- A nested level whose leaves are the roots of EthLib's nested values. -/
theorem root_nested (D : Descriptor) (m : Memory) (f b : Nat) (d : Desc) (v : Value) (L : Level)
    (pairs : List (Desc × Value)) (cap : Nat) (mix : Option ByteArray)
    (hl : merkleLayout d v = .ok ⟨.nested (pairs.map some), some cap, mix⟩)
    (hmode : L.mode ≠ modePacked) (hmode2 : L.mode ≠ modePositions)
    (hcount : L.count = pairs.length) (hdepth : L.depth = depthFor cap)
    (hcap : cap ≤ 2 ^ 63) (room : pairs.length ≤ cap) (hmix : MixOk L mix)
    (hroot : ∀ k (h : k < pairs.length),
      hashTreeRootAt b pairs[k].1 pairs[k].2 = .ok (levelRoot D m f (childLevel D m L k).1)) :
    hashTreeRootAt (b + 1) d v = .ok (levelRoot D m (f + 1) L) := by
  let roots := (List.range pairs.length).map fun k => levelRoot D m f (childLevel D m L k).1
  have hlen : roots.length = pairs.length := by simp [roots]
  have hc := layoutChunksAt_nested b pairs (some cap) mix roots hlen (fun k h₁ h₂ => by
    rw [hroot k h₁]; simp [roots])
  rw [hashTreeRootAt_succ b d v _ cap mix _ hl hc (by simpa [hlen] using room)]
  congr 1
  symm
  apply levelRoot_bounded D m f L roots.toArray cap mix (by simp [hlen, hcount]) hdepth hcap _ hmix
  intro k hk
  rw [leafRoot_eq, if_neg hmode, childGap_of_ne D L k hmode2]
  simp [roots]

/-- A nested level on the progressive spine. -/
theorem root_nested_spine (D : Descriptor) (m : Memory) (f b : Nat) (d : Desc) (v : Value) (L : Level)
    (pairs : List (Desc × Value)) (mix : Option ByteArray)
    (hl : merkleLayout d v = .ok ⟨.nested (pairs.map some), none, mix⟩)
    (hmode : L.mode ≠ modePacked) (hmode2 : L.mode ≠ modePositions)
    (hcount : L.count = pairs.length) (hdepth : L.depth = depthSpine) (hmix : MixOk L mix)
    (hroot : ∀ k (h : k < pairs.length),
      hashTreeRootAt b pairs[k].1 pairs[k].2 = .ok (levelRoot D m f (childLevel D m L k).1)) :
    hashTreeRootAt (b + 1) d v = .ok (levelRoot D m (f + 1) L) := by
  let roots := (List.range pairs.length).map fun k => levelRoot D m f (childLevel D m L k).1
  have hlen : roots.length = pairs.length := by simp [roots]
  have hc := layoutChunksAt_nested b pairs none mix roots hlen (fun k h₁ h₂ => by
    rw [hroot k h₁]; simp [roots])
  rw [hashTreeRootAt_succ_spine b d v _ mix _ hl hc]
  congr 1
  symm
  apply levelRoot_spine D m f L roots.toArray mix (by simp [hlen, hcount]) hdepth _ hmix
  intro k hk
  rw [leafRoot_eq, if_neg hmode, childGap_of_ne D L k hmode2]
  simp [roots]

/-- A POSITIONS level: a gap is the zero chunk, a field is the root of its child level. -/
theorem root_positions (D : Descriptor) (m : Memory) (f b : Nat) (d : Desc) (v : Value) (L : Level)
    (slots : List (Option (Desc × Value))) (w : ByteArray)
    (hl : merkleLayout d v = .ok ⟨.nested slots, none, some w⟩)
    (hmode : L.mode = modePositions) (hcount : L.count = slots.length) (hdepth : L.depth = depthSpine)
    (hmix : L.mixin = 2 ∧
      w = activeWordOf (D.positionsOf ((D.node? (D.nodeIndex L.a)).getD default)))
    (hgap : ∀ k (h : k < slots.length), slots[k] = none → childGap D L k = true)
    (hfield : ∀ k (h : k < slots.length) p, slots[k] = some p → childGap D L k = false)
    (hroot : ∀ k (h : k < slots.length) p, slots[k] = some p →
      hashTreeRootAt b p.1 p.2 = .ok (levelRoot D m f (childLevel D m L k).1)) :
    hashTreeRootAt (b + 1) d v = .ok (levelRoot D m (f + 1) L) := by
  have hnp : L.mode ≠ modePacked := by rw [hmode]; decide
  let roots := (List.range slots.length).map fun k => leafRoot D m f L k
  have hlen : roots.length = slots.length := by simp [roots]
  have hc := layoutChunksAt_slots b slots none (some w) roots hlen
    (fun k h₁ h₂ hk => by
      simp only [roots, List.getElem_map, List.getElem_range]
      rw [leafRoot_of_gap D m f L k hnp (hgap k h₁ hk)]
      rfl)
    (fun k h₁ h₂ p hk => by
      simp only [roots, List.getElem_map, List.getElem_range]
      rw [leafRoot_of_not_gap D m f L k hnp (hfield k h₁ p hk)]
      exact hroot k h₁ p hk)
  rw [hashTreeRootAt_succ_spine b d v _ (some w) _ hl hc]
  congr 1
  symm
  exact levelRoot_positions D m f L roots.toArray w (by simp [hlen, hcount]) hdepth
    (fun k hk => by simp [roots]) hmix

theorem nodeIndex_nodeAddr (D : Descriptor) (e : Nat) : D.nodeIndex (D.nodeAddr e) = e := by
  unfold Descriptor.nodeIndex Descriptor.nodeAddr nodeStride
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

theorem childLevel_fixed (D : Descriptor) (m : Memory) (L : Level) (e k : Nat) (hm : L.mode = modeFixed)
    (ha : L.a = D.nodeAddr e) :
    (childLevel D m L k).1 = valueLevel D m e ⟨L.b + k * L.c, L.b + k * L.c, formPlace⟩ := by
  unfold childLevel
  rw [if_pos hm, ha, nodeIndex_nodeAddr]

theorem walkFrom_add (m : Memory) : ∀ (a k : Nat) (v : Nat), walkFrom m (a + k) v = walkFrom m k (walkFrom m a v)
  | 0, k, v => by simp [walkFrom]
  | a + 1, k, v => by
    rw [show a + 1 + k = (a + k) + 1 by omega]
    simp only [walkFrom]
    exact walkFrom_add m a k (v + u64At m v)

theorem childLevel_variable (D : Descriptor) (m : Memory) (L : Level) (e k : Nat) (hm : L.mode = modeVariable)
    (ha : L.a = D.nodeAddr e) (hw : L.walkI ≤ k → L.walkV = walkFrom m L.walkI L.b) :
    (childLevel D m L k).1 =
      valueLevel D m e ⟨walkFrom m k L.b, walkFrom m k L.b, formNested⟩ := by
  unfold childLevel
  rw [if_neg (by rw [hm]; decide), if_pos hm, ha, nodeIndex_nodeAddr]
  by_cases h : L.walkI ≤ k
  · simp only [h, if_true]
    rw [hw h, ← walkFrom_add, Nat.add_sub_cancel' h]
  · simp only [h, if_false, Nat.sub_zero]

theorem childLevel_fields (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modeFields) :
    (childLevel D m L k).1 =
      let n := (D.node? (D.nodeIndex L.a)).getD default
      let f := (D.field? (n.element + k)).getD default
      valueLevel D m f.node ⟨L.b + f.memOffset, L.b, formPlace⟩ := by
  unfold childLevel
  rw [if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide)]

/-! ## Sequences -/

theorem layout_vector (ed : Desc) (N : Nat) (vs : List Value) (h : vs.length = N) :
    merkleLayout (.vector ed N) (.seq vs) = sequenceLayout ed vs (some N) := by
  simp [merkleLayout, h, bind, Except.bind]
  rfl

theorem layout_list (ed : Desc) (N : Nat) (vs : List Value) (h : vs.length ≤ N) :
    merkleLayout (.list ed N) (.seq vs) = sequenceLayout ed vs (some N) (some (lengthWord vs.length)) := by
  simp [merkleLayout, Nat.not_lt.mpr h, bind, Except.bind]
  rfl

theorem sequenceLayout_nested (ed : Desc) (vs : List Value) (N : Nat) (mix : Option ByteArray)
    (hb : ed.isBasic = false) :
    sequenceLayout ed vs (some N) mix = .ok ⟨.nested ((vs.map fun v => (ed, v)).map some), some N, mix⟩ := by
  simp [sequenceLayout, hb, MerkleLayout.nesting, pure, Except.pure, List.map_map]
  rfl

theorem sequenceLayout_nested_none (ed : Desc) (vs : List Value) (mix : Option ByteArray)
    (hb : ed.isBasic = false) :
    sequenceLayout ed vs none mix = .ok ⟨.nested ((vs.map fun v => (ed, v)).map some), none, mix⟩ := by
  simp [sequenceLayout, hb, MerkleLayout.nesting, pure, Except.pure, List.map_map]
  rfl

theorem layout_progressiveList (ed : Desc) (vs : List Value) :
    merkleLayout (.progressiveList ed none) (.seq vs) =
      sequenceLayout ed vs none (some (lengthWord vs.length)) := by
  simp [merkleLayout, boundCheck, bind, Except.bind]

theorem serializeEachFrom_ok (e : Desc) :
    ∀ (vs : List Value) (parts done : List ByteArray), parts.length = vs.length →
      (∀ k (h₁ : k < vs.length) (h₂ : k < parts.length), EthLib.Serialization.Ssz.serialize e vs[k] = .ok parts[k]) →
      serializeEachFrom e vs done = .ok (done.reverse ++ parts)
  | [], parts, done, hl, _ => by
    cases parts with
    | nil => simp [serializeEachFrom]
    | cons _ _ => simp at hl
  | v :: vs, parts, done, hl, hk => by
    cases parts with
    | nil => simp at hl
    | cons p ps =>
      have hv : EthLib.Serialization.Ssz.serialize e v = .ok p := by simpa using hk 0 (by simp) (by simp)
      rw [serializeEachFrom, hv]
      simp only [bind, Except.bind]
      rw [serializeEachFrom_ok e vs ps (p :: done) (by simpa using hl)
        (fun k h₁ h₂ => by simpa using hk (k + 1) (by simpa using h₁) (by simpa using h₂))]
      simp

theorem serializeEach_ok (e : Desc) (vs : List Value) (parts : List ByteArray) (hl : parts.length = vs.length)
    (hk : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length), EthLib.Serialization.Ssz.serialize e vs[k] = .ok parts[k]) :
    serializeEach e vs = .ok parts := by
  cases vs with
  | nil => cases parts with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons v vs =>
    cases parts with
    | nil => simp at hl
    | cons p ps =>
      have hv : EthLib.Serialization.Ssz.serialize e v = .ok p := by simpa using hk 0 (by simp) (by simp)
      rw [serializeEach, hv]
      simp only [bind, Except.bind]
      rw [serializeEachFrom_ok e vs ps [p] (by simpa using hl)
        (fun k h₁ h₂ => by simpa using hk (k + 1) (by simpa using h₁) (by simpa using h₂))]
      simp

theorem concat_parts (m : Memory) (a w : Nat) :
    ∀ (cnt : Nat) (acc : ByteArray),
      ((List.range cnt).map fun k => bytesAt m (a + k * w) w).foldl (fun t p => t ++ p) acc =
        acc ++ bytesAt m a (cnt * w)
  | 0, acc => by
    have h0 : bytesAt m a 0 = ByteArray.empty := by
      apply ba_ext
      · simp [bytesAt_size]
      · intro i h₁ h₂; simp [bytesAt_size] at h₁
    simp [h0]
  | cnt + 1, acc => by
    rw [List.range_succ, List.map_append, List.foldl_append, concat_parts m a w cnt acc]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [ByteArray.append_assoc, bytesAt_append, Nat.succ_mul]

/-- A sequence of basic elements: their serializations are the packed bytes. -/
theorem corr_seq_packed (D : Descriptor) (m : Memory) (d ed : Desc) (vs : List Value)
    (N a w depth mixin length : Nat) (mix : Option ByteArray)
    (hl : merkleLayout d (.seq vs) = sequenceLayout ed vs (some N) mix)
    (hb : ed.isBasic = true) (hw : ed.itemLength = w) (room : vs.length ≤ N)
    (hdepth : depth = depthFor ((N * w + 31) / 32)) (hcap : (N * w + 31) / 32 ≤ 2 ^ 63)
    (hmix : MixOk (packedLevel depth a (vs.length * w) mixin length) mix)
    (hser : ∀ k (h : k < vs.length), EthLib.Serialization.Ssz.serialize ed vs[k] = .ok (bytesAt m (a + k * w) w)) :
    Corr D m (packedLevel depth a (vs.length * w) mixin length) d (.seq vs) := by
  have hs : serializeEach ed vs = .ok ((List.range vs.length).map fun k => bytesAt m (a + k * w) w) :=
    serializeEach_ok ed vs _ (by simp) (fun k h₁ h₂ => by rw [hser k h₁]; simp)
  have hp : packElements ((List.range vs.length).map fun k => bytesAt m (a + k * w) w) =
      packBytes (bytesAt m a (vs.length * w)) := by
    unfold packElements
    rw [concat_parts]
    simp
  have hl' : merkleLayout d (.seq vs) =
      .ok ⟨.packed (packBytes (bytesAt m a (vs.length * w))), some ((N * w + 31) / 32), mix⟩ := by
    rw [hl]
    simp only [sequenceLayout, hb, if_true, hs, bind, Except.bind, hp, hw, chunksForBytes, bytesPerChunk,
      Option.map_some, MerkleLayout.packing, pure, Except.pure]
    rfl
  apply Corr.packed d _ depth a _ mixin length _ mix hl' _ hdepth hcap hmix
  rw [MerklePacked.packBytes_bytesAt_size]
  apply Nat.div_le_div_right
  have := Nat.mul_le_mul_right w room
  omega

/-- A progressive sequence of basic elements: their serializations are the packed bytes. -/
theorem corr_seq_packed_spine (D : Descriptor) (m : Memory) (d ed : Desc) (vs : List Value)
    (a w depth mixin length : Nat) (mix : Option ByteArray)
    (hl : merkleLayout d (.seq vs) = sequenceLayout ed vs none mix)
    (hb : ed.isBasic = true) (hw : ed.itemLength = w) (hdepth : depth = depthSpine)
    (hmix : MixOk (packedLevel depth a (vs.length * w) mixin length) mix)
    (hser : ∀ k (h : k < vs.length), EthLib.Serialization.Ssz.serialize ed vs[k] = .ok (bytesAt m (a + k * w) w)) :
    Corr D m (packedLevel depth a (vs.length * w) mixin length) d (.seq vs) := by
  have hs : serializeEach ed vs = .ok ((List.range vs.length).map fun k => bytesAt m (a + k * w) w) :=
    serializeEach_ok ed vs _ (by simp) (fun k h₁ h₂ => by rw [hser k h₁]; simp)
  have hp : packElements ((List.range vs.length).map fun k => bytesAt m (a + k * w) w) =
      packBytes (bytesAt m a (vs.length * w)) := by
    unfold packElements
    rw [concat_parts]
    simp
  have hl' : merkleLayout d (.seq vs) =
      .ok ⟨.packed (packBytes (bytesAt m a (vs.length * w))), none, mix⟩ := by
    rw [hl]
    simp only [sequenceLayout, hb, if_true, hs, bind, Except.bind, hp, hw, Option.map_none,
      MerkleLayout.packing, pure, Except.pure]
  exact Corr.packedSpine d _ depth a _ mixin length mix hl' hdepth hmix

/-- A level that corresponds to an EthLib value has its root, for every budget and fuel
of at least the type's nesting. -/
theorem corr_root (D : Descriptor) (m : Memory) :
    ∀ (L : Level) (d : Desc) (v : Value), Corr D m L d v →
      ∀ f b, d.nesting ≤ f + 1 → d.nesting ≤ b + 1 →
        hashTreeRootAt (b + 1) d v = .ok (levelRoot D m (f + 1) L) := by
  intro L d v h
  induction h with
  | packed d v depth a len mixin length cap mix hl room hdepth hcap hmix =>
    intro f b _ _
    subst hdepth
    exact MerklePacked.root_packed D m f b d v a len mixin length cap mix hl room hcap hmix
  | nested L d v pairs cap mix hl hmode hmode2 hcount hdepth hcap room hmix hnest hchild ih =>
    intro f b hf hb
    apply root_nested D m f b d v L pairs cap mix hl hmode hmode2 hcount hdepth hcap room hmix
    intro k hk
    have hn := hnest k hk
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := MerkleSeqAux.nesting_pos pairs[k].1; omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := MerkleSeqAux.nesting_pos pairs[k].1; omega⟩
    exact ih k hk f' b' (by omega) (by omega)
  | packedSpine d v depth a len mixin length mix hl hdepth hmix =>
    intro f b _ _
    subst hdepth
    exact MerklePacked.root_packed_spine D m f b d v a len mixin length mix hl hmix
  | nestedSpine L d v pairs mix hl hmode hmode2 hcount hdepth hmix hnest hchild ih =>
    intro f b hf hb
    apply root_nested_spine D m f b d v L pairs mix hl hmode hmode2 hcount hdepth hmix
    intro k hk
    have hn := hnest k hk
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := MerkleSeqAux.nesting_pos pairs[k].1; omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := MerkleSeqAux.nesting_pos pairs[k].1; omega⟩
    exact ih k hk f' b' (by omega) (by omega)
  | positions L d v slots w hl hmode hcount hdepth hmix hnest hgap hfield hchild ih =>
    intro f b hf hb
    apply root_positions D m f b d v L slots w hl hmode hcount hdepth hmix hgap hfield
    intro k hk p hp
    have hn := hnest k hk p hp
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := MerkleSeqAux.nesting_pos p.1; omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := MerkleSeqAux.nesting_pos p.1; omega⟩
    exact ih k hk p hp f' b' (by omega) (by omega)

end Ssz.Proofs.Reference.MerkleLevels
