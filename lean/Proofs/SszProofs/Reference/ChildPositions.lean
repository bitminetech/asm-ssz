import SszProofs.Reference.ChildMain
import SszReference.Contract.ssz_child_level

/-!
The child level in `SSZ_MODE_POSITIONS` (a progressive container), shared by the `ssz_child_level`
proofs of every ISA and by the Merkle call sites.

The level of a progressive container has one leaf per layout position up to the last field's.
`ssz_child_level` finds the field record whose position is the leaf index (`positionField`, the
first one in record order); no such record is a gap (`childGap`): status `PATH_INTO_GAP`, no child
written, the walk fields untouched. Otherwise the child is `ssz_value_level` of the field's slot,
`posSlot`, exactly as in `SSZ_MODE_FIELDS` with that record.

- `child_slot_pos`: the child slot lemma for a field that `findPosition` gives;
- `child_slot_any`, `child_levelOf_any`, `child_apart_any`: the uniform forms for every level that
  is not packed and every leaf that is not a gap;
- `pos_facts`, `valueLevel_positions_aux`, `flags_pos`, `findPosition_first_*`: what the entry of
  `ssz_child_level` says about a level in this mode, and how the scan of the field records meets
  `findPosition`.
-/
namespace Ssz.Proofs.Reference.ChildPositions

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerklePart Ssz.Proofs.Reference.MerkleFixed
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleVar Ssz.Proofs.Reference.ChildBuild
  Ssz.Proofs.Reference.ChildRead Ssz.Proofs.Reference.ChildSlot Ssz.Proofs.Reference.ChildFields
  Ssz.Proofs.Reference.ChildMain Ssz.Contract.L0

/-- The slot of the field `f` of a progressive container level `L`. -/
def posSlot (L : Level) (f : TypeField) : Nat × SlotRef := (f.node, ⟨L.b + f.memOffset, L.b, formPlace⟩)

/-! ## The scan of the field records -/

/-- The search finds the field of record `hit` when `hit` is the first record with the position. -/
theorem findPosition_first_some (D : Descriptor) (idx e len hit : Nat) (hlt : hit < len)
    (hp : ((D.field? (e + hit)).getD default).position = idx)
    (hb : ∀ j, j < hit → ((D.field? (e + j)).getD default).position ≠ idx) :
    D.findPosition idx e len = some ((D.field? (e + hit)).getD default) := by
  cases h : D.findPosition idx e len with
  | none => exact absurd hp ((Descriptor.findPosition_none D idx len e).1 h hit hlt)
  | some f =>
    obtain ⟨k, hk, hf, hpos, hbefore⟩ := Descriptor.findPosition_some D idx len e f h
    have hkh : k = hit := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
      · exact hb k hlt' (by rw [← hf]; exact hpos)
      · exact hbefore hit hgt' hp
    subst hkh
    rw [hf]

/-- No record has the position: the search finds nothing. -/
theorem findPosition_first_none (D : Descriptor) (idx e len : Nat)
    (h : ∀ j, j < len → ((D.field? (e + j)).getD default).position ≠ idx) : D.findPosition idx e len = none :=
  (Descriptor.findPosition_none D idx len e).2 h

/-- A field found by position is record `r` of the container, the first with that position. -/
theorem positionField_record (D : Descriptor) (n : TypeNode) (k : Nat) (f : TypeField)
    (h : D.positionField n k = some f) :
    ∃ r, r < n.length ∧ f = (D.field? (n.element + r)).getD default ∧ f.position = k ∧
      ∀ j, j < r → ((D.field? (n.element + j)).getD default).position ≠ k :=
  Descriptor.findPosition_some D k n.length n.element f h

/-- No field at the position exactly when no record has it. -/
theorem positionField_none_iff (D : Descriptor) (n : TypeNode) (k : Nat) :
    D.positionField n k = none ↔ ∀ j, j < n.length → ((D.field? (n.element + j)).getD default).position ≠ k :=
  Descriptor.findPosition_none D k n.length n.element

/-! ## The level shape -/

theorem walkOf_fields {m : Memory} {w L : Level} (h : Ssz.Contract.L0.WalkOf m w L) :
    L.mode = w.mode ∧ L.count = w.count ∧ L.a = w.a ∧ L.b = w.b := by
  rcases h with rfl | ⟨_, k, _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem elementsLevel_mode (D : Descriptor) (depth e start count mixin length : Nat) :
    (elementsLevel D depth e start count mixin length).mode ≠ modePositions := by
  unfold elementsLevel
  dsimp only
  split_ifs <;> simp [packedLevel, modePacked, modeFixed, modeVariable, modePositions]

theorem partLevel_positions {D : Descriptor} {depth i part count : Nat}
    (h : (partLevel D depth i part count).mode = modePositions) :
    ((D.node? i).getD default).kind = kindContainer ∧
      partLevel D depth i part count = fieldsLevel D depth i part := by
  by_cases k9 : ((D.node? i).getD default).kind = kindContainer
  · refine ⟨k9, ?_⟩
    unfold partLevel
    simp only [if_pos k9]
  · exfalso
    unfold partLevel at h
    simp only [if_neg k9] at h
    split_ifs at h
    · revert h; simp [packedLevel, modePacked, modePositions]
    · revert h; simp [packedLevel, modePacked, modePositions]
    · exact elementsLevel_mode _ _ _ _ _ _ _ h
    · exact elementsLevel_mode _ _ _ _ _ _ _ h

theorem fieldsLevel_spine {D : Descriptor} {depth i start : Nat} {n : TypeNode} (hn : D.node? i = some n)
    (hs : n.chunks = chunksSpine) :
    fieldsLevel D depth i start =
      ⟨modePositions, D.lastPosition n + 1, D.nodeAddr i, start, 0, depth, mixinActiveFields, 0, 0, 0⟩ := by
  unfold fieldsLevel
  simp only [hn, Option.getD_some, if_pos hs]

theorem fieldsLevel_mode_pos {D : Descriptor} {depth i start : Nat}
    (h : (fieldsLevel D depth i start).mode = modePositions) :
    ((D.node? i).getD default).chunks = chunksSpine := by
  unfold fieldsLevel at h
  dsimp only at h
  split_ifs at h with hs
  · exact hs
  · revert h; simp [modeFields, modePositions]

theorem valueLevel_positions_aux {D : Descriptor} {m : Memory} {i : Nat} {s : SlotRef}
    (h : (valueLevel D m i s).mode = modePositions) :
    ∃ st, ((D.node? i).getD default).kind = kindContainer ∧
      valueLevel D m i s = fieldsLevel D (depthFor ((D.node? i).getD default).chunks) i st := by
  unfold valueLevel at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  all_goals first
    | exact ⟨_, ‹((D.node? i).getD default).kind = kindContainer›, rfl⟩
    | (obtain ⟨k9, e⟩ := partLevel_positions h; exact ⟨_, k9, e⟩)
    | exact absurd h (elementsLevel_mode _ _ _ _ _ _ _)
    | exact absurd h (by simp [packedLevel, modePacked, modePositions])

theorem node_getD_kind {D : Descriptor} {i : Nat} (h : ((D.node? i).getD default).kind = kindContainer) :
    ∃ n, D.node? i = some n ∧ n.kind = kindContainer := by
  cases hn : D.node? i with
  | none => rw [hn] at h; exact absurd h (by decide)
  | some n => rw [hn] at h; exact ⟨n, rfl, h⟩

theorem nodeIndex_addr (D : Descriptor) (i : Nat) : D.nodeIndex (D.nodeAddr i) = i := by
  unfold Descriptor.nodeIndex Descriptor.nodeAddr nodeStride
  omega

section Entry

open Ssz.Contract.ChildLevel

/-- A level in POSITIONS mode, under the `ssz_child_level` entry, is the level of a progressive
container node: its shape, and the facts about the node that the machine reads. -/
theorem pos_facts {m : Memory} {a : Args} (he : entry m a) (hm : (L m a).mode = modePositions) :
    ∃ n, (D m a).node? a.node = some n ∧ n.kind = kindContainer ∧ n.chunks = chunksSpine ∧
      a.node < (D m a).nodesCount ∧ (L m a).a = (D m a).nodeAddr a.node ∧
      n = nodeAt m ((D m a).nodeAddr a.node) ∧ (L m a).count = (D m a).lastPosition n + 1 ∧
      0 < n.length ∧ n.element + n.length ≤ (D m a).fieldsCount := by
  obtain ⟨⟨hv, -⟩, ⟨hsv, hw⟩, -⟩ := he
  obtain ⟨e1, e2, e3, e4⟩ := walkOf_fields hw
  have hmw : (valueLevel (D m a) m a.node a.slot).mode = modePositions := by rw [← e1]; exact hm
  obtain ⟨st, hk, he'⟩ := valueLevel_positions_aux hmw
  obtain ⟨n, hn, hkn⟩ := node_getD_kind hk
  have hmf : (fieldsLevel (D m a) (depthFor (((D m a).node? a.node).getD default).chunks) a.node st).mode =
      modePositions := by rw [← he']; exact hmw
  have hs := fieldsLevel_mode_pos hmf
  rw [hn, Option.getD_some] at hs he'
  rw [fieldsLevel_spine hn hs] at he'
  rw [he'] at e2 e3
  have hi : a.node < (D m a).nodesCount := hsv.1
  obtain ⟨-, -, -, -, -, -, -, -, hN, -⟩ := hv
  obtain ⟨hl, hf⟩ := (hN a.node hi).container_fields hn hkn
  have hnat : n = nodeAt m ((D m a).nodeAddr a.node) := by
    have h0 := hn
    unfold Descriptor.node? at h0
    rw [if_pos hi] at h0
    exact (Option.some.inj h0).symm
  exact ⟨n, hn, hkn, hs, hi, e3, hnat, e2, hl, hf⟩

/-- The words the scan reads are the records' positions: the `flags` word (+24) of field record
`n.element + j`, shifted right by 8 (divided by 256), is that record's `position`. -/
theorem flags_pos {m : Memory} {a : Args} (n : TypeNode) (hf : n.element + n.length ≤ (D m a).fieldsCount) :
    ∀ j, j < n.length →
      u64At m (a.desc + (D m a).fieldsOffset + 32 * n.element + 32 * j + 24) / 256 =
        (((D m a).field? (n.element + j)).getD default).position := by
  intro j hj
  have hk : n.element + j < (D m a).fieldsCount := by omega
  have hfield : ((D m a).field? (n.element + j)).getD default = fieldAt m ((D m a).fieldAddr (n.element + j)) := by
    unfold Descriptor.field?
    rw [if_pos hk]
    rfl
  rw [hfield]
  have hadd : a.desc + (D m a).fieldsOffset + 32 * n.element + 32 * j + 24 = (D m a).fieldAddr (n.element + j) + 24 := by
    unfold Descriptor.fieldAddr fieldStride
    show a.desc + (D m a).fieldsOffset + 32 * n.element + 32 * j + 24 =
      a.desc + (D m a).fieldsOffset + 32 * (n.element + j) + 24
    omega
  rw [hadd]
  rfl

end Entry

/-! ## The child slot lemma -/

/-- The field of a leaf in POSITIONS mode is record `r` of the container node `n`, `fs[r]`, and its
slot is valid and inside the parent's bytes. -/
theorem pos_record (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (f : TypeField)
    (hv : DescriptorValid m d) (hL : LevelOf (descriptorAt m d) m i s L) (hm : L.mode = modePositions)
    (hf : (descriptorAt m d).positionField
      (((descriptorAt m d).node? ((descriptorAt m d).nodeIndex L.a)).getD default) k = some f) :
    ∃ n fs r, ∃ hr : r < fs.length, (descriptorAt m d).node? i = some n ∧ n.kind = kindContainer ∧
      n.chunks = chunksSpine ∧ (descriptorAt m d).fieldsOf n = some fs ∧ r < n.length ∧ f = fs[r] ∧
      SlotValid (descriptorAt m d) m (posSlot L f).1 (posSlot L f).2 ∧
      ∀ p, slotSpan (descriptorAt m d) m (posSlot L f).1 (posSlot L f).2 p →
        slotSpan (descriptorAt m d) m i s p := by
  obtain ⟨hs, hw⟩ := hL
  have hLw : L = valueLevel (descriptorAt m d) m i s := by
    rcases hw with h | ⟨h1, _, _, h⟩
    · exact h
    · exfalso
      subst h
      exact absurd (h1.symm.trans hm) (by decide)
  have hmv : (valueLevel (descriptorAt m d) m i s).mode = modePositions := by rw [← hLw]; exact hm
  obtain ⟨st0, hk0, -⟩ := valueLevel_positions_aux hmv
  obtain ⟨n, hn, hco⟩ := node_getD_kind hk0
  obtain ⟨st, fs, hlev, hfs, hslots⟩ := container_slots m d i s hv hs n hn hco
  have hsp : n.chunks = chunksSpine := by
    have h1 : (fieldsLevel (descriptorAt m d) (depthFor n.chunks) i st).mode = modePositions := by
      rw [← hlev]; exact hmv
    have := fieldsLevel_mode_pos h1
    rw [hn, Option.getD_some] at this
    exact this
  have hLe : L = ⟨modePositions, (descriptorAt m d).lastPosition n + 1, (descriptorAt m d).nodeAddr i, st, 0,
      depthFor n.chunks, mixinActiveFields, 0, 0, 0⟩ := by
    rw [hLw, hlev, fieldsLevel_spine hn hsp]
  have hLa : L.a = (descriptorAt m d).nodeAddr i := by rw [hLe]
  have hLb : L.b = st := by rw [hLe]
  have hnd : ((descriptorAt m d).node? ((descriptorAt m d).nodeIndex L.a)).getD default = n := by
    rw [hLa, nodeIndex_addr, hn, Option.getD_some]
  rw [hnd] at hf
  obtain ⟨r, hr, hfr, -, -⟩ := positionField_record _ n k f hf
  have hfl := fieldsOf_length (descriptorAt m d) n fs hfs
  have hr' : r < fs.length := by omega
  have hfeq : f = fs[r] := by rw [hfr]; exact fieldsOf_get _ n fs hfs r hr'
  have hps : posSlot L f = (fs[r].node, ⟨st + fs[r].memOffset, st, formPlace⟩) := by
    unfold posSlot
    rw [hfeq, hLb]
  refine ⟨n, fs, r, hr', hn, hco, hsp, hfs, hr, hfeq, ?_, ?_⟩
  · rw [hps]; exact (hslots r hr').1
  · rw [hps]; exact (hslots r hr').2

/-- **The child slot lemma for POSITIONS.** For a level `L` of a valid slot in `SSZ_MODE_POSITIONS`
and a leaf `k` that holds the field `f` (`positionField`, the record `findPosition` finds): the
child level is `ssz_value_level` of the slot `posSlot L f` (the slot of `fs[r]`, record `r` of
`positionField_record`), that slot is valid, and its bytes lie inside the parent's bytes. -/
theorem child_slot_pos (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (f : TypeField)
    (hv : DescriptorValid m d) (hL : LevelOf (descriptorAt m d) m i s L) (hm : L.mode = modePositions)
    (hf : (descriptorAt m d).positionField
      (((descriptorAt m d).node? ((descriptorAt m d).nodeIndex L.a)).getD default) k = some f) :
    (childLevel (descriptorAt m d) m L k).1 =
        valueLevel (descriptorAt m d) m (posSlot L f).1 (posSlot L f).2 ∧
      SlotValid (descriptorAt m d) m (posSlot L f).1 (posSlot L f).2 ∧
      ∀ p, slotSpan (descriptorAt m d) m (posSlot L f).1 (posSlot L f).2 p →
        slotSpan (descriptorAt m d) m i s p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2⟩ := pos_record m d i s L k f hv hL hm hf
  exact ⟨childLevel_pos _ m L k hm f hf, h1, h2⟩

/-- The child slot lemma for every level that is not packed and every leaf that is not a gap:
the child level, a valid child slot (`childSlot`), and its bytes inside the parent's bytes. -/
theorem child_slot_any (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    (childLevel (descriptorAt m d) m L k).1 =
        valueLevel (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1 (childSlot (descriptorAt m d) m L k).2 ∧
      SlotValid (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1 (childSlot (descriptorAt m d) m L k).2 ∧
      ∀ p, slotSpan (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1 (childSlot (descriptorAt m d) m L k).2 p →
        slotSpan (descriptorAt m d) m i s p := by
  by_cases hp : L.mode = modePositions
  · obtain ⟨f, hf⟩ := positionField_of_not_gap _ L k hp hgap
    rw [childSlot_pos _ m L k hp f hf]
    exact child_slot_pos m d i s L k f hv hL hp hf
  · exact child_slot m d i s L k hv hL hmode hp hk

/-- The child level is a level of the child slot (`LevelOf`), for every leaf that is not a gap. -/
theorem child_levelOf_any (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    LevelOf (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1 (childSlot (descriptorAt m d) m L k).2
      (childLevel (descriptorAt m d) m L k).1 := by
  obtain ⟨h1, h2, _⟩ := child_slot_any m d i s L k hv hL hmode hk hgap
  exact ⟨h2, Or.inl h1⟩

/-- A buffer apart from the parent's value is apart from the child's value. -/
theorem child_apart_any (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) (w n : Nat)
    (ha : ApartFromValue (descriptorAt m d) m i s w n) :
    ApartFromValue (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1
      (childSlot (descriptorAt m d) m L k).2 w n := by
  obtain ⟨_, _, h3⟩ := child_slot_any m d i s L k hv hL hmode hk hgap
  exact fun p hp => ha p (h3 p hp)

end Ssz.Proofs.Reference.ChildPositions
