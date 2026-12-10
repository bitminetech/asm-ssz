import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.ValueLevelWalk
import SszProofs.Reference.ChildShape

/-!
Every field of the `Level` that `ssz_value_level` and `ssz_child_level` write is below
2^64, so each is a u64 that `HoldsLevel` can hold.

- `valueLevel_below`: the level of a valid slot of a valid descriptor;
- `value_level_below`, `value_level_walk_below`, `value_level_partBelow`: under the
  `ssz_value_level` entry (the last one is the part address of a `PartRef` slot);
- `child_level_below`: under the `ssz_child_level` entry, the child level and the two
  walk fields it writes back to `level`.

`SlotFits` asks each value to end strictly below 2^64, so an empty part at the very end
of its value still has an address below 2^64.
-/
namespace Ssz.Proofs.Reference.LevelBounds

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerklePart Ssz.Proofs.Reference.MerkleFixed
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleVar Ssz.Contract.L0

/-- Every field of a `Level` is below 2^64. -/
def LevelBelow (L : Level) : Prop :=
  L.mode < 2 ^ 64 ∧ L.count < 2 ^ 64 ∧ L.a < 2 ^ 64 ∧ L.b < 2 ^ 64 ∧ L.c < 2 ^ 64 ∧ L.depth < 2 ^ 64 ∧
    L.mixin < 2 ^ 64 ∧ L.length < 2 ^ 64 ∧ L.walkI < 2 ^ 64 ∧ L.walkV < 2 ^ 64

/-- Every `TypeNode` address is below 2^64. -/
def AddrBelow (D : Descriptor) : Prop := ∀ j, j < D.nodesCount → D.nodeAddr j < 2 ^ 64

theorem addrBelow (m : Memory) (d : Nat) (hv : DescriptorValid m d) : AddrBelow (descriptorAt m d) := by
  intro j hj
  obtain ⟨_, hfit, _, _, h1, _, h2, _⟩ := hv
  have hb : (descriptorAt m d).base = d := rfl
  unfold Descriptor.nodeAddr
  unfold Fits at hfit
  unfold nodeStride at h1 ⊢
  unfold fieldStride at h2
  rw [hb]
  have : 72 * j + 72 ≤ 72 * (descriptorAt m d).nodesCount := by omega
  omega

theorem node_fields_lt {D : Descriptor} {j : Nat} {n : TypeNode} (hn : D.node? j = some n) :
    n.length < 2 ^ 64 ∧ n.memSize < 2 ^ 64 := by
  unfold Descriptor.node? at hn
  split at hn
  · cases hn; exact ⟨MerkleWalkBounds.u64At_lt _ _, MerkleWalkBounds.u64At_lt _ _⟩
  · cases hn

theorem packed_below (depth addr len mix length : Nat) (hd : depth < 2 ^ 64) (hm : mix < 2 ^ 64)
    (hl : length < 2 ^ 64) (h : addr + len < 2 ^ 64) : LevelBelow (packedLevel depth addr len mix length) := by
  dsimp only [LevelBelow, packedLevel, modePacked]
  omega

/-- A field record's layout position is below 2^56 (its `flags` word is a u64, shifted right by 8). -/
theorem field_position_lt (D : Descriptor) (k : Nat) : ((D.field? k).getD default).position < 2 ^ 56 := by
  unfold Descriptor.field?
  split
  · simp only [Option.getD_some]
    have h := MerkleWalkBounds.u64At_lt D.mem (D.fieldAddr k + 24)
    show u64At D.mem (D.fieldAddr k + 24) / 2 ^ fieldPositionShift < 2 ^ 56
    unfold fieldPositionShift
    omega
  · simp only [Option.getD_none]
    show (default : TypeField).flags / 2 ^ fieldPositionShift < 2 ^ 56
    show 0 / 2 ^ fieldPositionShift < 2 ^ 56
    simp

theorem lastPosition_lt (D : Descriptor) (n : TypeNode) : D.lastPosition n + 1 < 2 ^ 64 := by
  have := field_position_lt D (n.element + n.length - 1)
  unfold Descriptor.lastPosition
  omega

theorem fields_below (D : Descriptor) (hA : AddrBelow D) (depth i start : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hd : depth < 2 ^ 64) (hs : start < 2 ^ 64) :
    LevelBelow (fieldsLevel D depth i start) := by
  have ha := hA i (node_lt hn)
  have hf := node_fields_lt hn
  have hlp := lastPosition_lt D n
  unfold fieldsLevel
  simp only [hn, Option.getD_some]
  split_ifs
  · dsimp only [LevelBelow, modePositions, mixinActiveFields]
    omega
  · dsimp only [LevelBelow, modeFields]
    omega

theorem elements_below (D : Descriptor) (hA : AddrBelow D) (depth e start cnt mix len : Nat) (en : TypeNode)
    (hen : D.node? e = some en) (hd : depth < 2 ^ 64) (hs : start < 2 ^ 64) (hc : cnt < 2 ^ 64)
    (hm : mix < 2 ^ 64) (hl : len < 2 ^ 64)
    (hP : (elementsLevel D depth e start cnt mix len).mode = modePacked →
      (elementsLevel D depth e start cnt mix len).a + (elementsLevel D depth e start cnt mix len).b < 2 ^ 64) :
    LevelBelow (elementsLevel D depth e start cnt mix len) := by
  have ha := hA e (node_lt hen)
  have hf := node_fields_lt hen
  unfold elementsLevel at hP ⊢
  simp only [hen, Option.getD_some] at hP ⊢
  by_cases h1 : en.sszSize ≠ 0 ∧ Descriptor.isBasicKind en.kind = true
  · rw [if_pos h1] at hP ⊢
    have := hP rfl
    dsimp only [packedLevel] at this
    exact packed_below _ _ _ _ _ hd hm hl this
  rw [if_neg h1]
  by_cases h2 : en.sszSize ≠ 0
  · rw [if_pos h2]; dsimp only [LevelBelow, modeFixed]; omega
  · rw [if_neg h2]; dsimp only [LevelBelow, modeVariable]; omega

theorem part_below (D : Descriptor) (hN : AllValid D) (hA : AddrBelow D) (depth i part cnt : Nat) (n : TypeNode)
    (hn : D.node? i = some n)
    (hk : n.kind = kindByteList ∨ n.kind = kindBitList ∨ n.kind = kindVector ∨ n.kind = kindList ∨
      n.kind = kindContainer)
    (hd : depth < 2 ^ 64) (hp : part < 2 ^ 64) (hc : cnt < 2 ^ 64)
    (hP : (partLevel D depth i part cnt).mode = modePacked →
      (partLevel D depth i part cnt).a + (partLevel D depth i part cnt).b < 2 ^ 64) :
    LevelBelow (partLevel D depth i part cnt) := by
  rw [partLevel_eq D depth i part cnt n hn] at hP ⊢
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9]; exact fields_below D hA depth i part n hn hd hp
  rw [if_neg k9] at hP ⊢
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4] at hP ⊢
    have := hP rfl; dsimp only [packedLevel] at this
    exact packed_below _ _ _ _ _ hd (by decide) hc this
  rw [if_neg k4] at hP ⊢
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6] at hP ⊢
    have := hP rfl; dsimp only [packedLevel] at this
    exact packed_below _ _ _ _ _ hd (by decide) hc this
  rw [if_neg k6] at hP ⊢
  have k7 : n.kind = kindVector ∨ n.kind = kindList := by
    rcases hk with h | h | h | h | h
    · exact absurd h k4
    · exact absurd h k6
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h k9
  obtain ⟨n', _, hn', _, _, _, _, _, _, _, hseq, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨en, hen⟩ := MerkleLinks.node_some D n.element (hseq k7).2
  by_cases kl : n.kind = kindList
  · rw [if_pos kl] at hP ⊢
    exact elements_below D hA _ _ _ _ _ _ en hen hd hp hc (by decide) hc hP
  · rw [if_neg kl] at hP ⊢
    exact elements_below D hA _ _ _ _ _ _ en hen hd hp hc (by decide) (by decide) hP

/-- Every field of the level of a valid slot is below 2^64. -/
theorem valueLevel_below (D : Descriptor) (hN : AllValid D) (hA : AddrBelow D) (m : Memory) (i : Nat)
    (s : SlotRef) (hs : SlotValid D m i s) : LevelBelow (valueLevel D m i s) := by
  have hP : (valueLevel D m i s).mode = modePacked →
      (valueLevel D m i s).a + (valueLevel D m i s).b < 2 ^ 64 := by
    intro hp
    obtain ⟨_, x, n, hx, hxa, hab, _⟩ := MerkleWalkBounds.packed_cover_lt D hN m i s hs hp
    omega
  obtain ⟨hi, hsome, _, hfits⟩ := hs
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  have hd : depthFor n.chunks < 2 ^ 64 := by
    have := MerkleWalkBounds.levelDepth_le D i
    rw [hn, Option.getD_some, ValueLevelWalk.levelDepth_eq] at this
    omega
  obtain ⟨p, b, form⟩ := s
  unfold slotValue at hsome
  unfold SlotFits at hfits
  rw [hn] at hsome
  simp only [hn, Option.getD_some] at hfits
  simp only at hsome
  by_cases hf : form = formPlace
  · subst hf
    rw [if_pos rfl] at hsome hfits
    by_cases hsz : n.sszSize ≠ 0
    · rw [if_pos hsz] at hfits
      rw [valueLevel_place D m i p b n hn hsz] at hP ⊢
      by_cases k9 : n.kind = kindContainer
      · rw [if_pos k9]; exact fields_below D hA _ i p n hn hd (by omega)
      rw [if_neg k9] at hP ⊢
      by_cases k7 : n.kind = kindVector
      · rw [if_pos k7] at hP ⊢
        obtain ⟨n', _, hn', _, _, _, _, _, _, _, hseq, _⟩ := hN i (node_lt hn)
        rw [hn] at hn'; cases hn'
        obtain ⟨en, hen⟩ := MerkleLinks.node_some D n.element (hseq (Or.inl k7)).2
        exact elements_below D hA _ _ _ _ _ _ en hen hd (by omega) (node_fields_lt hn).1 (by decide)
          (by decide) hP
      · rw [if_neg k7] at hP ⊢
        have := hP rfl; dsimp only [packedLevel] at this
        exact packed_below _ _ _ _ _ hd (by decide) (by decide) this
    · rw [if_neg hsz] at hsome hfits
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      have hW : valueLevel D m i ⟨p, b, formPlace⟩ =
          partLevel D (depthFor n.chunks) i (b + partOffset m p) (partCount m p) := by
        simp [valueLevel, hn, show n.sszSize = 0 by omega]
      rw [hW] at hP ⊢
      exact part_below D hN hA _ i _ _ n hn (ChildFields.part_kind D m _ _ _ _ _ _ n hn hx).2 hd
        (by omega) (MerkleWalkBounds.u64At_lt _ _) hP
  · rw [if_neg hf] at hsome hfits
    split at hsome
    rotate_left; · simp at hsome
    split at hsome
    rotate_left; · simp at hsome
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    rw [valueLevel_top D m i p b form n hn hf] at hP ⊢
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9]; exact fields_below D hA _ i p n hn hd (by omega)
    rw [if_neg k9] at hP ⊢
    have hr : valueFuel D = (4 * D.nodesCount + 7) + 1 := by unfold valueFuel; omega
    rw [hr, readVar, hn] at hx
    simp only [Option.bind_some, bind, pure] at hx
    split at hx; · cases hx
    try rw [if_neg k9] at hx
    split at hx
    rotate_left; · cases hx
    rename_i hoff
    exact part_below D hN hA _ i _ _ n hn (ChildFields.part_kind D m _ _ _ _ _ _ n hn hx).2 hd
      (by omega) (MerkleWalkBounds.u64At_lt _ _) hP

/-! ## `ssz_value_level` -/

section ValueLevel

open Ssz.Contract.ValueLevel

/-- Under the `ssz_value_level` entry every field of the reference `Level` is below 2^64. -/
theorem value_level_below (m : Memory) (a : Args) (he : spec.entry m a) :
    LevelBelow (valueLevel (D m a) m (nodeIndex m a) (slotRef m a)) := by
  have hv : DescriptorValid m a.desc := he.1.1
  have hN : AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv; exact hN
  exact valueLevel_below (D m a) hN (addrBelow m a.desc hv) m _ _ he.2.2.2.2.1

/-- The same for the branch-level reference `valueLevelWalk` that the ISA proofs follow. -/
theorem value_level_walk_below (m : Memory) (a : Args) (he : spec.entry m a) :
    LevelBelow (valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a)) := by
  rw [ValueLevelWalk.valueLevelWalk_eq (D m a) (ValueLevelWalk.kind_ne_zero m a.desc he.1.1)
    (ValueLevelWalk.spineOk m a.desc he.1.1)]
  exact value_level_below m a he

/-- Under the `ssz_value_level` entry the part address `b + offset` of a `SSZ_FORM_PLACE`
slot of a variable-size type is below 2^64 (the RISC-V condition `PartBelow`). -/
theorem value_level_partBelow (m : Memory) (a : Args) (he : spec.entry m a) :
    (slotRef m a).form = formPlace → (((D m a).node? (nodeIndex m a)).getD default).sszSize = 0 →
      (slotRef m a).b + partOffset m (slotRef m a).p < 2 ^ 64 := by
  intro hf hs
  have hfits := he.2.2.2.2.1.2.2.2
  unfold SlotFits at hfits
  rw [if_pos hf, if_neg (by omega)] at hfits
  omega

end ValueLevel

/-! ## `ssz_child_level` -/

section ChildLevel

open Ssz.Contract.ChildLevel

/-- The walk value that `ssz_child_level` writes back in `SSZ_MODE_VARIABLE` is the
address of nested value `k`. -/
theorem childLevel_walkV (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modeVariable)
    (hw : L.walkI ≤ k → L.walkV = walkFrom m L.walkI L.b) :
    (childLevel D m L k).2 = (k, walkFrom m k L.b) := by
  unfold childLevel
  rw [if_neg (by rw [hm]; decide), if_pos hm]
  by_cases h : L.walkI ≤ k
  · simp only [h, if_true]
    rw [hw h, ← walkFrom_add, Nat.add_sub_cancel' h]
  · simp only [h, if_false, Nat.sub_zero]

/-- The walk fields of a level that `ssz_value_level` wrote and `ssz_child_level` may
have moved name nested value `walkI`. -/
theorem walk_fields (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (L : Level) (k : Nat)
    (hw : WalkOf m (valueLevel D m i s) L) :
    L.mode = modeVariable → L.walkI ≤ k → L.walkV = walkFrom m L.walkI L.b := by
  obtain ⟨hw0, hwv⟩ := MerkleLinks.value_wz D m i s
  rcases hw with rfl | ⟨_, k', _, rfl⟩
  · intro hm _; rw [hw0, hwv hm]; rfl
  · intro _ _; rfl

theorem emptyLevel_below : LevelBelow emptyLevel := by
  dsimp only [LevelBelow, emptyLevel]
  omega

/-- Under the `ssz_child_level` entry every field of the child `Level` and both walk
fields written back to `level` are below 2^64. At a gap the child is `emptyLevel`
(nothing is written). -/
theorem child_level_below (m : Memory) (a : Args) (he : spec.entry m a) :
    LevelBelow (childLevel (D m a) m (L m a) (idx m a)).1 ∧
      (childLevel (D m a) m (L m a) (idx m a)).2.1 < 2 ^ 64 ∧
      (childLevel (D m a) m (L m a) (idx m a)).2.2 < 2 ^ 64 := by
  have hnw := MerkleWalkBounds.ChildLevel.child_nowrap m a he
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hmode, hk, _⟩ := he
  have hD : D m a = descriptorAt m a.desc := rfl
  have hN : AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv; exact hN
  have hLt := MerkleWalkBounds.levelAt_lt m a.level
  have hi : idx m a < 2 ^ 64 := MerkleWalkBounds.u64At_lt _ _
  have hw := walk_fields (D m a) m a.node a.slot (L m a) (idx m a) hL.2
  have hwalk : ∀ hm : (L m a).mode ≠ modeVariable,
      (childLevel (D m a) m (L m a) (idx m a)).2.1 < 2 ^ 64 ∧
        (childLevel (D m a) m (L m a) (idx m a)).2.2 < 2 ^ 64 := by
    intro hm
    rw [ChildSlot.childLevel_walk_ne (D m a) m (L m a) (idx m a) hm]
    exact ⟨hLt.2.2.2.2.2.2.2.2.1, hLt.2.2.2.2.2.2.2.2.2⟩
  by_cases hgap : childGap (D m a) (L m a) (idx m a) = true
  · have hm : (L m a).mode = modePositions := by
      unfold childGap at hgap
      simp only [Bool.and_eq_true, beq_iff_eq] at hgap
      exact hgap.1
    rw [ChildSlot.childLevel_gap (D m a) m _ _ hgap]
    have := hwalk (by rw [hm]; decide)
    rw [ChildSlot.childLevel_gap (D m a) m _ _ hgap] at this
    exact ⟨emptyLevel_below, this⟩
  · have hgap' : childGap (D m a) (L m a) (idx m a) = false := by simpa using hgap
    have hL' := hL
    rw [hD] at hL' hN hgap'
    obtain ⟨h1, h2, _⟩ := ChildPositions.child_slot_any m a.desc a.node a.slot (L m a) (idx m a) hv hL' hmode hk hgap'
    rw [← hD] at h1 h2 hN
    refine ⟨?_, ?_⟩
    · rw [h1]; exact valueLevel_below (D m a) hN (hD ▸ addrBelow m a.desc hv) m _ _ h2
    by_cases hm : (L m a).mode = modeVariable
    · rw [childLevel_walkV (D m a) m (L m a) (idx m a) hm (hw hm)]
      exact ⟨hi, (hnw.2.2 hm (idx m a) hk).1⟩
    · exact hwalk hm

end ChildLevel

end Ssz.Proofs.Reference.LevelBounds
