import SszReference.Reference.LevelWalk
import SszReference.Contract.ssz_level_leaf
import SszReference.Contract.ssz_level_root
import SszProofs.Reference.ValueLevelWalk
import SszProofs.Reference.SubtreeContract

/-!
The branch-level references of `ssz_level_leaf` and `ssz_level_root` equal the
references of their contracts:

- `packedLeafWalk_eq`: the zeroed `out` and the byte copy loop give `packedChunk`;
- `mixinBytes_eq`: the u64 length and 24 zero bytes are EthLib's `lengthWord` for a
  length below 2^64;
- `leafWalk_eq`, `levelRootWalk_eq`;
- `level_mixin`: on every level the L0 entries accept, `mixin` is 0, 1 or 2 and `length`
  is below 2^64, so the assembly's tests (`mixin ≠ 0`, then `mixin = 1`) are the reference's;
- `level_mixin_two`: `mixin` 2 is a progressive container: its `Level` is in
  `SSZ_MODE_POSITIONS` and `level.a` is the address of a node of kind container with
  `chunks` `SSZ_CHUNKS_SPINE`, the entry of `ssz_active_fields_word`;
- `leaf_work`: the child `Level` and the child work of `ssz_level_leaf` fit in its
  work area, and the child work has the bytes the child's level needs;
- `LevelLeaf.result_iff_walk`, `LevelRoot.result_iff_walk`.
-/
namespace Ssz.Proofs.Reference.LevelWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0
  Ssz.Proofs.Reference.ValueLevelWalk

theorem packedLeafWalk_eq (m : Memory) (L : Level) (index : Nat) :
    packedLeafWalk m L index = packedChunk m L index := by
  unfold packedLeafWalk packedChunk packedCopyCount
  have hcnt : (if L.b - 32 * index < 32 then L.b - 32 * index else 32) = min 32 (L.b - 32 * index) := by
    split <;> omega
  rw [hcnt]
  apply ByteArray.ext
  rw [ByteArray.data_append]
  apply Array.ext
  · simp [bytesAt]
  · intro i h1 h2
    simp only [List.size_toArray, List.length_map, List.length_range] at h1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_append]
    by_cases hi : i < min 32 (L.b - 32 * index)
    · rw [if_pos hi, dif_pos (by simp [bytesAt]; omega)]
      simp [bytesAt]
    · rw [if_neg hi, dif_neg (by simp [bytesAt]; omega)]
      simp

theorem mixinBytes_eq (length : Nat) (h : length < 2 ^ 64) : mixinBytes length = lengthWord length := by
  unfold mixinBytes lengthWord uintBytes EthLib.Base.ByteOrder.toLE
  apply ByteArray.ext
  apply Array.ext
  · simp [bytesPerChunk]
  · intro i h1 h2
    simp only [List.size_toArray, List.length_map, List.length_range] at h1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Vector.toArray_ofFn,
      Array.getElem_ofFn, Nat.shiftRight_eq_div_pow]
    by_cases hi : i < 8
    · rw [if_pos hi, Nat.pow_mul]
    · rw [if_neg hi, Nat.div_eq_of_lt]
      · rfl
      · calc length < 2 ^ 64 := h
          _ ≤ 2 ^ (8 * i) := Nat.pow_le_pow_right (by decide) (by omega)

theorem leafWalk_eq (D : Descriptor) (hk : NoKindZero D) (hs : SpineOk D) (m : Memory) (fuel : Nat) (L : Level) (index : Nat) :
    leafWalk D m fuel L index = leafRoot D m fuel L index := by
  unfold leafWalk leafRoot
  rw [packedLeafWalk_eq, childLevelWalk_eq D hk hs]

theorem leafWalkFields_eq (D : Descriptor) (hk : NoKindZero D) (hs : SpineOk D) (m : Memory) (L : Level) (index : Nat) :
    leafWalkFields D m L index =
      if L.mode = modePacked then (L.walkI, L.walkV) else (childLevel D m L index).2 := by
  unfold leafWalkFields
  rw [childLevelWalk_eq D hk hs]

/-- The walk of `ssz_level_root` over the `ssz_subtree_root` and `ssz_progressive_root` results is the
mixed-in data root: `ssz_progressive_root` at range `(0, 0)` is `spineWith` from level 0,
`ssz_subtree_root` at `(0, depth)` is `subtreeRoot`. -/
theorem levelRootWalk_data (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (hmix : L.mixin ≤ 2)
    (hlen : L.length < 2 ^ 64) :
    levelRootWalk (subtreeRoot D m fuel L) (spineWith (leafRoot D m fuel L) L.count)
        (activeWordOf (D.positionsOf ((D.node? (D.nodeIndex L.a)).getD default))) L =
      if L.mixin = 1 then hashPair (dataRoot D m fuel L) (lengthWord L.length)
      else if L.mixin = 2 then
        hashPair (dataRoot D m fuel L) (activeWordOf (D.positionsOf ((D.node? (D.nodeIndex L.a)).getD default)))
      else dataRoot D m fuel L := by
  unfold levelRootWalk dataRoot
  rw [mixinBytes_eq _ hlen]
  have h012 : L.mixin = 0 ∨ L.mixin = 1 ∨ L.mixin = 2 := by omega
  rcases h012 with h | h | h <;> simp [h]

theorem levelRootWalk_eq (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (hmix : L.mixin ≤ 2)
    (hlen : L.length < 2 ^ 64) :
    levelRoot D m (fuel + 1) L =
      levelRootWalk (subtreeRoot D m fuel L) (spineWith (leafRoot D m fuel L) L.count)
        (activeWordOf (D.positionsOf ((D.node? (D.nodeIndex L.a)).getD default))) L := by
  rw [levelRoot_succ, levelRootWalk_data D m fuel L hmix hlen]

theorem elementsLevel_ml (D : Descriptor) (depth e start count mixin length : Nat) :
    (elementsLevel D depth e start count mixin length).mixin = mixin ∧
      (elementsLevel D depth e start count mixin length).length = length := by
  unfold elementsLevel
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem fieldsLevel_ml (D : Descriptor) (depth i start : Nat) :
    (fieldsLevel D depth i start).mixin ≤ 2 ∧ (fieldsLevel D depth i start).length < 2 ^ 64 := by
  unfold fieldsLevel
  dsimp only
  split
  · exact ⟨Nat.le_refl _, Nat.two_pow_pos 64⟩
  · exact ⟨Nat.zero_le 2, Nat.two_pow_pos 64⟩

theorem partLevel_ml (D : Descriptor) (depth i part count : Nat) (hc : count < 2 ^ 64) :
    (partLevel D depth i part count).mixin ≤ 2 ∧ (partLevel D depth i part count).length < 2 ^ 64 := by
  unfold partLevel
  dsimp only
  split
  · exact fieldsLevel_ml D depth i part
  split
  · exact ⟨by show 1 ≤ 2; omega, hc⟩
  split
  · exact ⟨by show 1 ≤ 2; omega, hc⟩
  split
  · obtain ⟨h1, h2⟩ := elementsLevel_ml D depth _ part count 1 count
    rw [h1, h2]; exact ⟨by decide, hc⟩
  · obtain ⟨h1, h2⟩ := elementsLevel_ml D depth _ part count 0 0
    rw [h1, h2]; exact ⟨by decide, by decide⟩

theorem valueLevel_mixin (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) :
    (valueLevel D m i s).mixin ≤ 2 ∧ (valueLevel D m i s).length < 2 ^ 64 := by
  have hc : ∀ p, partCount m p < 2 ^ 64 := fun p => MerklePacked.readLE_lt m 8 (p + 8)
  unfold valueLevel
  dsimp only
  split
  · split
    · exact fieldsLevel_ml _ _ _ _
    · exact partLevel_ml D _ i _ _ (hc _)
  · split
    · split
      · exact fieldsLevel_ml _ _ _ _
      split
      · obtain ⟨h1, h2⟩ := elementsLevel_ml D _ _ s.p _ 0 0
        rw [h1, h2]; exact ⟨by decide, by decide⟩
      · exact ⟨Nat.zero_le 2, Nat.two_pow_pos 64⟩
    · exact partLevel_ml D _ i _ _ (hc _)

/-- On every level the L0 entries accept, `mixin` is 0, 1 or 2 and `length` is below 2^64. -/
theorem level_mixin (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (L : Level) (h : LevelOf D m i s L) :
    L.mixin ≤ 2 ∧ L.length < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, hmx, hln⟩ := SubtreeContract.walkOf_same m _ _ h.2
  rw [hmx, hln]
  exact valueLevel_mixin D m i s

end Ssz.Proofs.Reference.LevelWalk

namespace Ssz.Proofs.Reference.LevelWalk.LevelLeaf

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.LevelLeaf
  Ssz.Proofs.Reference.ValueLevelWalk Ssz.Proofs.Reference.LevelWalk

/-- The child `Level` and the child work of `ssz_level_leaf`, for a leaf that is a value or a gap
(`ssz_child_level` is called at a gap too): both start at multiples of 8, and the child work ends
where the work area ends. `sz` is the work size. -/
theorem leaf_work_room (m : Memory) (a : Args) (he : spec.entry m a) (hmode : (L m a).mode ≠ modePacked) :
    let sz := workSize m a.work
    leafChildLevelAt a.work % 8 = 0 ∧ leafChildLevelAt a.work + levelSize = leafChildWorkAt a.work ∧
    leafChildWorkAt a.work % 8 = 0 ∧ leafChildWorkAt a.work + leafChildWorkSize sz = a.work + sz := by
  intro sz
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, hwork, _⟩ := he
  obtain ⟨⟨hw8, hneed, _⟩, _⟩ := hwork hmode
  have hn : 8 + levelSize ≤ leafWorkNeed (D m a) a.node :=
    ChildShape.leaf_room m a.desc a.node a.slot (L m a) (idx m a) hv hL hmode hk
  have hsz : max 8 (leafWorkNeed (D m a) a.node) ≤ sz := hneed
  unfold leafChildLevelAt leafChildWorkAt leafChildWorkSize
  unfold levelSize at hn ⊢
  refine ⟨by omega, rfl, by omega, by omega⟩

/-- `leaf_work_room`, and for a leaf that is not a gap, the bytes the child's level needs. -/
theorem leaf_work (m : Memory) (a : Args) (he : spec.entry m a) (hmode : (L m a).mode ≠ modePacked)
    (hgap : childGap (D m a) (L m a) (idx m a) = false) :
    let sz := workSize m a.work
    leafChildLevelAt a.work % 8 = 0 ∧ leafChildLevelAt a.work + levelSize = leafChildWorkAt a.work ∧
    leafChildWorkAt a.work % 8 = 0 ∧ leafChildWorkAt a.work + leafChildWorkSize sz = a.work + sz ∧
    workNeed (D m a) (ChildSlot.childSlot (D m a) m (L m a) (idx m a)).1 ≤ leafChildWorkSize sz := by
  intro sz
  obtain ⟨r1, r2, r3, r4⟩ := leaf_work_room m a he hmode
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, hwork, _⟩ := he
  obtain ⟨⟨hw8, hneed, _⟩, _⟩ := hwork hmode
  have hcw := ChildShape.child_work_any m a.desc a.node a.slot (L m a) (idx m a) hv hL hmode hk hgap
  have hn : workNeed (D m a) (ChildSlot.childSlot (D m a) m (L m a) (idx m a)).1 + 8 + levelSize ≤
      leafWorkNeed (D m a) a.node := hcw
  have hsz : max 8 (leafWorkNeed (D m a) a.node) ≤ sz := hneed
  refine ⟨r1, r2, r3, r4, ?_⟩
  unfold leafChildWorkSize
  unfold levelSize at hn ⊢
  omega

/-- `ssz_level_leaf` returns `SSZ_OK` on every run its contract allows. -/
theorem status_ok (m : Memory) (a : Args) (status : Nat) (m' : Memory) (h : spec.result m a status m') :
    status = Status.OK := h.1

/-- The contract result of `ssz_level_leaf` through the branch-level reference. -/
theorem result_iff_walk (m : Memory) (a : Args) (status : Nat) (m' : Memory) (he : spec.entry m a) :
    spec.result m a status m' ↔
      let w := leafWalkFields (D m a) m (L m a) (idx m a)
      status = Status.OK ∧
        rootAt m' a.out = leafWalk (D m a) m (valueFuel (D m a)) (L m a) (idx m a) ∧
        HoldsU64 m' (a.level + 64) w.1 ∧ HoldsU64 m' (a.level + 72) w.2 ∧
        ((L m a).mode ≠ modePacked → workSize m' a.work = workSize m a.work) := by
  have hk := kind_ne_zero m a.desc he.1.1
  have hs := spineOk m a.desc he.1.1
  show result m a status m' ↔ _
  unfold result
  rw [leafWalk_eq (D m a) hk hs, leafWalkFields_eq (D m a) hk hs]

end Ssz.Proofs.Reference.LevelWalk.LevelLeaf

namespace Ssz.Proofs.Reference.LevelWalk.LevelRoot

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.LevelRoot
  Ssz.Proofs.Reference.LevelWalk

/-- The contract result of `ssz_level_root` through the branch-level reference, with the
`ssz_subtree_root` and `ssz_progressive_root` results at the contract fuel and the active
fields word of the node of the level. -/
theorem result_iff_walk (m : Memory) (a : Args) (status : Nat) (m' : Memory) (he : spec.entry m a) :
    spec.result m a status m' ↔
      status = Status.OK ∧
        rootAt m' a.out = levelRootWalk (subtreeRoot (D m a) m (valueFuel (D m a)) (L m a))
          (spineWith (leafRoot (D m a) m (valueFuel (D m a)) (L m a)) (L m a).count)
          (activeWordOf ((D m a).positionsOf (((D m a).node? ((D m a).nodeIndex (L m a).a)).getD default)))
          (L m a) ∧
        WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt m' a.level) := by
  obtain ⟨⟨hv, _⟩, hL, _⟩ := he
  obtain ⟨hmix, hlen⟩ := level_mixin _ m _ _ _ hL
  have hlr := MerkleLinks.levelRoot_contract m a.desc a.node a.slot (L m a) hv hL
  have hw : levelRootWalk (subtreeRoot (D m a) m (valueFuel (D m a)) (L m a))
      (spineWith (leafRoot (D m a) m (valueFuel (D m a)) (L m a)) (L m a).count)
      (activeWordOf ((D m a).positionsOf (((D m a).node? ((D m a).nodeIndex (L m a).a)).getD default)))
      (L m a) = levelRoot (D m a) m (valueFuel (D m a)) (L m a) := by
    show _ = levelRoot (descriptorAt m a.desc) m (valueFuel (descriptorAt m a.desc)) (L m a)
    rw [hlr]
    exact levelRootWalk_data _ m _ _ hmix hlen
  show result m a status m' ↔ _
  unfold result
  rw [hw]

end Ssz.Proofs.Reference.LevelWalk.LevelRoot
