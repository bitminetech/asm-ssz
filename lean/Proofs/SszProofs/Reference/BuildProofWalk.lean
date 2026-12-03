import SszProofs.Reference.BuildProofWalkTree
import SszProofs.Reference.ProofBuild
import SszProofs.Reference.HashTreeRootWalk
import SszReference.Contract.ssz_build_proof

/-!
`ssz_build_proof` through its loop-level reference:

- `levels_eq`: the loop's nodes in the order written are `walkLevel`'s nodes reversed;
- `buildProofWalk_eq`: `buildProofWalk` is `buildProofL0` when `walkLevel`'s nodes number
  floor(log2 index), which `walk_length` gives on every entry (the assembly checks the
  branch size against floor(log2 index), the reference against the node count);
- `BuildProof.result_iff_walk`: the contract result through `buildProofWalk` on the
  level `ssz_value_level` writes (`valueLevelWalk`).
-/
namespace Ssz.Proofs.Reference.BuildProofWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-- The tree part of one level of `proofLevels` (labels 35 to 38). -/
def treePart (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (index t : Nat) : Except Nat (List ByteArray) :=
  let r := treeLoop (subtreeRoot D m (valueFuel D) L) index t L.depth 0 0 []
  if t ≤ L.depth then .ok r.2
  else match fuel with
    | 0 => .error noCode
    | f + 1 =>
      if L.mode = modePacked then .error Status.PATH_INTO_PACKED
      else if L.count ≤ r.1 then .error Status.PATH_INTO_GAP
      else (proofLevels D m f (childLevelWalk D m L r.1).1 index (t - L.depth)).map (r.2 ++ ·)

theorem proofLevels_unfold (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (index t : Nat) :
    proofLevels D m fuel L index t =
      if t = 0 then .ok []
      else if L.mixin ≠ 0 then
        if idxBit index (t - 1) = 1 then
          if t - 1 ≠ 0 then .error Status.PATH_INTO_MIXIN
          else .ok [subtreeRoot D m (valueFuel D) L 0 L.depth]
        else (treePart D m fuel L index (t - 1)).map (lengthWord L.length :: ·)
      else treePart D m fuel L index t := by
  rw [proofLevels]; rfl

theorem childLevel_mixin (D : Descriptor) (m : Memory) (L : Level) (k : Nat) : (childLevel D m L k).1.mixin ≤ 1 := by
  unfold childLevel
  split
  · exact (LevelWalk.valueLevel_mixin _ _ _ _).1
  split
  · exact (LevelWalk.valueLevel_mixin _ _ _ _).1
  · exact (LevelWalk.valueLevel_mixin _ _ _ _).1

/-- The statement of `levels_eq` at one fuel. -/
def LevelsEq (D : Descriptor) (m : Memory) (fuel : Nat) : Prop :=
  ∀ L index t, L.mixin ≤ 1 → proofLevels D m fuel L index t = (walkLevel D m fuel L index t).map List.reverse

theorem treePart_eq (D : Descriptor) (hk : ValueLevelWalk.NoKindZero D) (m : Memory) (fuel : Nat)
    (hprev : ∀ f, fuel = f + 1 → LevelsEq D m f) (L : Level) (index t : Nat) :
    treePart D m fuel L index t =
      if t ≤ L.depth then .ok (treeLoop (subtreeRoot D m (valueFuel D) L) index t L.depth 0 0 []).2
      else leafPart D m fuel L index (t - L.depth)
        (treeLoop (subtreeRoot D m (valueFuel D) L) index t L.depth 0 0 []).1
        (treeLoop (subtreeRoot D m (valueFuel D) L) index t L.depth 0 0 []).2 := by
  unfold treePart
  dsimp only
  split
  · rfl
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [leafPart]
    split
    · rfl
    split
    · rfl
    rw [ValueLevelWalk.childLevelWalk_eq D hk, hprev f rfl _ _ _ (childLevel_mixin D m L _), map_map]
    rfl

theorem level_step (D : Descriptor) (hk : ValueLevelWalk.NoKindZero D) (m : Memory) (fuel : Nat)
    (hprev : ∀ f, fuel = f + 1 → LevelsEq D m f) : LevelsEq D m fuel := by
  intro L index t hmix
  rw [proofLevels_unfold, walkLevel]
  have key : ∀ T, (walkTree D m fuel L index T 0 L.depth).map List.reverse = treePart D m fuel L index T := by
    intro T
    have h := tree_eq D m fuel L index T L.depth L.depth 0 0 [] (by omega) (by omega)
    simp only [Nat.sub_zero, Nat.zero_mul, List.nil_append] at h
    rw [treePart_eq D hk m fuel hprev, ← h]
  by_cases h0 : t = 0
  · simp [h0, Except.map]
  rw [if_neg h0, if_neg h0]
  by_cases hm : L.mixin = 1
  · rw [if_pos (show L.mixin ≠ 0 by omega), if_pos hm]
    by_cases hr : turnRight index (t - 1) = true
    · rw [if_pos ((idxBit_one _ _).mpr hr), if_pos hr]
      split <;> rfl
    · rw [if_neg (fun h => hr ((idxBit_one _ _).mp h)), if_neg hr, ← key, map_map, map_map]
      apply map_congr
      intro l
      simp
  · rw [if_neg (show ¬L.mixin ≠ 0 by omega), if_neg hm, key]

theorem levels_eq (D : Descriptor) (hk : ValueLevelWalk.NoKindZero D) (m : Memory) : ∀ fuel, LevelsEq D m fuel := by
  intro fuel
  induction fuel with
  | zero => exact level_step D hk m 0 (fun f h => absurd h (by omega))
  | succ f ih => exact level_step D hk m (f + 1) (fun f' h => by cases h; exact ih)

/-- The loop-level reference of `ssz_build_proof` is `buildProofL0` when `walkLevel`'s
nodes number floor(log2 index). -/
theorem buildProofWalk_eq (D : Descriptor) (hk : ValueLevelWalk.NoKindZero D) (m : Memory) (L : Level)
    (hmix : L.mixin ≤ 1) (index : Nat) (scratchOk : Bool) (branchSize : Nat)
    (hlen : ∀ nodes, walkLevel D m (valueFuel D) L index (Nat.log2 index) = .ok nodes →
      nodes.length = Nat.log2 index) :
    buildProofWalk D m L index scratchOk branchSize = buildProofL0 D m L index scratchOk branchSize := by
  unfold buildProofWalk buildProofL0
  split; · rfl
  split; · rfl
  split; · rfl
  rw [levels_eq D hk m _ L index _ hmix]
  cases hw : walkLevel D m (valueFuel D) L index (Nat.log2 index) with
  | error c => rfl
  | ok nodes =>
    simp only [Except.map, List.reverse_reverse]
    rw [hlen nodes hw]

/-- On the caller's level, `walkLevel`'s nodes number floor(log2 index). -/
theorem walk_length (m : Memory) (d v : Nat) (desc : Desc) (value : Value) (hv : DescriptorValid m d)
    (hval : ValueValid m d v value) (hdesc : (descriptorAt m d).rootDesc = some desc) (k : Nat) (hk : 2 ≤ k)
    (nodes : List ByteArray)
    (h : walkLevel (descriptorAt m d) m (valueFuel (descriptorAt m d))
      (valueLevel (descriptorAt m d) m (descriptorAt m d).root (MerkleLinks.topSlot m d v)) k (Nat.log2 k) = .ok nodes) :
    nodes.length = Nat.log2 k := by
  rw [ProofBuild.walk_eq_buildProof m d v desc value hv hval hdesc k hk, withCodes_ok] at h
  exact Reference.buildProof_length desc value k nodes h

end Ssz.Proofs.Reference.BuildProofWalk

namespace Ssz.Proofs.Reference.BuildProofWalk.BuildProof

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L2
  Ssz.Contract.BuildProof Ssz.Proofs.Reference.BuildProofWalk

/-- The contract result of `ssz_build_proof` through the loop-level reference on the
level that `ssz_value_level` writes for the caller's value. -/
theorem result_iff_walk (m : Memory) (a : Args) (status : Nat) (m' : Memory) (he : spec.entry m a) :
    spec.result m a status m' ↔
      match buildProofWalk (descriptorAt m a.type) m
          (valueLevelWalk (descriptorAt m a.type) m (descriptorAt m a.type).root (topSlotRef m a.type a.value))
          (index m a) (decide (scratchNeed m a.type ≤ scratchSize m a.scratch)) (branchSize m a.branch) with
      | .ok nodes =>
        status = Status.OK ∧ u64At m' a.branch = branchSize m a.branch ∧
          HoldsU64 m' (a.branch + 8) 24 ∧ HoldsU64 m' (a.branch + 16) nodes.length ∧
          branchNodes m' a.branch = nodes
      | .error c => status = c := by
  obtain ⟨htv, _⟩ := he
  have hv := htv.1
  have hk := ValueLevelWalk.kind_ne_zero m a.type hv
  obtain ⟨desc, v, htyped, hd, hval⟩ := HashTreeRootWalk.typedValue_some m a.type a.value htv
  have hL : valueLevelWalk (descriptorAt m a.type) m (descriptorAt m a.type).root (topSlotRef m a.type a.value) =
      valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value) :=
    ValueLevelWalk.valueLevelWalk_eq _ hk _ _ _
  have hw : buildProofWalk (descriptorAt m a.type) m
      (valueLevelWalk (descriptorAt m a.type) m (descriptorAt m a.type).root (topSlotRef m a.type a.value))
      (index m a) (decide (scratchNeed m a.type ≤ scratchSize m a.scratch)) (branchSize m a.branch) =
      reference m a := by
    rw [hL]
    unfold reference
    rw [htyped]
    dsimp only
    rw [← ProofBuild.buildProof_composes m a.type a.value desc v hv hval hd]
    by_cases h2 : 2 ≤ index m a
    · exact buildProofWalk_eq _ hk m _ (LevelWalk.valueLevel_mixin _ _ _ _).1 _ _ _
        (walk_length m a.type a.value desc v hv hval hd _ h2)
    · unfold buildProofWalk buildProofL0
      by_cases h0 : index m a = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, if_pos (show index m a = 1 by omega), if_pos (show index m a = 1 by omega)]
  show result m a status m' ↔ _
  unfold result
  rw [hw]
  exact Iff.rfl

end Ssz.Proofs.Reference.BuildProofWalk.BuildProof
