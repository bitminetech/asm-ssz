import SszReference.Reference.ValueLevelWalk
import SszReference.Contract.ssz_value_level
import SszReference.Contract.ssz_child_level

/-!
The branch-level references of `ssz_value_level` and `ssz_child_level` equal the
references of their contracts on a valid descriptor:

- `levelDepth_eq`: the prologue's bit length of `chunks − 1` is EthLib's `depthFor`;
- `spineOk`: in a valid descriptor a node's depth is `SSZ_DEPTH_SPINE` exactly when its `chunks`
  is `SSZ_CHUNKS_SPINE`, so the assembly's test on the depth is `valueLevel`'s test on `chunks`;
- `kind_ne_zero`: a valid descriptor has no node of kind 0, so the assembly's test
  "kind at most `Boolean`" is `isBasicKind` on every element with `ssz_size` ≠ 0;
- `valueLevelWalk_eq`, `childLevelWalk_eq`, `walkScan_eq`;
- `ValueLevel.result_iff_walk`, `ChildLevel.result_iff_walk`: the contract results
  restated through the walks.
-/
namespace Ssz.Proofs.Reference.ValueLevelWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem log2_succ (x : Nat) (h : 2 ≤ x) : Nat.log2 x = Nat.log2 (x / 2) + 1 := by
  rw [Nat.log2_def]; simp [h]

theorem levelDepth_eq : ∀ c, levelDepth c = depthFor c := by
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
    unfold levelDepth bitLength
    rw [depthFor]
    by_cases h1 : c ≤ 1
    · simp [h1, show c - 1 = 0 by omega]
    · rw [if_neg h1, ← ih ((c + 1) / 2) (by omega)]
      unfold levelDepth bitLength
      rw [if_neg (by omega)]
      have hx : (c + 1) / 2 - 1 = (c - 1) / 2 := by omega
      rw [hx]
      by_cases h2 : c - 1 = 1
      · rw [h2]; decide
      · rw [if_neg (by omega), log2_succ (c - 1) (by omega)]

/-- A node of the table is below `nodesCount`. -/
theorem nodeIdx_lt {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) : i < D.nodesCount := by
  unfold Descriptor.node? at hn
  split at hn
  · assumption
  · cases hn

/-- No node of a valid descriptor has kind 0: the builder gives no `Info` for it. -/
def NoKindZero (D : Descriptor) : Prop := ∀ e n, D.node? e = some n → n.kind ≠ 0

theorem kind_ne_zero (m : Memory) (d : Nat) (hv : DescriptorValid m d) : NoKindZero (descriptorAt m d) := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  intro e n hn h0
  obtain ⟨n', x, hn', hx, _⟩ := hN e (nodeIdx_lt hn)
  rw [hn] at hn'; cases hn'
  have : Builder.info (descriptorAt m d) ((descriptorAt m d).nodesCount + 1) e = some x := hx
  simp [Builder.info, hn, h0, kindBoolean, kindUint, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at this

/-- The stored depth of a node is `SSZ_DEPTH_SPINE` exactly when its `chunks` is `SSZ_CHUNKS_SPINE`
(a node of any other kind of type has `chunks` at most 2^63). -/
def SpineOk (D : Descriptor) : Prop :=
  ∀ e n, D.node? e = some n → (depthFor n.chunks = depthSpine ↔ n.chunks = chunksSpine)

theorem spineOk (m : Memory) (d : Nat) (hv : DescriptorValid m d) : SpineOk (descriptorAt m d) := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  intro e n hn
  obtain ⟨n', x, hn', hx, _, _, _, _, _, _, _, _, _, hbd, _⟩ := hN e (nodeIdx_lt hn)
  rw [hn] at hn'; cases hn'
  constructor
  · intro h
    by_cases hc : n.chunks = chunksSpine
    · exact hc
    · have h63 := hbd hc
      have := depthFor_le_of_le_two_pow (leafCount := n.chunks) (depth := 63) h63
      unfold depthSpine at h; omega
  · intro h; rw [h]; exact depthFor_chunksSpine

/-- The container case of the prologue: label 40 goes to label 41 on depth 64. -/
theorem vlContainer_eq (D : Descriptor) (hs : SpineOk D) (i addr : Nat) :
    vlContainer D (vlPrologue (depthFor ((D.node? i).getD default).chunks)) i addr =
      fieldsLevel D (depthFor ((D.node? i).getD default).chunks) i addr := by
  unfold vlContainer fieldsLevel
  dsimp only [vlPrologue]
  cases hn : D.node? i with
  | none =>
    simp [show (default : TypeNode).chunks = 0 from rfl, depthFor, chunksSpine, depthSpine, vlFields]
  | some n =>
    simp only [Option.getD_some]
    by_cases hc : n.chunks = chunksSpine
    · have hd : depthFor n.chunks = depthSpine := (hs i n hn).2 hc
      simp only [vlPrologue, hd, ↓reduceIte]; simp only [hc, ↓reduceIte]; rfl
    · have hd : ¬ depthFor n.chunks = depthSpine := fun h => hc ((hs i n hn).1 h)
      simp only [vlPrologue, hd, ↓reduceIte]; simp only [hc, ↓reduceIte]; rfl

theorem vlElements_eq (D : Descriptor) (hk : NoKindZero D) (depth e start count mixin length : Nat) :
    vlElements D ⟨0, 0, 0, 0, 0, depth, mixin, length, 0, 0⟩ e start count =
      elementsLevel D depth e start count mixin length := by
  unfold vlElements elementsLevel
  cases he : D.node? e with
  | none => simp [show (default : TypeNode).sszSize = 0 from rfl]
  | some en =>
    have hk0 := hk e en he
    simp only [Option.getD_some]
    by_cases hs : en.sszSize = 0
    · simp [hs]
    · have hb : (en.kind ≤ kindBoolean) = (Descriptor.isBasicKind en.kind = true) := by
        apply propext
        unfold Descriptor.isBasicKind kindBoolean kindUint
        constructor
        · intro h; simp; omega
        · intro h; simp at h; omega
      simp only [hs, if_false, ne_eq, not_false_eq_true, true_and]
      by_cases hbk : Descriptor.isBasicKind en.kind = true
      · rw [if_pos (by rw [hb]; exact hbk), if_pos hbk]; rfl
      · rw [if_neg (by rw [hb]; exact hbk), if_neg hbk]; simp only [if_true]

theorem vlPart_eq (D : Descriptor) (hk : NoKindZero D) (hs : SpineOk D) (i part count : Nat) :
    vlPart D (vlPrologue (depthFor ((D.node? i).getD default).chunks)) i part count =
      partLevel D (depthFor ((D.node? i).getD default).chunks) i part count := by
  generalize hdp : depthFor ((D.node? i).getD default).chunks = depth at *
  unfold vlPart partLevel
  dsimp only [vlPrologue]
  split
  · rw [← hdp]; exact vlContainer_eq D hs i part
  split
  · rfl
  split
  · rfl
  split
  · exact vlElements_eq D hk depth _ part count 1 count
  · exact vlElements_eq D hk depth _ part count 0 0

/-- The branch-level reference of `ssz_value_level` is `valueLevel`. -/
theorem valueLevelWalk_eq (D : Descriptor) (hk : NoKindZero D) (hs : SpineOk D) (m : Memory) (i : Nat)
    (s : SlotRef) : valueLevelWalk D m i s = valueLevel D m i s := by
  unfold valueLevelWalk valueLevel
  dsimp only
  simp only [levelDepth_eq]
  split
  · split
    · exact vlContainer_eq D hs i _
    · exact vlPart_eq D hk hs i _ _
  · split
    · rename_i h; rw [if_neg (by simpa using h)]; exact vlPart_eq D hk hs i _ _
    · split
      · exact vlContainer_eq D hs i _
      split
      · exact vlElements_eq D hk _ _ _ _ 0 0
      · rfl

theorem walkScan_eq (m : Memory) (target : Nat) :
    ∀ n i v, target - i = n → i ≤ target → walkScan m target i v = (target, walkFrom m (target - i) v)
  | 0, i, v, hn, hi => by
    rw [walkScan, if_neg (by omega), show target - i = 0 by omega, show i = target by omega]; rfl
  | n + 1, i, v, hn, hi => by
    rw [walkScan, if_pos (by omega), walkScan_eq m target n (i + 1) _ (by omega) (by omega),
      show target - i = (target - (i + 1)) + 1 by omega]
    rfl

/-- The branch-level reference of `ssz_child_level` is `childLevel`. -/
theorem childLevelWalk_eq (D : Descriptor) (hk : NoKindZero D) (hs : SpineOk D) (m : Memory) (L : Level)
    (index : Nat) : childLevelWalk D m L index = childLevel D m L index := by
  unfold childLevelWalk childLevel
  dsimp only
  split
  · simp only [valueLevelWalk_eq D hk hs]
  split
  · by_cases h : index < L.walkI
    · simp only [h, if_true, show ¬L.walkI ≤ index by omega, if_false]
      rw [walkScan_eq m index _ 0 L.b rfl (by omega)]; simp only [valueLevelWalk_eq D hk hs]
    · simp only [h, if_false, show L.walkI ≤ index by omega, if_true]
      rw [walkScan_eq m index _ L.walkI L.walkV rfl (by omega)]; simp only [valueLevelWalk_eq D hk hs]
  split
  · rcases D.positionField ((D.node? (D.nodeIndex L.a)).getD default) index with _ | f
    · rfl
    · simp only [valueLevelWalk_eq D hk hs]
  · simp only [valueLevelWalk_eq D hk hs]

end Ssz.Proofs.Reference.ValueLevelWalk

namespace Ssz.Proofs.Reference.ValueLevelWalk.ValueLevel

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.ValueLevel

/-- The contract result of `ssz_value_level` through the branch-level reference. -/
theorem result_iff_walk (m : Memory) (a : Args) (status : Nat) (m' : Memory) (he : spec.entry m a) :
    spec.result m a status m' ↔
      status = Status.OK ∧ HoldsLevel m' a.level (valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a)) := by
  have hk := kind_ne_zero m a.desc he.1.1
  have hs := spineOk m a.desc he.1.1
  show result m a status m' ↔ _
  unfold result
  rw [valueLevelWalk_eq (D m a) hk hs]

end Ssz.Proofs.Reference.ValueLevelWalk.ValueLevel

namespace Ssz.Proofs.Reference.ValueLevelWalk.ChildLevel

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.ChildLevel

/-- The contract result of `ssz_child_level` through the branch-level reference. -/
theorem result_iff_walk (m : Memory) (a : Args) (status : Nat) (m' : Memory) (he : spec.entry m a) :
    spec.result m a status m' ↔
      let r := childLevelWalk (D m a) m (L m a) (idx m a)
      (childGap (D m a) (L m a) (idx m a) = true →
        status = Status.PATH_INTO_GAP ∧ (∀ p, Within a.child levelSize p → m' p = m p) ∧
          HoldsU64 m' (a.level + 64) r.2.1 ∧ HoldsU64 m' (a.level + 72) r.2.2) ∧
      (childGap (D m a) (L m a) (idx m a) = false →
        status = Status.OK ∧ HoldsLevel m' a.child r.1 ∧
          HoldsU64 m' (a.level + 64) r.2.1 ∧ HoldsU64 m' (a.level + 72) r.2.2) := by
  have hk := kind_ne_zero m a.desc he.1.1
  have hs := spineOk m a.desc he.1.1
  show result m a status m' ↔ _
  unfold result
  rw [childLevelWalk_eq (D m a) hk hs]

end Ssz.Proofs.Reference.ValueLevelWalk.ChildLevel
