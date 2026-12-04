import SszProofs.Reference.ChildShape
import SszProofs.Reference.CallSiteProgressiveMeasure

/-!
Call-site lemmas, part 6a: the measures of the recursion
`ssz_level_leaf` → `ssz_level_root` → `ssz_subtree_root` → `ssz_level_leaf`.

Each of the three contracts carries the ghost node number `node` of the value its level
describes. Along `ssz_level_root` → `ssz_subtree_root` → `ssz_level_leaf` the node stays
the same; along `ssz_level_leaf` → `ssz_level_root` it becomes the child node
`(childSlot D m L k).1`. Two node measures strictly decrease along that edge:

- `workNeed D i` (the work area of node `i`): `child_workNeed_lt`;
- `levelsOf D i` (the builder's `levels` of node `i`, the nesting depth): `child_levels_lt`.

`rank` orders the three functions within one node; `measure D i r := 3 × workNeed D i + rank r`
strictly decreases along all three edges (`measure_root_sub`, `measure_sub_leaf`,
`measure_leaf_root`), so the ISA proofs can run one strong induction on it.
-/
namespace Ssz.Proofs.Reference.CallSite.Measure

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerklePart Ssz.Proofs.Reference.MerkleFixed
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleVar Ssz.Proofs.Reference.ChildBuild
  Ssz.Proofs.Reference.ChildRead Ssz.Proofs.Reference.ChildSlot Ssz.Proofs.Reference.ChildFields
  Ssz.Proofs.Reference.ChildShape Ssz.Contract.L0

/-- The builder's `levels` of node `i`: 1 plus the most `levels` of its children. -/
def levelsOf (D : Descriptor) (i : Nat) : Nat := ((Builder.info D D.fuel i).map (·.levels)).getD 0

theorem levelsOf_of (D : Descriptor) (j : Nat) (y : Builder.Info) (hy : Builder.info D D.nodesCount j = some y) :
    levelsOf D j = y.levels := by
  unfold levelsOf
  rw [show D.fuel = D.nodesCount + 1 from rfl, info_mono D _ j y hy]
  rfl

/-- One of the child `levels` of node `i` is below its `levels`. -/
theorem levels_lt (D : Descriptor) (i : Nat) (x : Builder.Info) (hx : Builder.info D D.fuel i = some x)
    (ls : List Nat) (hl : x.levels = 1 + ls.foldl max 0) (l : Nat) (hm : l ∈ ls) : l + 1 ≤ levelsOf D i := by
  unfold levelsOf
  rw [hx]
  simp only [Option.map_some, Option.getD_some]
  have := (foldl_max_ge ls 0).2 l hm
  omega

/-- The node of field record `r` of container node `i` has fewer `levels` than `i` (a container, progressive
or not). -/
theorem field_levels_lt (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (k9 : n.kind = kindContainer) (fs : List TypeField) (hfs : D.fieldsOf n = some fs) (r : Nat)
    (hrf : r < fs.length) : levelsOf D fs[r].node + 1 ≤ levelsOf D i := by
  obtain ⟨n', x, hn', hx, _, _, _, _, hc, _, _, hcont, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (Or.inr (Or.inr k9))
  have k7 : ¬(n.kind = kindVector ∨ n.kind = kindList) := by rw [k9]; decide
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_neg k7, if_pos k9] at hx'
  simp only [hfs, bind, Option.bind_some] at hx'
  split at hx'; · cases hx'
  cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
  | none => simp [hinf] at hx'
  | some infos =>
  simp only [hinf, Option.bind_some, pure] at hx'
  obtain ⟨hil, higet⟩ := option_mapM_spec _ _ infos hinf
  have hyk := higet r hrf (by omega)
  rw [levelsOf_of D _ _ hyk]
  generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx'
  obtain ⟨recs, at_, sz, lg⟩ := cf
  simp only at hx'
  have hki : r < infos.length := by omega
  have hmem : (infos[r]'hki).levels ∈ infos.map (·.levels) := List.mem_map.mpr ⟨_, List.getElem_mem hki, rfl⟩
  split at hx' <;> (cases hx'; exact levels_lt D i _ hx (infos.map (·.levels)) (by simp only [Builder.finish]) _ hmem)

/-- The child of a leaf of a level that is not packed (and not a gap) has fewer `levels` than its parent. -/
theorem child_levels_lt (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    levelsOf (descriptorAt m d) (childSlot (descriptorAt m d) m L k).1 + 1 ≤ levelsOf (descriptorAt m d) i := by
  by_cases hmp : L.mode = modePositions
  · -- A progressive container: the child is the field record `r` that holds the position.
    obtain ⟨f, hf⟩ := ChildSlot.positionField_of_not_gap (descriptorAt m d) L k hmp hgap
    rw [ChildSlot.childSlot_pos _ m L k hmp f hf]
    obtain ⟨n, fs, r, hr', hn, hco, -, hfs, -, hfeq, -, -⟩ := ChildPositions.pos_record m d i s L k f hv hL hmp hf
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
    show levelsOf _ f.node + 1 ≤ _
    rw [hfeq]
    exact field_levels_lt _ hN i n hn hco fs hfs r hr'
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  generalize descriptorAt m d = D at hN hL ⊢
  obtain ⟨hs, hw⟩ := hL
  have hm' : (valueLevel D m i s).mode = L.mode ∧ (valueLevel D m i s).a = L.a ∧
      (valueLevel D m i s).count = L.count ∧ childSlot D m L k = childSlot D m (valueLevel D m i s) k := by
    rcases hw with rfl | ⟨_, _, _, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, by unfold childSlot; rfl⟩
  rw [hm'.2.2.2]
  rw [← hm'.1] at hmode hmp
  rw [← hm'.2.2.1] at hk
  obtain ⟨n, hn, hsh⟩ := level_shape D m hN i s hs hmode hmp
  generalize valueLevel D m i s = W at hmode hk hsh ⊢
  obtain ⟨n', x, hn', hx, _, _, _, _, hc, _, _, hcont, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  rcases hsh with ⟨k9, hmf, ha, hcnt⟩ | ⟨k7, hmfv, ha, en, hen, hnb⟩
  · obtain ⟨_, fs, hfs, _, _⟩ := hcont k9
    have hfl := fieldsOf_length D n fs hfs
    have hkf : k < fs.length := by omega
    have hcs : (childSlot D m W k).1 = fs[k].node := by
      rw [childSlot_fields D m W k hmf]
      simp only [ha, nodeIndex_nodeAddr, hn, Option.getD_some]
      rw [fieldsOf_get D n fs hfs k hkf]
    rw [hcs]
    exact field_levels_lt D hN i n hn k9 fs hfs k hkf
  · have hcs : (childSlot D m W k).1 = n.element := by
      rcases hmfv with h | h
      · rw [childSlot_fixed D m W k h, ha, nodeIndex_nodeAddr]
      · rw [childSlot_var D m W k h, ha, nodeIndex_nodeAddr]
    rw [hcs]
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (k7.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h)))
    rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos k7] at hx'
    cases he : Builder.info D D.nodesCount n.element with
    | none => simp [hen, he, bind] at hx'
    | some e =>
    simp only [hen, he, bind, Option.bind_some, pure, hnb] at hx'
    rw [levelsOf_of D _ _ he]
    split at hx' <;> (cases hx'; exact levels_lt D i _ hx [e.levels] (by simp only [Builder.finish]) _ (List.mem_singleton.mpr rfl))

/-- The child of a leaf of a level that is not packed (and not a gap) needs a smaller work area. -/
theorem child_workNeed_lt (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    workNeed (descriptorAt m d) (childSlot (descriptorAt m d) m L k).1 + 1 ≤ workNeed (descriptorAt m d) i := by
  have h := ChildShape.child_work_any m d i s L k hv hL hmode hk hgap
  unfold leafWorkNeed at h
  unfold levelSize at h
  omega

/-! ## The joint measure -/

/-- The three recursive functions, in the order the recursion runs inside one node. -/
inductive Fn where
  | leaf
  | subtree
  | root

def rank : Fn → Nat
  | .leaf => 0
  | .subtree => 1
  | .root => 2

/-- The measure of a call of function `f` on a level of node `i`. -/
def measure (D : Descriptor) (i : Nat) (f : Fn) : Nat := 3 * workNeed D i + rank f

theorem measure_root_sub (D : Descriptor) (i : Nat) : measure D i .subtree < measure D i .root := by
  simp only [measure, rank]; omega

theorem measure_sub_leaf (D : Descriptor) (i : Nat) : measure D i .leaf < measure D i .subtree := by
  simp only [measure, rank]; omega

/-- `ssz_level_leaf` → `ssz_level_root`: the measure strictly decreases. -/
theorem measure_leaf_root (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    measure (descriptorAt m d) (childSlot (descriptorAt m d) m L k).1 .root < measure (descriptorAt m d) i .leaf := by
  have h := child_workNeed_lt m d i s L k hv hL hmode hk hgap
  simp only [measure, rank]; omega

/-- `ssz_level_leaf` → `ssz_level_root`, in the four function measure of the recursion with
`ssz_progressive_root` (`CallSite.MeasureP.measure4`); the leaf is not a gap. The other edges are
`MeasureP.measure4_root_prog`, `measure4_prog_sub`, `measure4_root_sub`, `measure4_sub_leaf`. -/
theorem measure4_leaf_root (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    MeasureP.measure4 (descriptorAt m d) (childSlot (descriptorAt m d) m L k).1 .root <
      MeasureP.measure4 (descriptorAt m d) i .leaf :=
  MeasureP.measure4_leaf_root _ (child_workNeed_lt m d i s L k hv hL hmode hk hgap)

end Ssz.Proofs.Reference.CallSite.Measure
