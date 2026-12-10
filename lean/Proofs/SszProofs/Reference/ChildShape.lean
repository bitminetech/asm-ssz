import SszProofs.Reference.ChildPositions

/-!
The shape of a level that is not packed: a container's fields, or the composite
elements of a vector or list. From it:
- `child_isNodeAddr`: the node that `ssz_child_level` passes to `ssz_value_level` is a
  `TypeNode` address (`IsNodeAddr`) whose node number is the child's node;
- `child_work`: the child's work area plus 8 + 96 bytes fits in the leaf's work area
  (`leafWorkNeed`), as merkleization.md, Type `Work`, lays it out.
-/
namespace Ssz.Proofs.Reference.ChildShape

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerklePart Ssz.Proofs.Reference.MerkleFixed
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleVar Ssz.Proofs.Reference.ChildBuild
  Ssz.Proofs.Reference.ChildRead Ssz.Proofs.Reference.ChildSlot Ssz.Proofs.Reference.ChildFields
  Ssz.Proofs.Reference.ChildMain Ssz.Proofs.Reference.ChildPositions Ssz.Contract.L0

/-- A level that is not packed and not in POSITIONS mode: the fields of container node `i`, or the
composite elements of vector or list node `i`. A level in POSITIONS mode has `PosShape`. -/
def Shape (D : Descriptor) (i : Nat) (W : Level) : Prop :=
  ∃ n, D.node? i = some n ∧
    ((n.kind = kindContainer ∧ W.mode = modeFields ∧ W.a = D.nodeAddr i ∧ W.count = n.length) ∨
      ((n.kind = kindVector ∨ n.kind = kindList) ∧ (W.mode = modeFixed ∨ W.mode = modeVariable) ∧
        W.a = D.nodeAddr n.element ∧ ∃ en, D.node? n.element = some en ∧ Descriptor.isBasicKind en.kind = false))

theorem elements_shape (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList) (depth start cnt mix len : Nat)
    (hmode : (elementsLevel D depth n.element start cnt mix len).mode ≠ modePacked) :
    Shape D i (elementsLevel D depth n.element start cnt mix len) := by
  obtain ⟨n', _, hn', _, _, _, _, _, _, _, hseq, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨en, hen⟩ := MerkleLinks.node_some D n.element (hseq hk).2
  refine ⟨n, hn, Or.inr ⟨hk, ?_⟩⟩
  unfold elementsLevel at hmode ⊢
  simp only [hen, Option.getD_some] at hmode ⊢
  by_cases hb : en.sszSize ≠ 0 ∧ Descriptor.isBasicKind en.kind = true
  · rw [if_pos hb] at hmode; exact absurd rfl hmode
  rw [if_neg hb]
  have hnb : Descriptor.isBasicKind en.kind = false := by
    cases h : Descriptor.isBasicKind en.kind
    · rfl
    · exact absurd ⟨basic_ssz_ne D hN _ en hen h, h⟩ hb
  by_cases hs : en.sszSize ≠ 0
  · rw [if_pos hs]; exact ⟨Or.inl rfl, rfl, en, (by first | exact hen | rfl), hnb⟩
  · rw [if_neg hs]; exact ⟨Or.inr rfl, rfl, en, (by first | exact hen | rfl), hnb⟩

theorem part_shape (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindByteList ∨ n.kind = kindBitList ∨ n.kind = kindVector ∨ n.kind = kindList ∨
      n.kind = kindContainer) (hsp : NonSpine D i) (depth a cnt : Nat)
    (hmode : (partLevel D depth i a cnt).mode ≠ modePacked) :
    Shape D i (partLevel D depth i a cnt) := by
  rw [partLevel_eq D depth i a cnt n hn] at hmode ⊢
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9, fieldsLevel_count D depth i a n hn (hsp n hn k9)]
    exact ⟨n, hn, Or.inl ⟨k9, rfl, rfl, rfl⟩⟩
  rw [if_neg k9] at hmode ⊢
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4] at hmode; exact absurd rfl hmode
  by_cases k6 : n.kind = kindBitList
  · rw [if_neg k4, if_pos k6] at hmode; exact absurd rfl hmode
  rw [if_neg k4, if_neg k6] at hmode ⊢
  have k7 : n.kind = kindVector ∨ n.kind = kindList := by
    rcases hk with h | h | h | h | h
    · exact absurd h k4
    · exact absurd h k6
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h k9
  split at hmode
  · rw [if_pos (by assumption)]; exact elements_shape D hN i n hn k7 _ _ _ _ _ hmode
  · rw [if_neg (by assumption)]; exact elements_shape D hN i n hn k7 _ _ _ _ _ hmode

theorem var_part (D : Descriptor) (m : Memory) (r i v s : Nat) (x : Value) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind ≠ kindContainer) (h : readVar D m r i v s = some x) :
    ∃ r' a cap cnt y, readPart D m r' i a cap cnt = some y := by
  cases r with
  | zero => simp [readVar] at h
  | succ r =>
  rw [readVar, hn] at h
  simp only [Option.bind_some, bind, pure] at h
  split at h; · cases h
  try (rw [if_neg hk] at h)
  split at h
  · exact ⟨_, _, _, _, _, h⟩
  · cases h

/-- The shape of a level in POSITIONS mode: the progressive container node `i` (`PosShape` in
`ChildPositions`). -/
theorem level_posShape (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef)
    (hmp : (valueLevel D m i s).mode = modePositions) : ∃ n, D.node? i = some n ∧ n.kind = kindContainer ∧
      n.chunks = chunksSpine ∧ (valueLevel D m i s).a = D.nodeAddr i ∧
      (valueLevel D m i s).count = D.lastPosition n + 1 := by
  obtain ⟨st, hk, he⟩ := valueLevel_positions_aux hmp
  obtain ⟨n, hn, hkn⟩ := node_getD_kind hk
  have hmf : (fieldsLevel D (depthFor (((D.node? i).getD default).chunks)) i st).mode = modePositions := by
    rw [← he]; exact hmp
  have hs := fieldsLevel_mode_pos hmf
  rw [hn, Option.getD_some] at hs he
  rw [fieldsLevel_spine hn hs] at he
  exact ⟨n, hn, hkn, hs, by rw [he], by rw [he]⟩

/-- Every valid slot whose level is not packed has that shape. -/
theorem level_shape (D : Descriptor) (m : Memory) (hN : AllValid D) (i : Nat) (s : SlotRef)
    (hs : SlotValid D m i s) (hmode : (valueLevel D m i s).mode ≠ modePacked)
    (hmp : (valueLevel D m i s).mode ≠ modePositions) : Shape D i (valueLevel D m i s) := by
  have hnsp : NonSpine D i := nonSpine_of_mode D m i s hmp
  obtain ⟨hi, hsome, _, _⟩ := hs
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  obtain ⟨p, b, form⟩ := s
  unfold slotValue at hsome
  rw [hn] at hsome
  simp only at hsome
  by_cases hf : form = formPlace
  · subst hf
    rw [if_pos rfl] at hsome
    by_cases hsz : n.sszSize ≠ 0
    · rw [valueLevel_place D m i p b n hn hsz] at hmode ⊢
      by_cases k9 : n.kind = kindContainer
      · rw [if_pos k9, fieldsLevel_count D _ i p n hn (hnsp n hn k9)]
        exact ⟨n, hn, Or.inl ⟨k9, rfl, rfl, rfl⟩⟩
      rw [if_neg k9] at hmode ⊢
      by_cases k7 : n.kind = kindVector
      · rw [if_pos k7] at hmode ⊢; exact elements_shape D hN i n hn (Or.inl k7) _ _ _ _ _ hmode
      · rw [if_neg k7] at hmode; exact absurd rfl hmode
    · rw [if_neg hsz] at hsome
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      have hW : valueLevel D m i ⟨p, b, formPlace⟩ =
          partLevel D (depthFor n.chunks) i (b + partOffset m p) (partCount m p) := by
        simp [valueLevel, hn, show n.sszSize = 0 by omega]
      rw [hW] at hmode ⊢
      exact part_shape D hN i n hn (part_kind D m _ _ _ _ _ _ n hn hx).2 hnsp _ _ _ hmode
  · rw [if_neg hf] at hsome
    split at hsome
    rotate_left; · simp at hsome
    split at hsome
    rotate_left; · simp at hsome
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    rw [MerkleVar.valueLevel_top D m i p b form n hn hf] at hmode ⊢
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9, fieldsLevel_count D _ i p n hn (hnsp n hn k9)]
      exact ⟨n, hn, Or.inl ⟨k9, rfl, rfl, rfl⟩⟩
    rw [if_neg k9] at hmode ⊢
    obtain ⟨_, _, _, _, y, hy⟩ := var_part D m _ i p _ x n hn k9 hx
    exact part_shape D hN i n hn (part_kind D m _ _ _ _ _ _ n hn hy).2 hnsp _ _ _ hmode

/-- The node `ssz_child_level` passes to `ssz_value_level`: `level.a` for elements, and
the node of field `k` for a container, is the `TypeNode` address of the child's node. -/
theorem child_isNodeAddr (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hmp : L.mode ≠ modePositions)
    (hk : k < L.count) :
    let D := descriptorAt m d
    let c := (childSlot D m L k).1
    D.IsNodeAddr (D.nodeAddr c) ∧ D.nodeIndex (D.nodeAddr c) = c ∧
      (L.mode = modeFixed ∨ L.mode = modeVariable → L.a = D.nodeAddr c) := by
  obtain ⟨_, ⟨hc, _, _, _⟩, _⟩ := ChildMain.child_slot m d i s L k hv hL hmode hmp hk
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  intro D c
  refine ⟨⟨c, hc, rfl⟩, nodeIndex_nodeAddr D c, ?_⟩
  intro hfv
  obtain ⟨hs, hw⟩ := hL
  have hm' : (valueLevel D m i s).mode = L.mode ∧ (valueLevel D m i s).a = L.a := by
    rcases hw with rfl | ⟨_, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have hmW : (valueLevel D m i s).mode ≠ modePacked := by rw [hm'.1]; exact hmode
  have hmpW : (valueLevel D m i s).mode ≠ modePositions := by rw [hm'.1]; exact hmp
  obtain ⟨n, hn, hsh⟩ := level_shape D m hN i s hs hmW hmpW
  rcases hsh with ⟨_, hmf, _, _⟩ | ⟨_, _, ha, _⟩
  · rw [hm'.1] at hmf; rw [hmf] at hfv; rcases hfv with h | h <;> exact absurd h (by decide)
  · have hca : c = D.nodeIndex L.a := by
      show (childSlot D m L k).1 = _
      rcases hfv with h | h
      · rw [childSlot_fixed D m L k h]
      · rw [childSlot_var D m L k h]
    rw [hca, ← hm'.2, ha, nodeIndex_nodeAddr]

/-! ## Work areas -/

theorem foldl_max_ge : ∀ (l : List Nat) (acc : Nat), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc
  | [], acc => ⟨Nat.le_refl _, fun x hx => by simp at hx⟩
  | y :: l, acc => by
    obtain ⟨h1, h2⟩ := foldl_max_ge l (max acc y)
    simp only [List.foldl_cons]
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx

theorem workNeed_of (D : Descriptor) (j : Nat) (y : Builder.Info) (hy : Builder.info D D.nodesCount j = some y) :
    workNeed D j = y.work := by
  unfold workNeed
  rw [show D.fuel = D.nodesCount + 1 from rfl, info_mono D _ j y hy]
  rfl

/-- The leaf's work area of node `i` with child works `ws`, one of which is `w`. -/
theorem leaf_need (D : Descriptor) (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (x : Builder.Info)
    (hx : Builder.info D D.fuel i = some x) (hc : n.chunks = x.chunks) (ws : List Nat)
    (hw : x.work = Builder.work x.chunks ws) (w : Nat) (hm : w ∈ ws) :
    w + 8 + levelSize ≤ leafWorkNeed D i := by
  unfold leafWorkNeed workNeed
  rw [hx, hn]
  simp only [Option.map_some, Option.getD_some]
  rw [hw, hc]
  unfold Builder.work
  have hne : ws.isEmpty = false := by cases ws with | nil => simp at hm | cons _ _ => rfl
  rw [hne]
  have := (foldl_max_ge ws 0).2 w hm
  simp only [Bool.false_eq_true, if_false, levelSize, Builder.levelSize]
  omega

/-- The work area of the node of field record `k` of container `i` fits in the leaf's work area of
`i` (progressive container or not). -/
theorem record_work (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (k9 : n.kind = kindContainer) (fs : List TypeField) (hfs : D.fieldsOf n = some fs) (k : Nat)
    (hkf : k < fs.length) : workNeed D fs[k].node + 8 + levelSize ≤ leafWorkNeed D i := by
  obtain ⟨n', x, hn', hx, _, _, _, _, hc, _, _, _, _⟩ := hN i (node_lt hn)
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
  have hyk := higet k hkf (by omega)
  rw [workNeed_of D _ _ hyk]
  generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx'
  obtain ⟨recs, at_, sz, lg⟩ := cf
  simp only at hx'
  have hki : k < infos.length := by omega
  have hmem : (infos[k]'hki).work ∈ infos.map (·.work) := List.mem_map.mpr ⟨_, List.getElem_mem hki, rfl⟩
  (try split at hx') <;> (try split at hx') <;> (try split at hx') <;>
    (cases hx'; exact leaf_need D i n hn _ hx hc (infos.map (·.work)) (by simp only [Builder.finish]) _ hmem)

/-- The child's work area plus a size header and the child `Level` fits in the leaf's
work area: what `ssz_level_leaf` needs to meet the `Work` entry of `ssz_level_root`. -/
theorem child_work (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hmp : L.mode ≠ modePositions)
    (hk : k < L.count) :
    workNeed (descriptorAt m d) (childSlot (descriptorAt m d) m L k).1 + 8 + levelSize ≤
      leafWorkNeed (descriptorAt m d) i := by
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
    exact record_work D hN i n hn k9 fs hfs k hkf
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
    simp only [hen, he, bind, Option.bind_some, pure, hnb, Bool.false_eq_true, if_false] at hx'
    rw [workNeed_of D _ _ he]
    (try split at hx') <;> (try split at hx') <;> (try split at hx') <;>
      (cases hx'; exact leaf_need D i n hn _ hx hc [e.work] (by simp only [Builder.finish, Bool.false_eq_true, if_false]) _ (List.mem_singleton.mpr rfl))

/-- `child_isNodeAddr` for every level that is not packed and every leaf that is not a gap. -/
theorem child_isNodeAddr_any (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    let D := descriptorAt m d
    let c := (childSlot D m L k).1
    D.IsNodeAddr (D.nodeAddr c) ∧ D.nodeIndex (D.nodeAddr c) = c ∧
      (L.mode = modeFixed ∨ L.mode = modeVariable → L.a = D.nodeAddr c) := by
  by_cases hp : L.mode = modePositions
  · obtain ⟨_, ⟨hc, _, _, _⟩, _⟩ := ChildPositions.child_slot_any m d i s L k hv hL hmode hk hgap
    intro D c
    refine ⟨⟨c, hc, rfl⟩, nodeIndex_nodeAddr D c, ?_⟩
    intro hfv
    rcases hfv with h | h <;> exact absurd (hp.symm.trans h) (by decide)
  · exact child_isNodeAddr m d i s L k hv hL hmode hp hk

/-- `child_work` for every level that is not packed and every leaf that is not a gap. -/
theorem child_work_any (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    workNeed (descriptorAt m d) (childSlot (descriptorAt m d) m L k).1 + 8 + levelSize ≤
      leafWorkNeed (descriptorAt m d) i := by
  by_cases hp : L.mode = modePositions
  · obtain ⟨f, hf⟩ := positionField_of_not_gap _ L k hp hgap
    rw [childSlot_pos _ m L k hp f hf]
    obtain ⟨n, fs, r, hr, hn, hco, -, hfs, -, hfeq, -, -⟩ := ChildPositions.pos_record m d i s L k f hv hL hp hf
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
    show workNeed (descriptorAt m d) f.node + 8 + levelSize ≤ leafWorkNeed (descriptorAt m d) i
    rw [hfeq]
    exact record_work _ hN i n hn hco fs hfs r hr
  · exact child_work m d i s L k hv hL hmode hp hk

/-- The leaf's work area of node `i` holds a size header and a child `Level` for every leaf of a level
that is not packed, a gap included (a container has at least one field, whose work is counted). -/
theorem leaf_room (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count) :
    8 + levelSize ≤ leafWorkNeed (descriptorAt m d) i := by
  by_cases hp : L.mode = modePositions
  · obtain ⟨hs, hw⟩ := hL
    have hLw : L = valueLevel (descriptorAt m d) m i s := by
      rcases hw with h | ⟨h1, _, _, h⟩
      · exact h
      · exfalso
        subst h
        exact absurd (h1.symm.trans hp) (by decide)
    have hmv : (valueLevel (descriptorAt m d) m i s).mode = modePositions := by rw [← hLw]; exact hp
    obtain ⟨n, hn, hco, _⟩ := level_posShape (descriptorAt m d) m i s hmv
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
    obtain ⟨n', x, hn', _, _, _, _, _, _, _, _, hcont, _⟩ := hN i (node_lt hn)
    rw [hn] at hn'; cases hn'
    obtain ⟨hle, fs, hfs, _⟩ := hcont hco
    have hl0 := (Descriptor.NodeValid.container_fields (hN i (node_lt hn)) hn hco).1
    have hfl := fieldsOf_length (descriptorAt m d) n fs hfs
    have := record_work (descriptorAt m d) hN i n hn hco fs hfs 0 (by omega)
    omega
  · have hgap := childGap_of_ne (descriptorAt m d) L k hp
    have := child_work_any m d i s L k hv hL hmode hk hgap
    omega

end Ssz.Proofs.Reference.ChildShape
