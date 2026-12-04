import SszProofs.Reference.ChildRead

/-!
The slot of a child value, as `ssz_child_level` and the encode and decode walks name
it, and the child slots of in-place values and of container values with a size
header: each is a valid slot whose bytes lie inside the parent's bytes.
-/
namespace Ssz.Proofs.Reference.ChildSlot

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerklePart Ssz.Proofs.Reference.MerkleFixed
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.ChildBuild Ssz.Proofs.Reference.ChildRead
  Ssz.Contract.L0

/-- The node and slot of leaf `k` of level `L`, as `ssz_child_level` passes them to
`ssz_value_level`: element `k` in place (`SSZ_MODE_FIXED`), nested value `k` of the
walk (`SSZ_MODE_VARIABLE`), field `k` of a container (`SSZ_MODE_FIELDS`), or the field of a
progressive container at layout position `k` (`SSZ_MODE_POSITIONS`; at a gap the slot is the
default field's and is never used, see `ChildPositions`). -/
def childSlot (D : Descriptor) (m : Memory) (L : Level) (k : Nat) : Nat × SlotRef :=
  if L.mode = modeFixed then (D.nodeIndex L.a, ⟨L.b + k * L.c, L.b + k * L.c, formPlace⟩)
  else if L.mode = modeVariable then (D.nodeIndex L.a, ⟨walkFrom m k L.b, walkFrom m k L.b, formNested⟩)
  else if L.mode = modePositions then
    let n := (D.node? (D.nodeIndex L.a)).getD default
    let f := (D.positionField n k).getD default
    (f.node, ⟨L.b + f.memOffset, L.b, formPlace⟩)
  else
    let n := (D.node? (D.nodeIndex L.a)).getD default
    let f := (D.field? (n.element + k)).getD default
    (f.node, ⟨L.b + f.memOffset, L.b, formPlace⟩)

/-- A slot is valid and its bytes lie in `[R0, R0 + R1)`. -/
def SlotOk (D : Descriptor) (m : Memory) (c : Nat × SlotRef) (R0 R1 : Nat) : Prop :=
  SlotValid D m c.1 c.2 ∧ ∀ q, slotSpan D m c.1 c.2 q → Within R0 R1 q

/-- The child slot of leaf `k` is valid and its bytes lie in `[R0, R0 + R1)`. -/
def ChildOk (D : Descriptor) (m : Memory) (L : Level) (k R0 R1 : Nat) : Prop :=
  SlotOk D m (childSlot D m L k) R0 R1

theorem childOk_mono (D : Descriptor) (m : Memory) (L : Level) (k R0 R1 S0 S1 : Nat)
    (h : ChildOk D m L k R0 R1) (hs : S0 ≤ R0) (he : R0 + R1 ≤ S0 + S1) : ChildOk D m L k S0 S1 :=
  ⟨h.1, fun q hq => by have := h.2 q hq; unfold Within at this ⊢; omega⟩

theorem childSlot_fixed (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modeFixed) :
    childSlot D m L k = (D.nodeIndex L.a, ⟨L.b + k * L.c, L.b + k * L.c, formPlace⟩) := by
  unfold childSlot; rw [if_pos hm]

theorem childSlot_var (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modeVariable) :
    childSlot D m L k = (D.nodeIndex L.a, ⟨walkFrom m k L.b, walkFrom m k L.b, formNested⟩) := by
  unfold childSlot; rw [if_neg (by rw [hm]; decide), if_pos hm]

theorem childSlot_positions (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modePositions) :
    childSlot D m L k =
      let n := (D.node? (D.nodeIndex L.a)).getD default
      let f := (D.positionField n k).getD default
      (f.node, ⟨L.b + f.memOffset, L.b, formPlace⟩) := by
  unfold childSlot; rw [if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide), if_pos hm]

theorem childSlot_fields (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modeFields) :
    childSlot D m L k =
      let n := (D.node? (D.nodeIndex L.a)).getD default
      let f := (D.field? (n.element + k)).getD default
      (f.node, ⟨L.b + f.memOffset, L.b, formPlace⟩) := by
  unfold childSlot
  rw [if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide)]

/-- A container node that is not progressive. -/
def NonSpine (D : Descriptor) (i : Nat) : Prop :=
  ∀ n, D.node? i = some n → n.kind = kindContainer → n.chunks ≠ chunksSpine

/-- A container node's level is always its fields level, whatever the slot. -/
theorem valueLevel_container (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindContainer) :
    ∃ st, valueLevel D m i s = fieldsLevel D (depthFor n.chunks) i st := by
  unfold valueLevel
  simp only [hn, Option.getD_some]
  by_cases h1 : s.form ≠ formPlace
  · rw [if_pos h1, if_pos hk]; exact ⟨_, rfl⟩
  · rw [if_neg h1]
    by_cases h2 : n.sszSize ≠ 0
    · rw [if_pos h2, if_pos hk]; exact ⟨_, rfl⟩
    · rw [if_neg h2]
      unfold partLevel
      simp only [hn, Option.getD_some, if_pos hk]
      exact ⟨_, rfl⟩

/-- A level that is not in POSITIONS mode is the level of a container that is not progressive. -/
theorem nonSpine_of_mode (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef)
    (hmp : (valueLevel D m i s).mode ≠ modePositions) : NonSpine D i := by
  intro n hn hk hs
  obtain ⟨st, h⟩ := valueLevel_container D m i s n hn hk
  rw [h] at hmp
  apply hmp
  simp [fieldsLevel, hn, hs, modePositions]

/-- A container's level is never packed. -/
theorem fieldsLevel_mode_ne_packed (D : Descriptor) (depth i start : Nat) :
    (fieldsLevel D depth i start).mode ≠ modePacked := by
  unfold fieldsLevel
  dsimp only
  split_ifs <;> simp [modePositions, modePacked, modeFields]

/-- In POSITIONS mode a leaf that is not a gap has a field at its position. -/
theorem positionField_of_not_gap (D : Descriptor) (L : Level) (k : Nat) (hm : L.mode = modePositions)
    (h : childGap D L k = false) :
    ∃ f, D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k = some f := by
  cases hf : D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k with
  | some f => exact ⟨f, rfl⟩
  | none =>
    exfalso
    unfold childGap at h
    rw [hf] at h
    simp [hm] at h

/-- A gap: the reference child is `emptyLevel`, and the walk fields stay. -/
theorem childLevel_gap (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (h : childGap D L k = true) :
    childLevel D m L k = (emptyLevel, L.walkI, L.walkV) := by
  unfold childGap at h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨hm, hn⟩ := h
  unfold childLevel
  rw [if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide), if_pos hm]
  simp only [hn]

/-- In POSITIONS mode the walk fields never move. -/
theorem childLevel_pos_walk (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modePositions) :
    (childLevel D m L k).2 = (L.walkI, L.walkV) := by
  unfold childLevel
  rw [if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide), if_pos hm]
  rcases hf : D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k with _ | f <;> simp [hf]

/-- The child of a field found by position. -/
theorem childLevel_pos (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modePositions)
    (f : TypeField) (hf : D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k = some f) :
    (childLevel D m L k).1 = valueLevel D m f.node ⟨L.b + f.memOffset, L.b, formPlace⟩ := by
  unfold childLevel
  rw [if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide), if_pos hm]
  simp only [hf]

/-- Outside `SSZ_MODE_VARIABLE` the walk fields stay (`SSZ_MODE_POSITIONS` included, at a gap too). -/
theorem childLevel_walk_ne (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode ≠ modeVariable) :
    (childLevel D m L k).2 = (L.walkI, L.walkV) := by
  by_cases hf : L.mode = modeFixed
  · unfold childLevel; rw [if_pos hf]
  by_cases hp : L.mode = modePositions
  · exact ChildSlot.childLevel_pos_walk D m L k hp
  · unfold childLevel; rw [if_neg hf, if_neg hm, if_neg hp]

/-- The child slot of leaf `k` in POSITIONS mode, for the field found at that position. -/
theorem childSlot_pos (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modePositions)
    (f : TypeField) (hf : D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k = some f) :
    childSlot D m L k = (f.node, ⟨L.b + f.memOffset, L.b, formPlace⟩) := by
  rw [childSlot_positions D m L k hm]
  simp only [hf, Option.getD_some]

/-- The child slot of field `k` of a container level at `start` (not progressive). -/
theorem childSlot_container (D : Descriptor) (m : Memory) (depth i start k : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hsp : n.chunks ≠ chunksSpine) (fs : List TypeField)
    (hfs : D.fieldsOf n = some fs) (hk : k < fs.length) :
    childSlot D m (fieldsLevel D depth i start) k = (fs[k].node, ⟨start + fs[k].memOffset, start, formPlace⟩) := by
  rw [fieldsLevel_count D depth i start n hn hsp, childSlot_fields D m _ k rfl]
  simp only [nodeIndex_nodeAddr, hn, Option.getD_some]
  rw [fieldsOf_get D n fs hfs k hk]

theorem mul_succ_le (k c n : Nat) (hk : k < n) : k * c + c ≤ n * c := by
  have := Nat.mul_le_mul_right c (show k + 1 ≤ n by omega)
  rw [Nat.succ_mul] at this
  exact this

/-! ## In-place values of fixed-size types -/

theorem fixed_child (D : Descriptor) (m : Memory) (hN : AllValid D) (r i p q : Nat) (x : Value)
    (hr : readFixed D m r i p = some x) (hrv : r ≤ valueFuel D) (n : TypeNode) (hn : D.node? i = some n)
    (hfit : p + n.memSize < 2 ^ 64) (hsp : n.kind = kindContainer → n.chunks ≠ chunksSpine) (k : Nat)
    (hmode : (valueLevel D m i ⟨p, q, formPlace⟩).mode ≠ modePacked)
    (hk : k < (valueLevel D m i ⟨p, q, formPlace⟩).count) :
    ChildOk D m (valueLevel D m i ⟨p, q, formPlace⟩) k p n.memSize := by
  cases r with
  | zero => simp [readFixed] at hr
  | succ r =>
  rw [readFixed_succ D m r i p n hn] at hr
  split at hr; · cases hr
  rename_i hs
  rw [valueLevel_place D m i p q n hn hs] at hmode hk ⊢
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9] at hmode hk ⊢
    have k1 : n.kind ≠ kindUint := by rw [k9]; decide
    have k2 : n.kind ≠ kindBoolean := by rw [k9]; decide
    have k3 : n.kind ≠ kindByteVector := by rw [k9]; decide
    have k5 : n.kind ≠ kindBitVector := by rw [k9]; decide
    have k7 : n.kind ≠ kindVector := by rw [k9]; decide
    rw [if_neg k1, if_neg k2, if_neg k3, if_neg k5, if_neg k7, if_pos k9] at hr
    cases hfs : D.fieldsOf n with
    | none => rw [hfs] at hr; cases hr
    | some fs =>
    rw [hfs, Option.bind_some] at hr
    cases hvs : fs.mapM (fun f => readFixed D m r f.node (p + f.memOffset)) with
    | none => rw [hvs] at hr; cases hr
    | some vs =>
    obtain ⟨hvl, hget⟩ := option_mapM_spec _ _ vs hvs
    have hfl := fieldsOf_length D n fs hfs
    rw [fieldsLevel_count D _ i p n hn (hsp k9)] at hk
    simp only at hk
    have hkf : k < fs.length := by omega
    have hrk := hget k hkf (by omega)
    obtain ⟨c, hc, hcs⟩ := readFixed_node D m r _ _ _ hrk
    have hb := (container_field D hN i n hn k9 fs hfs k hkf c hc).1 hs
    unfold ChildOk
    rw [childSlot_container D m _ i p k n hn (hsp k9) fs hfs hkf]
    obtain ⟨h1, h2⟩ := slot_placeFixed D m _ _ p c _ hc hcs (fixed_lift D m r _ _ _ _ (by omega) hrk)
      (by omega)
    exact ⟨h1, fun q' hq' => by have := h2 q' hq'; unfold Within at this ⊢; omega⟩
  rw [if_neg k9] at hmode hk ⊢
  by_cases k7 : n.kind = kindVector
  · rw [if_pos k7] at hmode hk ⊢
    have k1 : n.kind ≠ kindUint := by rw [k7]; decide
    have k2 : n.kind ≠ kindBoolean := by rw [k7]; decide
    have k3 : n.kind ≠ kindByteVector := by rw [k7]; decide
    have k5 : n.kind ≠ kindBitVector := by rw [k7]; decide
    rw [if_neg k1, if_neg k2, if_neg k3, if_neg k5, if_pos k7] at hr
    cases hen : D.node? n.element with
    | none => rw [hen] at hr; cases hr
    | some en =>
    rw [hen, Option.bind_some] at hr
    cases hvs : (List.range n.length).mapM (fun k => readFixed D m r n.element (p + k * en.memSize)) with
    | none => rw [hvs] at hr; cases hr
    | some vs =>
    obtain ⟨hvl, hget⟩ := option_mapM_spec _ _ vs hvs
    simp only [List.length_range] at hvl
    unfold elementsLevel at hmode hk ⊢
    simp only [hen, Option.getD_some] at hmode hk ⊢
    by_cases hb : en.sszSize ≠ 0 ∧ Descriptor.isBasicKind en.kind = true
    · rw [if_pos hb] at hmode; exact absurd rfl hmode
    rw [if_neg hb] at hk ⊢
    by_cases hes : en.sszSize ≠ 0
    · rw [if_pos hes] at hk ⊢
      have hk' : k < n.length := hk
      have hrk := hget k (by simpa using hk') (by omega)
      simp only [List.getElem_range] at hrk
      unfold ChildOk
      rw [childSlot_fixed D m _ k rfl]
      simp only [nodeIndex_nodeAddr]
      have hvec := vector_fixed D hN i n hn k7 hs en hen
      have := mul_succ_le k en.memSize n.length hk'
      obtain ⟨h1, h2⟩ := slot_placeFixed D m _ _ (p + k * en.memSize) en _ hen hes
        (fixed_lift D m r _ _ _ _ (by omega) hrk) (by omega)
      exact ⟨h1, fun q' hq' => by have := h2 q' hq'; unfold Within at this ⊢; omega⟩
    · rw [if_neg hes] at hk
      have hk' : k < n.length := hk
      have hrk := hget k (by simpa using hk') (by omega)
      obtain ⟨c, hc, hcs⟩ := readFixed_node D m r _ _ _ hrk
      rw [hen] at hc; cases hc
      exact absurd hcs hes
  · rw [if_neg k7] at hmode
    exact absurd rfl hmode


/-! ## The field records of an in-place container, for any container (progressive too) -/

/-- Every field record of an in-place container value gives a valid slot inside the container's
bytes: the slot `(f.node, ⟨p + f.memOffset, p, formPlace⟩)` of field record `k`. -/
theorem fixed_fields (D : Descriptor) (m : Memory) (hN : AllValid D) (r i p : Nat) (x : Value)
    (hr : readFixed D m r i p = some x) (hrv : r ≤ valueFuel D) (n : TypeNode) (hn : D.node? i = some n)
    (hfit : p + n.memSize < 2 ^ 64) (hco : n.kind = kindContainer) :
    ∃ fs, D.fieldsOf n = some fs ∧ ∀ k (hk : k < fs.length),
      SlotOk D m (fs[k].node, ⟨p + fs[k].memOffset, p, formPlace⟩) p n.memSize := by
  cases r with
  | zero => simp [readFixed] at hr
  | succ r =>
  rw [readFixed_succ D m r i p n hn] at hr
  split at hr; · cases hr
  rename_i hs
  have k1 : n.kind ≠ kindUint := by rw [hco]; decide
  have k2 : n.kind ≠ kindBoolean := by rw [hco]; decide
  have k3 : n.kind ≠ kindByteVector := by rw [hco]; decide
  have k5 : n.kind ≠ kindBitVector := by rw [hco]; decide
  have k7 : n.kind ≠ kindVector := by rw [hco]; decide
  simp only [if_neg k1, if_neg k2, if_neg k3, if_neg k5, if_neg k7, if_pos hco] at hr
  cases hfs : D.fieldsOf n with
  | none => rw [hfs] at hr; cases hr
  | some fs =>
  rw [hfs, Option.bind_some] at hr
  cases hvs : fs.mapM (fun f => readFixed D m r f.node (p + f.memOffset)) with
  | none => rw [hvs] at hr; cases hr
  | some vs =>
  obtain ⟨hvl, hget⟩ := option_mapM_spec _ _ vs hvs
  refine ⟨fs, rfl, fun k hkf => ?_⟩
  have hrk := hget k hkf (by omega)
  obtain ⟨c, hc, hcs⟩ := readFixed_node D m r _ _ _ hrk
  have hb := (container_field D hN i n hn hco fs hfs k hkf c hc).1 hs
  obtain ⟨h1, h2⟩ := slot_placeFixed D m _ _ p c _ hc hcs (fixed_lift D m r _ _ _ _ (by omega) hrk)
    (by omega)
  exact ⟨h1, fun q' hq' => by have := h2 q' hq'; unfold Within at this ⊢; omega⟩

/-! ## Part capacities -/

theorem chain_le : ∀ (l : List Nat) (s : Nat),
    (List.zipWith (fun o e => decide (o ≤ e)) l (l.drop 1 ++ [s])).all id = true →
    ∀ j (h₁ : j < l.length) (h₂ : j < (l.drop 1 ++ [s]).length),
      l[j] ≤ (l.drop 1 ++ [s])[j] ∧ (l.drop 1 ++ [s])[j] ≤ s
  | [], _, _, j, h₁, _ => absurd h₁ (by simp)
  | [x], s, h, j, h₁, _ => by
    have hj : j = 0 := by simp at h₁; omega
    subst hj
    simp at h ⊢; exact h
  | x :: y :: l, s, h, j, h₁, h₂ => by
    have h' : (List.zipWith (fun o e => decide (o ≤ e)) (y :: l) ((y :: l).drop 1 ++ [s])).all id = true := by
      simp only [List.drop_one, List.tail_cons, List.cons_append, List.zipWith_cons_cons, List.all_cons] at h ⊢
      exact (Bool.and_eq_true _ _ ▸ h).2
    have hxy : x ≤ y := by
      simp only [List.drop_one, List.tail_cons, List.cons_append, List.zipWith_cons_cons, List.all_cons,
        Bool.and_eq_true, id, decide_eq_true_eq] at h
      exact h.1
    cases j with
    | zero =>
      obtain ⟨a1, a2⟩ := chain_le (y :: l) s h' 0 (by simp) (by simp)
      have hys : y ≤ s := Nat.le_trans a1 a2
      constructor <;> simp only [List.getElem_cons_zero, List.drop_one, List.tail_cons, List.cons_append] <;> omega
    | succ j =>
      have := chain_le (y :: l) s h' j (by simp at h₁ ⊢; omega) (by simp at h₂ ⊢; omega)
      simp only [List.drop_one, List.tail_cons, List.cons_append, List.getElem_cons_succ] at this ⊢
      exact this

/-- Every part from `partCapacities` starts at a multiple of 8 and ends at or before `s`. -/
theorem partCapacities_bound (fe s : Nat) (parts : PartList) (caps : List (Nat × Nat × Nat × Nat))
    (h : partCapacities fe s parts = some caps) :
    ∀ z ∈ caps, z.2.1 % 8 = 0 ∧ z.2.1 + z.2.2.2 ≤ s := by
  unfold partCapacities at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨h8, _⟩, hch⟩ := hc
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    simp only [List.length_zipWith] at hj
    simp only [List.getElem_zipWith]
    have hjp : j < parts.length := by omega
    have := chain_le _ s hch j (by simpa using hjp) (by
      simp only [List.length_append, List.length_drop, List.length_map, List.length_singleton] at hj ⊢; omega)
    simp only [List.getElem_map] at this
    have h8j := List.all_eq_true.mp h8 _ (List.getElem_mem hjp)
    simp only [beq_iff_eq] at h8j
    refine ⟨h8j, ?_⟩
    omega
  · cases h

end Ssz.Proofs.Reference.ChildSlot
