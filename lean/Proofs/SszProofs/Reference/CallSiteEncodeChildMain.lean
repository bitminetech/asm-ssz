import SszProofs.Reference.CallSiteEncodeChildRead
import SszProofs.Reference.CallSiteEncodeLevels

/-!
Call-site lemmas, part 7h: every recursive call of the encode walk is on a child that
the reference encodes, and its bytes fit in the parent's encoding.

For a parent (node `i`, slot `s`) whose value is valid and encoded as `bytes`:
- `elems_ok`: each element the walk calls is encoded (`ChildOk`), the parent is a
  vector or a list, and the element node is the parent's element node;
- `fields_ok`: each field the walk calls is encoded (`ChildOk`), the parent is a
  container;
- `call_ok`: for every call of the relation `EncCall` from the empty walk state, the
  child's encoding `cb` exists, the walk state right after the call is `pre ++ cb`,
  `pre.size + cb.size ≤ bytes.size`, and the child node has fewer levels.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleBase
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerklePart
  EthLib.Serialization.Ssz

section
variable {D : Descriptor} {m : Memory}

theorem parent_parts {i : Nat} {s : SlotRef} {bytes : ByteArray} (h : encodeValue D m i s = .ok bytes) :
    ∃ d x, D.desc (D.nodesCount + 1) i = some d ∧ Contract.L0.slotValue D m i s = some x ∧
      EthLib.Serialization.Ssz.serialize d x = .ok bytes := by
  unfold encodeValue at h
  cases hd : D.descOf i with
  | none => rw [hd] at h; cases h
  | some d =>
  cases hv : Contract.L0.slotValue D m i s with
  | none => rw [hd, hv] at h; cases h
  | some x =>
  rw [hd, hv] at h
  exact ⟨d, x, hd, rfl, (withCodes_ok _ _).mp h⟩

theorem readVar_node {r j p s : Nat} {y : Value} (h : readVar D m r j p s = some y) : ∃ c, D.node? j = some c := by
  cases r with
  | zero => simp [readVar] at h
  | succ r =>
  cases hc : D.node? j with
  | none => rw [readVar, hc] at h; cases h
  | some c => exact ⟨c, rfl⟩

theorem g_le (D : Descriptor) : D.nodesCount ≤ D.fuel := by unfold Descriptor.fuel; omega

theorem fuelC_pos (D : Descriptor) : fuelC D = (fuelC D - 1) + 1 := by unfold fuelC; omega

/-- The elements of a part read with fuel `fuelC + 1` or less. -/
theorem part_elems_ok (hN : AllValid D) (hne : D.NoEmptyVector) {r i a cap cnt k : Nat} {n : TypeNode} {x : Value}
    {d : Desc} {bytes : ByteArray} (hn : D.node? i = some n) (hk : n.kind = kindList ∨ n.kind = kindVector)
    (hr : readPart D m (r + 1) i a cap cnt = some x) (hrl : r ≤ fuelC D)
    (hd : D.desc (D.nodesCount + 1) i = some d) (hser : EthLib.Serialization.Ssz.serialize d x = .ok bytes)
    (hkc : k < cnt) :
    ((nodeRec D n.element).sszSize ≠ 0 → ∃ cb, ChildOk D m n.element (elemSlot D n.element a k) cb) ∧
    ((nodeRec D n.element).sszSize = 0 → ∃ cb, ChildOk D m n.element (nestSlot m a k) cb) := by
  obtain ⟨ed, hed, hall⟩ := part_elem_kids hn hk hr hd hser
  obtain ⟨y, cb, hs', hfx, hvar⟩ := hall k hkc
  refine ⟨fun h => ⟨cb, fixed_kid hN hne (hfx h) hrl hed (g_le D) hs'⟩, fun h => ?_⟩
  obtain ⟨r', hr', hvr, hvf⟩ := hvar h
  obtain ⟨c, hc⟩ := readVar_node hvr
  have hre : nodeRec D n.element = c := EncodeComposes.nodeRec_of hc
  rw [hre] at h hvf
  exact ⟨cb, nest_kid hN hne hc h hvf hvr (by omega) hed (g_le D) hs'⟩

/-- The elements a call walks: encoded children of a vector or list node. -/
theorem elems_ok (hN : AllValid D) (hne : D.NoEmptyVector) {i : Nat} {s : SlotRef} {bytes : ByteArray}
    {e c a k : Nat} (hsv : Contract.L0.SlotValid D m i s) (hp : encodeValue D m i s = .ok bytes)
    (hb : encBody D m i s = .elems e c a) (hk : k < c) :
    e = (nodeRec D i).element ∧ ((nodeRec D i).kind = kindVector ∨ (nodeRec D i).kind = kindList) ∧
    ((nodeRec D e).sszSize ≠ 0 → ∃ cb, ChildOk D m e (elemSlot D e a k) cb) ∧
    ((nodeRec D e).sszSize = 0 → ∃ cb, ChildOk D m e (nestSlot m a k) cb) := by
  obtain ⟨d, x, hd, hx, hser⟩ := parent_parts hp
  obtain ⟨hi, _, _, _⟩ := hsv
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  have hrec : nodeRec D i = n := EncodeComposes.nodeRec_of hn
  obtain ⟨p, b, form⟩ := s
  unfold Contract.L0.slotValue at hx
  rw [hn] at hx
  simp only at hx
  unfold encBody at hb
  rw [hrec] at hb ⊢
  simp only at hb
  by_cases hf : form = formPlace
  · subst hf
    rw [if_pos rfl] at hx
    rw [if_neg (by decide)] at hb
    by_cases hs : n.sszSize = 0
    · rw [if_neg (by simp [hs])] at hx
      rw [if_pos hs] at hb
      unfold partBody at hb
      by_cases k9 : n.kind = kindContainer
      · rw [if_pos k9] at hb; cases hb
      rw [if_neg k9] at hb
      by_cases k4 : n.kind = kindByteList
      · rw [if_pos k4] at hb; cases hb
      rw [if_neg k4] at hb
      by_cases k6 : n.kind = kindBitList
      · rw [if_pos k6] at hb; cases hb
      rw [if_neg k6] at hb
      cases hb
      obtain ⟨_, hkind⟩ := ChildFields.part_kind D m _ i _ _ _ x n hn hx
      have hk' : n.kind = kindList ∨ n.kind = kindVector := by
        rcases hkind with h | h | h | h | h
        · exact absurd h k4
        · exact absurd h k6
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h k9
      rw [valueFuel_eq] at hx
      exact ⟨rfl, hk'.symm, part_elems_ok hN hne hn hk' hx (Nat.le_refl _) hd hser hk⟩
    · rw [if_pos hs] at hx
      rw [if_neg hs] at hb
      by_cases k9 : n.kind = kindContainer
      · rw [if_pos k9] at hb; cases hb
      rw [if_neg k9] at hb
      by_cases kv : n.kind = kindVector
      rotate_left; · rw [if_neg kv] at hb; cases hb
      rw [if_pos kv] at hb
      cases hb
      rw [valueFuel_eq] at hx
      obtain ⟨y, ed, cb, hy, hed, hs'⟩ := fixed_vector_kids hn kv hx hd hser k hk
      obtain ⟨en, hen, hes⟩ := readFixed_node D m _ _ _ _ hy
      have hre : nodeRec D n.element = en := EncodeComposes.nodeRec_of hen
      refine ⟨rfl, Or.inl kv, fun _ => ⟨cb, fixed_kid hN hne hy (Nat.le_refl _) hed (g_le D) hs'⟩, fun h0 => ?_⟩
      rw [hre] at h0; exact absurd h0 hes
  · rw [if_neg hf] at hx
    rw [if_pos hf] at hb
    split at hx
    rotate_left; · cases hx
    rename_i hcond
    split at hx
    rotate_left; · cases hx
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9] at hb; cases hb
    rw [if_neg k9] at hb
    unfold partBody at hb
    rw [if_neg k9] at hb
    by_cases k4 : n.kind = kindByteList
    · rw [if_pos k4] at hb; cases hb
    rw [if_neg k4] at hb
    by_cases k6 : n.kind = kindBitList
    · rw [if_pos k6] at hb; cases hb
    rw [if_neg k6] at hb
    cases hb
    rw [valueFuel_eq, readVar, hn] at hx
    simp only [Option.bind_some, bind, pure] at hx
    rw [if_neg (by omega), if_neg k9] at hx
    split at hx
    rotate_left; · cases hx
    obtain ⟨_, hkind⟩ := ChildFields.part_kind D m _ i _ _ _ x n hn hx
    have hk' : n.kind = kindList ∨ n.kind = kindVector := by
      rcases hkind with h | h | h | h | h
      · exact absurd h k4
      · exact absurd h k6
      · exact Or.inr h
      · exact Or.inl h
      · exact absurd h k9
    rw [fuelC_pos D] at hx
    exact ⟨rfl, hk'.symm, part_elems_ok hN hne hn hk' hx (by omega) hd hser hk⟩

/-- The fields of a container with a size header at `v`, read with fuel `r + 1 ≤ fuelC + 1`. -/
theorem var_fields_ok (hN : AllValid D) (hne : D.NoEmptyVector) {r i v s : Nat} {n : TypeNode} {x : Value}
    {d : Desc} {bytes : ByteArray} (hn : D.node? i = some n) (hco : n.kind = kindContainer)
    (hr : readVar D m (r + 1) i v s = some x) (hrl : r ≤ fuelC D)
    (hd : D.desc (D.nodesCount + 1) i = some d) (hser : EthLib.Serialization.Ssz.serialize d x = .ok bytes)
    (hfit : v + s < 2 ^ 64) :
    ∀ k (h : k < (fieldRecs D n).length), ∃ cb, ChildOk D m (fieldRecs D n)[k].node (fieldSlot v (fieldRecs D n)[k]) cb := by
  obtain ⟨fs, hfs, hall⟩ := var_field_kids hn hco hr hd hser hfit
  rw [EncodeComposes.fieldRecs_eq D n fs hfs]
  intro k hk
  obtain ⟨y, dk, cb, hdk, hs', hfx, hvar⟩ := hall k hk
  by_cases h0 : (nodeRec D fs[k].node).sszSize = 0
  · obtain ⟨cap, hcap, hrp⟩ := hvar h0
    exact ⟨cb, part_kid hN hne hrp hrl hcap hdk (g_le D) hs'⟩
  · exact ⟨cb, fixed_kid hN hne (hfx h0) hrl hdk (g_le D) hs'⟩

/-- The fields a call walks: encoded children of a container node. -/
theorem fields_ok (hN : AllValid D) (hne : D.NoEmptyVector) {i : Nat} {s : SlotRef} {bytes : ByteArray}
    {v : Nat} (hsv : Contract.L0.SlotValid D m i s) (hp : encodeValue D m i s = .ok bytes)
    (hb : encBody D m i s = .fields v) :
    ∀ k (h : k < (fieldRecs D (nodeRec D i)).length), ∃ cb,
      ChildOk D m (fieldRecs D (nodeRec D i))[k].node (fieldSlot v (fieldRecs D (nodeRec D i))[k]) cb := by
  obtain ⟨d, x, hd, hx, hser⟩ := parent_parts hp
  obtain ⟨hi, _, _, hfits⟩ := hsv
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  have hrec : nodeRec D i = n := EncodeComposes.nodeRec_of hn
  obtain ⟨p, b, form⟩ := s
  unfold Contract.L0.slotValue at hx
  rw [hn] at hx
  simp only at hx
  unfold Contract.L0.SlotFits at hfits
  rw [hn] at hfits
  simp only [Option.getD_some] at hfits
  unfold encBody at hb
  rw [hrec] at hb ⊢
  simp only at hb
  by_cases hf : form = formPlace
  · subst hf
    rw [if_pos rfl] at hx hfits
    rw [if_neg (by decide)] at hb
    by_cases hs : n.sszSize = 0
    · rw [if_neg (by simp [hs])] at hx hfits
      rw [if_pos hs] at hb
      unfold partBody at hb
      by_cases k9 : n.kind = kindContainer
      rotate_left
      · rw [if_neg k9] at hb
        by_cases k4 : n.kind = kindByteList
        · rw [if_pos k4] at hb; cases hb
        rw [if_neg k4] at hb
        by_cases k6 : n.kind = kindBitList
        · rw [if_pos k6] at hb; cases hb
        rw [if_neg k6] at hb; cases hb
      rw [if_pos k9] at hb
      cases hb
      have k4 : n.kind ≠ kindByteList := by rw [k9]; decide
      have k6 : n.kind ≠ kindBitList := by rw [k9]; decide
      have k7 : ¬(n.kind = kindList ∨ n.kind = kindVector) := by rw [k9]; decide
      rw [valueFuel_eq, readPart_succ D m _ i _ _ _ n hn, if_neg (by omega), if_neg k4, if_neg k6, if_neg k7,
        if_pos k9] at hx
      split at hx
      rotate_left; · cases hx
      rw [Option.map_eq_some_iff] at hx
      obtain ⟨⟨x', s'⟩, hq, rfl⟩ := hx
      obtain ⟨r', n', hr', hn', hs'', _, _, _, hvar⟩ := ChildRead.nested_facts D m _ _ _ _ _ _ hq
      rw [hn] at hn'; cases hn'
      cases r' with
      | zero => simp [readVar] at hvar
      | succ r'' =>
      have hpu : Contract.L0.partUsed D m i (b + partOffset m p) (partCount m p) = u64At m (b + partOffset m p) := by
        unfold Contract.L0.partUsed; simp only [hn, Option.getD_some]; rw [if_neg k4, if_neg k6, if_pos k9]
      rw [hpu] at hfits
      rw [hs''] at hvar
      exact var_fields_ok hN hne hn k9 hvar (by omega) hd hser hfits.2.2
    · rw [if_pos hs] at hx
      rw [if_neg hs] at hb
      by_cases k9 : n.kind = kindContainer
      rotate_left
      · rw [if_neg k9] at hb
        by_cases kv : n.kind = kindVector
        · rw [if_pos kv] at hb; cases hb
        · rw [if_neg kv] at hb; cases hb
      rw [if_pos k9] at hb
      cases hb
      rw [valueFuel_eq] at hx
      obtain ⟨fs, hfs, hall⟩ := fixed_container_kids hn k9 hx hd hser
      rw [EncodeComposes.fieldRecs_eq D n fs hfs]
      intro k hk
      obtain ⟨y, dk, cb, hy, hdk, hs'⟩ := hall k hk
      exact ⟨cb, fixed_kid hN hne hy (Nat.le_refl _) hdk (g_le D) hs'⟩
  · rw [if_neg hf] at hx hfits
    rw [if_pos hf] at hb
    split at hx
    rotate_left; · cases hx
    split at hx
    rotate_left; · cases hx
    by_cases k9 : n.kind = kindContainer
    rotate_left
    · rw [if_neg k9] at hb
      unfold partBody at hb
      rw [if_neg k9] at hb
      by_cases k4 : n.kind = kindByteList
      · rw [if_pos k4] at hb; cases hb
      rw [if_neg k4] at hb
      by_cases k6 : n.kind = kindBitList
      · rw [if_pos k6] at hb; cases hb
      rw [if_neg k6] at hb; cases hb
    rw [if_pos k9] at hb
    cases hb
    rw [valueFuel_eq] at hx
    exact var_fields_ok hN hne hn k9 hx (Nat.le_refl _) hd hser hfits.2

theorem field_lv (hN : AllValid D) {i v : Nat} {s : SlotRef} {k : Nat} (hi : i < D.nodesCount)
    (hb : encBody D m i s = .fields v) (hk : k < (fieldRecs D (nodeRec D i)).length) :
    Measure.levelsOf D ((fieldRecs D (nodeRec D i))[k]).node + 1 ≤ Measure.levelsOf D i := by
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  have hrec : nodeRec D i = n := EncodeComposes.nodeRec_of hn
  have hco := (step_fields (child := fun _ _ o => o) hb .empty).2
  have hmem := List.getElem_mem hk
  generalize (fieldRecs D (nodeRec D i))[k] = f at hmem ⊢
  rw [hrec] at hco hmem
  exact EncodeLevels.field_levels_lt D hN i n hn hco f hmem

/-- The child node of every call has fewer levels. -/
theorem call_levels (hN : AllValid D) (hne : D.NoEmptyVector) {i : Nat} {s : SlotRef} {bytes : ByteArray}
    (hsv : Contract.L0.SlotValid D m i s) (hp : encodeValue D m i s = .ok bytes) {child : EncChild} {out : ByteArray}
    {j : Nat} {t : SlotRef} {pre : ByteArray} (hc : EncCall D m child i s out j t pre) :
    Measure.levelsOf D j + 1 ≤ Measure.levelsOf D i := by
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hsv.1
  have hrec : nodeRec D i = n := EncodeComposes.nodeRec_of hn
  cases hc with
  | elemFixed hb hs hbk hk =>
    obtain ⟨he, hkind, _⟩ := elems_ok hN hne hsv hp hb hk
    rw [he, hrec]; rw [hrec] at hkind
    exact EncodeLevels.elem_levels_lt D hN i n hn hkind
  | elemVar hb hs hk =>
    obtain ⟨he, hkind, _⟩ := elems_ok hN hne hsv hp hb hk
    rw [he, hrec]; rw [hrec] at hkind
    exact EncodeLevels.elem_levels_lt D hN i n hn hkind
  | fieldFixed hb hk hv => exact field_lv hN hsv.1 hb hk
  | fieldVar hb hk hv => exact field_lv hN hsv.1 hb hk

/-- Every call of the walk from the empty state: the child's reference encoding `cb`, the
walk state right after the call is `pre ++ cb`, `cb` fits in the parent's encoding after
`pre`, and the child node has fewer levels. -/
theorem call_ok (hN : AllValid D) (hne : D.NoEmptyVector) {i : Nat} {s : SlotRef} {bytes : ByteArray}
    (hsv : Contract.L0.SlotValid D m i s) (hp : encodeValue D m i s = .ok bytes) (hw : encodeWalk D m i s = bytes)
    {j : Nat} {t : SlotRef} {pre : ByteArray} (hc : EncCall D m (encWalk D m (fuelC D)) i s .empty j t pre) :
    ∃ cb, encodeValue D m j t = .ok cb ∧ encWalk D m (fuelC D) j t pre = pre ++ cb ∧
      pre.size + cb.size ≤ bytes.size ∧ Measure.levelsOf D j + 1 ≤ Measure.levelsOf D i := by
  have hok : ∃ cb, ChildOk D m j t cb := by
    cases hc with
    | elemFixed hb hs hbk hk => exact (elems_ok hN hne hsv hp hb hk).2.2.1 hs
    | elemVar hb hs hk => exact (elems_ok hN hne hsv hp hb hk).2.2.2 hs
    | fieldFixed hb hk hv => exact fields_ok hN hne hsv hp hb _ hk
    | fieldVar hb hk hv => exact fields_ok hN hne hsv hp hb _ hk
  obtain ⟨cb, hcb, hwalk⟩ := hok
  have hlv := call_levels hN hne hsv hp hc
  refine ⟨cb, hcb, hwalk pre, ?_, hlv⟩
  have h1 := call_after (fun j' t' o' => walk_size D m (fuelC D) j' t' o') hc
  unfold encodeWalk at hw
  rw [valueFuel_eq, EncodeWalk.encWalk_succ] at hw
  rw [hw, hwalk pre, ByteArray.size_append] at h1
  exact h1

end

end Ssz.Proofs.Reference.CallSite.EncodeChild
