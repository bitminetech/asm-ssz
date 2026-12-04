import SszProofs.Reference.MerkleSeq

/-!
A progressive container's POSITIONS level against EthLib's `progressiveContainer` layout:
the leaves are the layout positions, a position that holds a field is the root of the
field, and any other position is a gap (`none` in EthLib's `layoutSlots`, `childGap` for
the level).
-/
namespace Ssz.Proofs.Reference.MerkleProgressiveContainer

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleLevels
  Ssz.Proofs.Reference.MerkleSeq

theorem fieldsOf_get (D : Descriptor) (n : TypeNode) (fs : List TypeField) (h : D.fieldsOf n = some fs)
    (k : Nat) (hk : k < fs.length) : (D.field? (n.element + k)).getD default = fs[k] := by
  obtain ⟨hl, hget⟩ := option_mapM_spec _ _ fs h
  have := hget k (by rw [← hl]; exact hk) hk
  simp only [List.getElem_range] at this
  rw [this]; rfl

theorem fieldsLevel_pos (D : Descriptor) (depth i start : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hsp : n.chunks = chunksSpine) :
    fieldsLevel D depth i start =
      ⟨modePositions, D.lastPosition n + 1, D.nodeAddr i, start, 0, depth, mixinActiveFields, 0, 0, 0⟩ := by
  simp [fieldsLevel, hn, hsp]

theorem lastPosition_eq (D : Descriptor) (n : TypeNode) (fs : List TypeField)
    (hfs : D.fieldsOf n = some fs) (hpos0 : 0 < n.length) :
    D.lastPosition n = (fs.map TypeField.position).getLast?.getD 0 := by
  have hlen := fieldsOf_length D n fs hfs
  have hk : n.length - 1 < fs.length := by omega
  have h1 := fieldsOf_get D n fs hfs (n.length - 1) hk
  have h2 : fs.getLast? = some fs[n.length - 1] := by
    rw [List.getLast?_eq_getElem?, show fs.length - 1 = n.length - 1 by omega]
    exact List.getElem?_eq_getElem hk
  unfold Descriptor.lastPosition
  rw [show n.element + n.length - 1 = n.element + (n.length - 1) by omega, h1, List.getLast?_map, h2]
  rfl

theorem positionField_some (D : Descriptor) (n : TypeNode) (fs : List TypeField)
    (hfs : D.fieldsOf n = some fs) (hnd : (fs.map TypeField.position).Pairwise (· < ·))
    (j : Nat) (hj : j < fs.length) : D.positionField n fs[j].position = some fs[j] := by
  have hlen := fieldsOf_length D n fs hfs
  unfold Descriptor.positionField
  cases h : D.findPosition fs[j].position n.element n.length with
  | none =>
    exfalso
    have := (Descriptor.findPosition_none D _ n.length n.element).1 h j (by omega)
    rw [fieldsOf_get D n fs hfs j hj] at this
    exact this rfl
  | some f =>
    obtain ⟨k, hk, hf, hpos, hbefore⟩ := Descriptor.findPosition_some D _ n.length n.element f h
    have hk' : k < fs.length := by omega
    rw [fieldsOf_get D n fs hfs k hk'] at hf
    subst hf
    have hkj : k = j := by
      have hp := List.pairwise_iff_getElem.mp hnd
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := hp k j (by simpa using hk') (by simpa using hj) hlt
        simp only [List.getElem_map] at this
        omega
      · have := hp j k (by simpa using hj) (by simpa using hk') hgt
        simp only [List.getElem_map] at this
        omega
    subst hkj
    rfl

theorem positionField_none (D : Descriptor) (n : TypeNode) (fs : List TypeField)
    (hfs : D.fieldsOf n = some fs) (k : Nat) (hk : k ∉ fs.map TypeField.position) :
    D.positionField n k = none := by
  have hlen := fieldsOf_length D n fs hfs
  unfold Descriptor.positionField
  rw [Descriptor.findPosition_none]
  intro j hj hjk
  rw [fieldsOf_get D n fs hfs j (by omega)] at hjk
  exact hk (hjk ▸ List.mem_map_of_mem (List.getElem_mem (by omega)))

theorem childLevel_positions (D : Descriptor) (m : Memory) (L : Level) (k : Nat)
    (hm : L.mode = modePositions) (f : TypeField)
    (hf : D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k = some f) :
    (childLevel D m L k).1 = valueLevel D m f.node ⟨L.b + f.memOffset, L.b, formPlace⟩ := by
  unfold childLevel
  rw [if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide), if_pos hm]
  simp only [hf]

/-- A progressive container's level against EthLib's progressive container layout. -/
theorem corr_pcontainer (D : Descriptor) (m : Memory) (i start : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hsp : n.chunks = chunksSpine) (fs : List TypeField)
    (hfs : D.fieldsOf n = some fs) (hpos : PositionsValid (fs.map TypeField.position))
    (hpos0 : 0 < n.length) (ds : List Desc) (vs : List Value)
    (hds : ds.length = fs.length) (hvs : vs.length = fs.length) (depth : Nat) (hdepth : depth = depthSpine)
    (hfield : ∀ k (h₁ : k < ds.length) (h₂ : k < vs.length) (h₃ : k < fs.length),
      Corr D m (valueLevel D m fs[k].node ⟨start + fs[k].memOffset, start, formPlace⟩) ds[k] vs[k]) :
    Corr D m (fieldsLevel D depth i start)
      (.progressiveContainer (activeBits (fs.map TypeField.position)) (fieldNames n.length) ds)
      (.seq vs) := by
  have hlen := fieldsOf_length D n fs hfs
  obtain ⟨ps, hps⟩ : ∃ ps, ps = fs.map TypeField.position := ⟨_, rfl⟩
  rw [← hps] at hpos ⊢
  have hpl : ps.length = fs.length := by rw [hps]; simp
  have hpj : ∀ j (hj : j < ps.length) (hj' : j < fs.length), ps[j] = fs[j].position := by
    intro j hj hj'
    subst hps
    simp
  have hne : ps ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [hpl, List.length_nil] at this
    omega
  obtain ⟨slots, hslots, hslen, hat, hgapx⟩ :=
    layoutSlots_activeBits ps hne hpos.1 ds vs (by omega) (by omega)
  have hw : activeFieldsWord (activeBits ps) = activeWordOf ps :=
    (activeWordOf_eq ps hne hpos.1 hpos.2).symm
  have hl : merkleLayout (.progressiveContainer (activeBits ps) (fieldNames n.length) ds) (.seq vs) =
      .ok ⟨.nested slots, none, some (activeWordOf ps)⟩ := by
    simp only [merkleLayout, hslots, bind, Except.bind, pure, Except.pure, MerkleLayout.nesting, hw]
  have hnodeL : (D.node? (D.nodeIndex (D.nodeAddr i))).getD default = n := by
    rw [nodeIndex_nodeAddr, hn]; rfl
  have hposOf : D.positionsOf n = ps := by
    unfold Descriptor.positionsOf; rw [hfs]; exact hps.symm
  have hnone : ∀ k (h : k < slots.length), slots[k] = none → k ∉ ps := by
    intro k h hk hmem
    obtain ⟨j, hj, hjk⟩ := List.mem_iff_getElem.mp hmem
    have := hat j hj
    subst hjk
    rw [List.getElem?_eq_getElem h, hk] at this
    cases this
  have hsome : ∀ k (h : k < slots.length) p, slots[k] = some p →
      ∃ j, ∃ hj : j < fs.length, ps[j]'(by omega) = k ∧ p = (ds[j]'(by omega), vs[j]'(by omega)) := by
    intro k h p hk
    by_cases hmem : k ∈ ps
    · obtain ⟨j, hj, hjk⟩ := List.mem_iff_getElem.mp hmem
      have hj' : j < fs.length := by omega
      refine ⟨j, hj', hjk, ?_⟩
      have h2 := hat j hj
      subst hjk
      rw [List.getElem?_eq_getElem h, hk] at h2
      exact Option.some.inj (Option.some.inj h2)
    · exfalso
      have := hgapx k h hmem
      rw [List.getElem?_eq_getElem h, hk] at this
      cases this
  have hcountEq : D.lastPosition n + 1 = slots.length := by
    rw [hslen, lastPosition_eq D n fs hfs hpos0, ← hps]
  have hnd : (fs.map TypeField.position).Pairwise (· < ·) := by rw [← hps]; exact hpos.1
  rw [fieldsLevel_pos D depth i start n hn hsp]
  refine Corr.positions _ _ _ slots (activeWordOf ps) hl rfl (by exact hcountEq) hdepth ⟨rfl, ?_⟩
    ?_ ?_ ?_ ?_
  · show activeWordOf ps = activeWordOf (D.positionsOf ((D.node? (D.nodeIndex (D.nodeAddr i))).getD default))
    rw [hnodeL, hposOf]
  · intro k h p hk
    obtain ⟨j, hj, hjk, rfl⟩ := hsome k h p hk
    have := deepest_le ds j (by omega)
    show ds[j].nesting + 1 ≤ Desc.deepestNesting ds + 1
    omega
  · intro k h hk
    have hk' := positionField_none D n fs hfs k (by rw [← hps]; exact hnone k h hk)
    simp [childGap, hnodeL, hk']
  · intro k h p hk
    obtain ⟨j, hj, hjk, rfl⟩ := hsome k h p hk
    rw [← hjk]
    have := positionField_some D n fs hfs hnd j hj
    rw [← hpj j (by omega) hj] at this
    simp [childGap, hnodeL, this]
  · intro k h p hk
    obtain ⟨j, hj, hjk, rfl⟩ := hsome k h p hk
    rw [← hjk]
    have hpf := positionField_some D n fs hfs hnd j hj
    rw [← hpj j (by omega) hj] at hpf
    have hpf' : D.positionField ((D.node? (D.nodeIndex (D.nodeAddr i))).getD default) (ps[j]) = some fs[j] := by
      rw [hnodeL]; exact hpf
    rw [childLevel_positions D m _ _ rfl fs[j] hpf']
    exact hfield j (by omega) (by omega) hj

end Ssz.Proofs.Reference.MerkleProgressiveContainer
