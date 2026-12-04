import SszProofs.Reference.DecodeEntry3
import SszProofs.Reference.CallSiteDecodeMeasure
import SszProofs.Reference.CallSiteDecodeWrite
import SszProofs.Reference.DecodeComposesStepFacts
import SszProofs.Reference.DecodeComposesContImage

/-!
Reference lemmas the ISA proofs of `ssz_decode_value` asked for (requests in the ISA
handoff notes).

- `nonplace_vf`: a nested or top call that the walk accepts ends at or after
  `slot.p + value_fixed`, and `value_fixed ≥ 8` (walk level, any fuel).
- `nested_room` (RISC-V `NestedRoom`): an accepted nested or top walk ends at or after
  `slot.p + 8`.
- `nest_fit`: at the entry, a nested or top slot has `slot.p + value_fixed < 2^64` (write mode; measure
  mode for a type that is not a container)
  (ARM64 `NestFit`; measure mode from `MeasureOk`, write mode from `WriteOk`).
- `size_store_288`: label 288, the walk's state before the size store of a nested or top
  value: `slot.p + value_fixed ≤ next < 2^64`, and for a nested slot the store is
  `(slot.p, u64Bytes (next − slot.p))`; `size_store_region`: in write mode the 8 bytes at
  `slot.p` lie in the value region. `reference_nonplace_next`: the same bounds for the
  reference's final `cursor.next`.
- `stores_in_region` (x86-64 R1): in write mode every byte of every store of the accepted
  walk lies in the value region. `stores_fit` (x86-64 R3, stores of positive size),
  `lastStore_lt`.
- `walk_prefix`, `walk_prefix_cases` (x86-64 R4): stores made before a call only stand in
  front of its stores (`shift`, `shiftR`, one `*_shift` lemma per walk function).
- `walk_fuel`: a `CallOk` call has the same walk at every fuel from `F` up.
- `child_walk_prefix` (R2 at the caller's memory) and `child_walk_stores` (x86-64 R2 at the
  child's memory `m'`): the same refusal, the same cursor, and the caller's stores
  `st'.writes ++ ws` with `ws` leaving the byte the child's stores leave at every address
  (`frame_stores`). The list `ws` itself is not shown equal to the child's list.
- `lastStore_cover`, `lastStore_mem`: a byte is in a store exactly when `lastStore` is not
  `none` there.

Round 3 (contract change 2026-12-04, entry conjuncts 24 and 25):
- `part_base_le` (ARM64 `PartBase`, RISC-V `PlaceBase`): a variable-size value in place has
  `slot.b ≤ slot.p` and so `slot.b ≤ cursor.next` (both modes).
- `fields_end_lt` (ARM64 `FEnd`): for every container node of the descriptor its field
  records end below 2^64: `fieldAddr (element + length) < 2^64` and
  `ctx.fields + 32 × (element + length) < 2^64`.
- `nested_vf_room`, `nested_part` (RISC-V E-R1 `NestedPart`): write mode, not in place:
  `value_fixed ≤ room`; not a container: `24 ≤ room` and `slot.p + value_fixed < 2^64`.
- `WalkStoresIn` (ARM64 path F `StoreOut`, reference part): every byte the stores of a walk
  state leave is below 2^64 and in the value region (write mode). `walkStoresIn_nil`,
  `walkStoresIn_store` (one store inside the region), `walkStoresIn_call` (after a child
  call), `walkStoresIn_prefix` (a state whose stores stand in front of the accepted walk's),
  `walk_grows`, `foldlM_grows` (runs only add stores at the end); `region_apart`,
  `walkStoresIn_apart`: such bytes are apart from `cursor`, the slot, the encoding and the
  shared reads. Apart from the stack is the ISA side's part.
-/
namespace Ssz.Proofs.Reference.DecodeRequests

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2 Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.DecodeEntry3

/-! ## Walk level -/

section
variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

/-- The nested image of a variable-size node that is not a container is at least its
24-byte fixed part. -/
theorem imgV_ge24 (i : Nat) (hn : D.node? i = some (nodeRec D i)) (hk : ¬(nodeRec D i).kind = kindContainer)
    (hs : (nodeRec D i).sszSize = 0) (hvf : (nodeRec D i).valueFixed = 24) (v : Value) (img : Image)
    (h : ImgV D i v img) : 24 ≤ img.size := by
  have h1 := h (2 * (D.nodesCount - i) + 1 + 1) (by rw [if_neg hk])
  cases hp : partImage D (2 * (D.nodesCount - i) + 1) i v with
  | none => simp [varImage, hn, hs, hk, hp] at h1
  | some pc =>
    obtain ⟨part, count⟩ := pc
    have h2 : varImage D (2 * (D.nodesCount - i) + 1 + 1) i v = some (nestedOf part count) := by
      simp [varImage, hn, hs, hk, hp, hvf, nestedOf]
    rw [h2] at h1
    cases h1
    rw [nestedOf_size]; omega

/-- A nested or top call that the walk accepts ends at or after `slot.p + value_fixed`,
and its `value_fixed` is at least 8. -/
theorem nonplace_vf (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st st' : DState) (h : CallOk D e pos0 F i s scope st) (hpl : s.form ≠ formPlace)
    (hw : decWalk D m e F i s scope st = .ok st') :
    s.p + (nodeRec D i).valueFixed ≤ st'.next ∧ 8 ≤ (nodeRec D i).valueFixed := by
  have hco := h
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, hpe, _⟩, hp0, _, _, _⟩, hF⟩ := h
  have hs : (nodeRec D i).sszSize = 0 := by
    rcases hform with h | ⟨h, _⟩
    · exact absurd h hpl
    · exact h
  have hn := node_of_lt (D := D) hi
  have hkinds := var_kinds hN D.fuel i dd hdd hwd _ hn hs
  by_cases hk : (nodeRec D i).kind = kindContainer
  · obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by unfold needW at hF; rw [if_neg hpl] at hF; omega⟩
    exact ⟨nested_vf_le hN hE F' i s scope st st' hco hpl hk hw, (varContainer_vf hN i _ hn hk hs).2⟩
  · have hvf : (nodeRec D i).valueFixed = 24 := by
      apply var_vf24 hN i _ hn hs
      rcases hkinds with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd h hk
    have hres := walkOk_all (m := m) (show pos0 ≤ e by omega) hN hE F i s scope (st.pos - pos0) D.fuel st dd hi hF
      hform hdd hwd (by omega) (by omega)
    rw [hw] at hres
    cases hv : V010.deser dd (dat m pos0 e) (st.pos - pos0) scope with
    | error c => rw [hv] at hres; cases hres
    | ok vp =>
      obtain ⟨val, rel'⟩ := vp
      rw [hv] at hres
      obtain ⟨_, h1, _, _, haft⟩ := hres
      cases h1
      unfold After at haft
      rw [if_neg hpl] at haft
      obtain ⟨img, himg, hnx, _⟩ := haft
      have := imgV_ge24 i hn hk hs hvf val img himg
      omega

/-- `lastStore` covers every byte of every store. -/
theorem lastStore_cover : ∀ (ws : List (Nat × ByteArray)) (w : Nat × ByteArray) (x : Nat), w ∈ ws →
    w.1 ≤ x → x < w.1 + w.2.size → lastStore ws x ≠ none
  | [], _, _, hm, _, _ => by cases hm
  | (a, b) :: rest, w, x, hm, h1, h2 => by
    simp only [lastStore]
    cases hr : lastStore rest x with
    | some y => simp
    | none =>
      simp only
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [if_pos ⟨h1, h2⟩]; simp
      · exact absurd hr (lastStore_cover rest w x hm' h1 h2)

/-- A byte `lastStore` leaves lies in one of the stores. -/
theorem lastStore_mem : ∀ (ws : List (Nat × ByteArray)) (x : Nat) (y : UInt8),
    lastStore ws x = some y → ∃ w ∈ ws, w.1 ≤ x ∧ x < w.1 + w.2.size
  | [], _, _, h => by simp [lastStore] at h
  | (a, b) :: rest, x, y, h => by
    simp only [lastStore] at h
    cases hr : lastStore rest x with
    | some z =>
      obtain ⟨w, hw, c⟩ := lastStore_mem rest x z hr
      exact ⟨w, List.mem_cons_of_mem _ hw, c⟩
    | none =>
      rw [hr] at h
      simp only at h
      by_cases c : a ≤ x ∧ x < a + b.size
      · exact ⟨(a, b), List.mem_cons_self, c⟩
      · rw [if_neg c] at h; cases h

end

/-! ## The entry: `slot.p + value_fixed` (ARM64 `NestFit`) -/

/-- The walk of the call at `valueFuel` is one step over the walk at `childFuel`. -/
theorem walk_succ_child (m : Memory) (a : Contract.DecodeValue.Args) (st : DState) :
    decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) st =
      decStep (Contract.DecodeValue.D m a) m
        (decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
          (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)))
        (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) st := by
  rw [CallSite.DecodeChild.valueFuel_eq]; rfl

/-- **NestFit.** A nested or top slot has `slot.p + value_fixed` below 2^64, in write mode
and, in measure mode, for a type that is not a container. Write mode: the walk accepts
(`WriteOk`), ends at or after `slot.p + value_fixed` (`nonplace_vf`) and below 2^64.
Measure mode: `value_fixed` is 24 and `MeasureOk` puts `slot.p + 24` below 2^62. For a
container in measure mode the sum is below 2^62 once pass 1 has accepted
(`DecodeEntry2.pass1_vf`); before that the assembly holds it modulo 2^64 in `cursor.next`
and forms no address from it. -/
theorem nest_fit (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hpl : (Contract.DecodeValue.slotRef m a).form ≠ formPlace)
    (hok : Contract.DecodeValue.writes m a = true ∨
      (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).kind ≠ kindContainer) :
    (Contract.DecodeValue.slotRef m a).p +
      (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).valueFixed < 2 ^ 64 := by
  have hi := nodeIndex_lt_of_entry m a he
  obtain ⟨hco, hN, hE⟩ := callOk_of_entry m a he []
  cases hwr : Contract.DecodeValue.writes m a with
  | true =>
    obtain ⟨r, hr, h64, _⟩ := walk_of_write m a he hwr
    clear he
    generalize Contract.DecodeValue.scope m a = sc at *
    generalize Contract.DecodeValue.D m a = D at *
    generalize Contract.DecodeValue.slotRef m a = s at *
    generalize Contract.DecodeValue.next m a = nx at *
    generalize Contract.DecodeValue.pos m a = ps at *
    generalize Contract.DecodeValue.endAddr m a = e at *
    generalize Contract.DecodeValue.nodeIndex m a = i at *
    have := (nonplace_vf hN hE _ i s sc _ r hco hpl hr).1
    omega
  | false =>
    have hk : (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).kind ≠ kindContainer := by
      rcases hok with h | h
      · rw [hwr] at h; cases h
      · exact h
    have hmok := (mok_of_entry m a he hwr []).1
    clear he hok
    generalize Contract.DecodeValue.scope m a = sc at *
    generalize Contract.DecodeValue.D m a = D at *
    generalize Contract.DecodeValue.slotRef m a = s at *
    generalize Contract.DecodeValue.next m a = nx at *
    generalize Contract.DecodeValue.pos m a = ps at *
    generalize Contract.DecodeValue.endAddr m a = e at *
    generalize Contract.DecodeValue.nodeIndex m a = i at *
    have hs : (nodeRec D i).sszSize = 0 := by
      rcases hco.1.1.2.1 with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    have := (measure_vf24 hN hmok hs hpl hk).2
    omega

/-- **NestedRoom** (RISC-V R1). For a nested or top slot an accepted walk ends at or after
`slot.p + value_fixed`, so at or after `slot.p + 8` (both modes). -/
theorem nested_room (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hpl : (Contract.DecodeValue.slotRef m a).form ≠ formPlace) (st : DState)
    (hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) :
    (Contract.DecodeValue.slotRef m a).p + 8 ≤ st.next ∧
      (Contract.DecodeValue.slotRef m a).p +
        (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).valueFixed ≤ st.next := by
  obtain ⟨hco, hN, hE⟩ := callOk_of_entry m a he []
  clear he
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  obtain ⟨h1, h2⟩ := nonplace_vf hN hE _ i s sc _ st hco hpl hw
  exact ⟨by omega, h1⟩

/-! ## Label 288: the size store of a nested value -/

/-- **Label 288.** For a nested or top slot, `st` the walk's state before the size store
(the step at `valueFuel`, its children at `childFuel`, as `decFinish s (.ok st)`), in both
modes: `slot.p + value_fixed ≤ st.next` (so `slot.p + 8 ≤ st.next`), `st.next < 2^64`,
and for a nested slot the step's result is `st` with the store of the size
`st.next − slot.p` at `slot.p` (8 bytes). -/
theorem size_store_288 (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hpl : (Contract.DecodeValue.slotRef m a).form ≠ formPlace) (st : DState)
    (hst : decStep (Contract.DecodeValue.D m a) m
        (decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
          (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)))
        (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ =
      decFinish (Contract.DecodeValue.slotRef m a) (.ok st)) :
    (Contract.DecodeValue.slotRef m a).p +
        (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).valueFixed ≤ st.next ∧
      8 ≤ (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).valueFixed ∧
      (Contract.DecodeValue.slotRef m a).p + 8 ≤ st.next ∧ st.next < 2 ^ 64 ∧
      ((Contract.DecodeValue.slotRef m a).form = formNested →
        decFinish (Contract.DecodeValue.slotRef m a) (.ok st) =
          .ok (st.store ((Contract.DecodeValue.slotRef m a).p,
            u64Bytes (st.next - (Contract.DecodeValue.slotRef m a).p)))) := by
  rw [← walk_succ_child] at hst
  rw [finish_ok] at hst
  have hb := walk_bounds_entry m a he _ hst
  obtain ⟨hco, hN, hE⟩ := callOk_of_entry m a he []
  clear he
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  obtain ⟨h1, h2⟩ := nonplace_vf hN hE _ i s sc _ _ hco hpl hst
  have hnx : (if s.form = formNested then st.store (s.p, u64Bytes (st.next - s.p)) else st).next = st.next := by
    split <;> rfl
  rw [hnx] at h1 hb
  refine ⟨h1, h2, by omega, hb.2, fun hn => ?_⟩
  rw [finish_ok, if_pos hn]

/-- Write mode, label 288: the 8 bytes at `slot.p` of a nested or top slot lie in the
value region (`WriteRegion` puts `[slot.p, slot.p + room)` below 2^64, `WriteOk` puts the
walk's end, at least `slot.p + 8`, within the room). -/
theorem size_store_region (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true)
    (hpl : (Contract.DecodeValue.slotRef m a).form ≠ formPlace) :
    ∀ k, k < 8 → Contract.DecodeValue.valueRegion m a (addr ((Contract.DecodeValue.slotRef m a).p + k)) := by
  obtain ⟨r, hr, _, hroom⟩ := walk_of_write m a he hw1
  obtain ⟨hfits, _⟩ := (Contract.DecodeValue.writeRegion_iff m a).mp (writeRegion_of_entry m a he) hw1
  obtain ⟨hco, hN, hE⟩ := callOk_of_entry m a he []
  clear he
  unfold Contract.DecodeValue.valueRegion
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  rw [if_neg hpl] at hfits hroom
  obtain ⟨h1, h2⟩ := nonplace_vf hN hE _ i s sc _ r hco hpl hr
  intro k hk
  rw [if_neg hpl]
  unfold Fits at hfits
  unfold Within
  have hlt : s.p + k < 2 ^ 64 := by omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

/-- The reference's final `cursor.next` for a nested or top slot: at least
`slot.p + value_fixed` and below 2^64 (both modes). -/
theorem reference_nonplace_next (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hpl : (Contract.DecodeValue.slotRef m a).form ≠ formPlace) (r : Decoded)
    (hr : Contract.DecodeValue.reference m a = .ok r) :
    (Contract.DecodeValue.slotRef m a).p +
        (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).valueFixed ≤ r.next ∧
      r.next < 2 ^ 64 := by
  obtain ⟨st, hst, _, hnx⟩ := walk_of_reference m a he r hr
  have hb := walk_bounds_entry m a he st hst
  obtain ⟨hco, hN, hE⟩ := callOk_of_entry m a he []
  clear he hr
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  have := (nonplace_vf hN hE _ i s sc _ st hco hpl hst).1
  rw [← hnx]
  exact ⟨this, hb.2⟩

/-! ## Write mode: the stores lie in the value region (x86-64 R1, R3) -/

/-- The stores of the accepted walk, as numbers: each byte is in the in-place storage or
the room (in place), or in `[slot.p, slot.p + room)` (nested, top), and the walk ends below
2^64 within the room. -/
theorem stores_nat (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (st : DState)
    (hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) :
    ∀ w ∈ st.writes, ∀ x, w.1 ≤ x → x < w.1 + w.2.size →
      x < 2 ^ 64 ∧
      if (Contract.DecodeValue.slotRef m a).form = formPlace then
        ((Contract.DecodeValue.slotRef m a).p ≤ x ∧
            x < (Contract.DecodeValue.slotRef m a).p + Contract.DecodeValue.inPlace m a) ∨
          (Contract.DecodeValue.next m a ≤ x ∧ x < Contract.DecodeValue.next m a + a.room)
      else (Contract.DecodeValue.slotRef m a).p ≤ x ∧ x < (Contract.DecodeValue.slotRef m a).p + a.room := by
  have hi := nodeIndex_lt_of_entry m a he
  obtain ⟨r, hr, h64, hroom⟩ := walk_of_write m a he hw1
  rw [hr] at hw
  simp only [Except.ok.injEq] at hw
  subst hw
  obtain ⟨hfits, _⟩ := (Contract.DecodeValue.writeRegion_iff m a).mp (writeRegion_of_entry m a he) hw1
  obtain ⟨hco, hN, hE⟩ := callOk_of_entry m a he []
  simp only [Contract.DecodeValue.inPlace, node_getD_eq m a hi] at hfits ⊢
  clear he hi
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  obtain ⟨ws, hws, hreg⟩ := natural_region hN hE _ i s sc _ r hco hr
  simp only [List.nil_append] at hws
  intro w hwm x hx1 hx2
  have hcov := lastStore_cover ws w x (hws ▸ hwm) hx1 hx2
  have hR := hreg x hcov
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at hR hroom hfits ⊢
    unfold inPlaceOf at hR
    rw [if_pos hpl] at hR
    unfold Fits at hfits
    rcases hR with h | h
    · exact ⟨by omega, Or.inl h⟩
    · exact ⟨by omega, Or.inr ⟨h.1, by omega⟩⟩
  · rw [if_neg hpl] at hR hroom ⊢
    exact ⟨by omega, hR.1, by omega⟩

/-- **R1.** In write mode every byte of every store of the accepted walk lies in the
value region. -/
theorem stores_in_region (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (st : DState)
    (hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) :
    ∀ w ∈ st.writes, ∀ p : Address, Within w.1 w.2.size p → Contract.DecodeValue.valueRegion m a p := by
  intro w hwm p hp
  have h := stores_nat m a he hw1 st hw w hwm p.toNat hp.1 hp.2
  unfold Contract.DecodeValue.valueRegion Within
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.inPlace m a = ip at *
  exact h.2

/-- **R3** (stores of positive size). In write mode every store of positive size of the
accepted walk ends at or below 2^64. -/
theorem stores_fit (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (st : DState)
    (hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) :
    ∀ w ∈ st.writes, 0 < w.2.size → w.1 + w.2.size ≤ 2 ^ 64 := by
  intro w hwm h0
  have h := (stores_nat m a he hw1 st hw w hwm (w.1 + w.2.size - 1) (by omega) (by omega)).1
  omega

/-- Every byte the stores of the accepted walk leave (`lastStore`) is below 2^64 (write mode). -/
theorem lastStore_lt (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (st : DState)
    (hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) :
    ∀ x y, lastStore st.writes x = some y → x < 2 ^ 64 := by
  intro x y hx
  obtain ⟨w, hwm, h1, h2⟩ := lastStore_mem st.writes x y hx
  exact (stores_nat m a he hw1 st hw w hwm x h1 h2).1

/-! ## The stores made before a call do not change it (x86-64 R4) -/

/-- The state with the stores `w` in front of its own. -/
def shift (w : List (Nat × ByteArray)) (st : DState) : DState := ⟨st.pos, st.next, w ++ st.writes⟩

/-- `shift` on an accepted run. -/
def shiftR (w : List (Nat × ByteArray)) : Except Nat DState → Except Nat DState
  | .ok st => .ok (shift w st)
  | .error c => .error c

@[simp] theorem shift_pos (w : List (Nat × ByteArray)) (st : DState) : (shift w st).pos = st.pos := rfl
@[simp] theorem shift_next (w : List (Nat × ByteArray)) (st : DState) : (shift w st).next = st.next := rfl
@[simp] theorem shiftR_ok (w : List (Nat × ByteArray)) (st : DState) : shiftR w (.ok st) = .ok (shift w st) := rfl
@[simp] theorem shiftR_error (w : List (Nat × ByteArray)) (c : Nat) : shiftR w (.error c) = .error c := rfl

theorem shiftR_ite_error (w : List (Nat × ByteArray)) (P : Prop) [Decidable P] (x y : Nat) :
    shiftR w (if P then .error x else .error y) = if P then .error x else .error y := by
  split <;> rfl

theorem shift_store (w : List (Nat × ByteArray)) (st : DState) (x : Nat × ByteArray) :
    (shift w st).store x = shift w (st.store x) := by
  simp [shift, DState.store, List.append_assoc]

theorem shift_withPos (w : List (Nat × ByteArray)) (st : DState) (q : Nat) :
    ({ shift w st with pos := q } : DState) = shift w { st with pos := q } := rfl

theorem shift_withNext (w : List (Nat × ByteArray)) (st : DState) (q : Nat) :
    ({ shift w st with next := q } : DState) = shift w { st with next := q } := rfl

theorem shift_nil (p n : Nat) (w : List (Nat × ByteArray)) : shift w ⟨p, n, []⟩ = ⟨p, n, w⟩ := by
  simp [shift]

/-- A child function that commutes with `shift`. -/
def Comm (c : DecChild) : Prop := ∀ w e s sc st, c e s sc (shift w st) = shiftR w (c e s sc st)

theorem foldlM_shift {α : Type} (g : DState → α → Except Nat DState) (w : List (Nat × ByteArray))
    (hg : ∀ st x, g (shift w st) x = shiftR w (g st x)) :
    ∀ (l : List α) (st : DState), l.foldlM g (shift w st) = shiftR w (l.foldlM g st)
  | [], st => rfl
  | x :: l, st => by
    simp only [List.foldlM_cons]
    rw [hg]
    cases g st x with
    | error c => rfl
    | ok s1 =>
      show l.foldlM g (shift w s1) = shiftR w (l.foldlM g s1)
      exact foldlM_shift g w hg l s1

section
variable (D : Descriptor) (m : Memory) (w : List (Nat × ByteArray))

theorem leaf_shift (n : TypeNode) (p sc e : Nat) (st : DState) :
    decLeaf m n p sc e (shift w st) = shiftR w (decLeaf m n p sc e st) := by
  unfold decLeaf
  simp only [shift_pos]
  by_cases h1 : sc ≠ n.sszSize
  · simp only [if_pos h1, shiftR_error]
  simp only [if_neg h1]
  by_cases h2 : e < st.pos + n.sszSize
  · simp only [if_pos h2, shiftR_error]
  simp only [if_neg h2]
  by_cases h3 : n.kind = kindBoolean ∧ 1 < (byteAt m st.pos).toNat
  · simp only [if_pos h3, shiftR_error]
  simp only [if_neg h3]
  by_cases h4 : n.kind = kindBitVector ∧ n.length % 8 ≠ 0 ∧
      (byteAt m (st.pos + n.sszSize - 1)).toNat >>> (n.length % 8) ≠ 0
  · simp only [if_pos h4, shiftR_error]
  simp only [if_neg h4, shiftR_ok]
  simp [shift, DState.store, List.append_assoc]

theorem fixedEntries_shift (c : DecChild) (hc : Comm c) (e count a stride b esz : Nat) (st : DState) :
    decFixedEntries c e count a stride b esz (shift w st) = shiftR w (decFixedEntries c e count a stride b esz st) := by
  unfold decFixedEntries
  exact foldlM_shift _ w (fun st k => hc w e _ esz st) _ st

theorem bitList_shift (n : TypeNode) (r b scope e : Nat) (st : DState) :
    decBitList m n r b scope e (shift w st) = shiftR w (decBitList m n r b scope e st) := by
  unfold decBitList
  simp only [shift_pos, shift_next]
  by_cases h1 : e < st.pos + scope
  · simp only [if_pos h1, shiftR_error]
  simp only [if_neg h1]
  by_cases h2 : scope = 0
  · simp only [if_pos h2, shiftR_error]
  simp only [if_neg h2]
  by_cases h3 : (byteAt m (st.pos + scope - 1)).toNat = 0
  · simp only [if_pos h3]
    rw [shiftR_ite_error]
    split <;> split <;> first | rfl | (rename_i h h'; exact absurd h h') | (rename_i h h'; exact absurd h' h)
  simp only [if_neg h3]
  by_cases h4 : n.length < Nat.log2 (byteAt m (st.pos + scope - 1)).toNat + 8 * (scope - 1)
  · simp only [if_pos h4, shiftR_error]
  simp only [if_neg h4]
  by_cases hd : Nat.log2 (byteAt m (st.pos + scope - 1)).toNat = 0
  · simp only [if_pos hd, shiftR_ok]
    simp [shift, DState.store, List.append_assoc]
  · simp only [if_neg hd, shiftR_ok]
    simp [shift, DState.store, List.append_assoc]

theorem nestedEntries_shift (c : DecChild) (hc : Comm c) (en t scope count : Nat) (st : DState) :
    decNestedEntries m c en t scope count (shift w st) = shiftR w (decNestedEntries m c en t scope count st) := by
  unfold decNestedEntries
  exact foldlM_shift _ w (fun st k => by simp only [shift_next]; exact hc w en _ _ st) _ st

theorem varEntries_shift (c : DecChild) (hc : Comm c) (n : TypeNode) (r b scope e : Nat) (st : DState) :
    decVarEntries m c n r b scope e (shift w st) = shiftR w (decVarEntries m c n r b scope e st) := by
  rw [CallSite.DecodeRel.varEntries_eq (m := m) (scope := scope) (e := e) c n r b (shift w st),
    CallSite.DecodeRel.varEntries_eq (m := m) (scope := scope) (e := e) c n r b st]
  simp only [shift_pos]
  cases CallSite.DecodeRel.varTable m n scope e st.pos with
  | error c' => rfl
  | ok count =>
    simp only []
    cases checkOffsets m st.pos scope count with
    | error c' => rfl
    | ok u =>
      cases u
      simp only []
      have hs : CallSite.DecodeRel.nestedStart r b (shift w st) count =
          shift w (CallSite.DecodeRel.nestedStart r b st count) := by
        simp [CallSite.DecodeRel.nestedStart, shift, DState.store, List.append_assoc]
      rw [hs]
      exact foldlM_shift _ w (fun st' k => by
        unfold CallSite.DecodeRel.nestedStep; simp only [shift_next]; exact hc w _ _ _ st') _ _

theorem elems_shift (c : DecChild) (hc : Comm c) (n : TypeNode) (r b scope e : Nat) (st : DState) :
    decElems D m c n r b scope e (shift w st) = shiftR w (decElems D m c n r b scope e st) := by
  unfold decElems
  simp only [shift_next]
  by_cases h1 : (nodeRec D n.element).sszSize ≠ 0
  · simp only [if_pos h1]
    by_cases h2 : scope = 0
    · simp only [if_pos h2, shiftR_ok]
      simp [shift, DState.store, List.append_assoc]
    simp only [if_neg h2]
    by_cases h3 : scope % (nodeRec D n.element).sszSize ≠ 0
    · simp only [if_pos h3, shiftR_error]
    simp only [if_neg h3]
    by_cases h4 : n.length < scope / (nodeRec D n.element).sszSize
    · simp only [if_pos h4, shiftR_error]
    simp only [if_neg h4]
    rw [← fixedEntries_shift w c hc]
    congr 1
    simp [shift, DState.store, List.append_assoc]
  · simp only [if_neg h1]
    by_cases h2 : n.kind ≠ kindVector ∧ scope = 0
    · simp only [if_pos h2, shiftR_ok]
      simp [shift, DState.store, List.append_assoc]
    simp only [if_neg h2]
    exact varEntries_shift m w c hc _ _ _ _ _ _

theorem part_shift (c : DecChild) (hc : Comm c) (i : Nat) (n : TypeNode) (r b scope e : Nat) (st : DState) :
    decPart D m c i n r b scope e (shift w st) = shiftR w (decPart D m c i n r b scope e st) := by
  unfold decPart
  simp only [shift_pos, shift_next]
  by_cases h1 : n.kind = kindContainer
  · simp only [if_pos h1]
    rw [hc]
    cases c i ⟨st.next, st.next, formNested⟩ scope st with
    | error c' => rfl
    | ok st1 => simp only [shiftR_ok]; simp [shift, DState.store, List.append_assoc]
  simp only [if_neg h1]
  by_cases h2 : n.kind = kindByteList
  · simp only [if_pos h2]
    by_cases h3 : n.length < scope
    · simp only [if_pos h3, shiftR_error]
    simp only [if_neg h3]
    by_cases h4 : e < st.pos + scope
    · simp only [if_pos h4, shiftR_error]
    simp only [if_neg h4, shiftR_ok]
    simp [shift, DState.store, List.append_assoc]
  simp only [if_neg h2]
  by_cases h3 : n.kind = kindBitList
  · simp only [if_pos h3]
    exact bitList_shift m w _ _ _ _ _ _
  simp only [if_neg h3]
  exact elems_shift D m w c hc _ _ _ _ _ _

theorem fixedPass_shift (c : DecChild) (hc : Comm c) (v e : Nat) (fs : List TypeField) (st : DState) :
    decFixedPass D c v e fs (shift w st) = shiftR w (decFixedPass D c v e fs st) := by
  unfold decFixedPass
  refine foldlM_shift _ w (fun st f => ?_) _ st
  simp only [shift_pos]
  by_cases h1 : fieldVariable f
  · simp only [if_pos h1]
    by_cases h2 : e < st.pos + 4
    · simp only [if_pos h2, shiftR_error]
    · simp only [if_neg h2, shiftR_ok]
      simp [shift, DState.store, List.append_assoc]
  · simp only [if_neg h1]
    exact hc w _ _ _ st

theorem bodies_shift (c : DecChild) (hc : Comm c) (v : Nat) (spans : List (TypeField × Nat × Nat)) (st : DState) :
    decBodies c v spans (shift w st) = shiftR w (decBodies c v spans st) := by
  unfold decBodies
  refine foldlM_shift _ w (fun st x => ?_) _ st
  obtain ⟨f, start, stop⟩ := x
  exact hc w _ _ _ st

theorem fields_shift (c : DecChild) (hc : Comm c) (n : TypeNode) (v scope e : Nat) (st : DState) :
    decFields D m c n v scope e (shift w st) = shiftR w (decFields D m c n v scope e st) := by
  unfold decFields
  simp only [shift_pos]
  rw [fixedPass_shift D w c hc]
  cases decFixedPass D c v e (fieldRecs D n) st with
  | error c' => rfl
  | ok st1 =>
    simp only [shiftR_ok, shift_pos]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · split
        · rfl
        · exact bodies_shift w c hc _ _ _

theorem finish_shift (s : SlotRef) (r : Except Nat DState) :
    decFinish s (shiftR w r) = shiftR w (decFinish s r) := by
  cases r with
  | error c => rfl
  | ok st =>
    simp only [shiftR_ok, finish_ok, shift_next]
    by_cases hn : s.form = formNested <;> simp [hn, shift, shiftR, DState.store, List.append_assoc]

theorem step_shift (c : DecChild) (hc : Comm c) (e i : Nat) (s : SlotRef) (scope : Nat) (st : DState) :
    decStep D m c e i s scope (shift w st) = shiftR w (decStep D m c e i s scope st) := by
  unfold decStep
  rw [← finish_shift]
  apply congrArg (decFinish s)
  by_cases h1 : s.form = formPlace
  swap
  · simp only [h1, ne_eq, not_false_eq_true, if_true]
    split
    · exact fields_shift D m w c hc _ _ _ _ { st with next := s.p + (nodeRec D i).valueFixed }
    · exact part_shift D m w c hc _ _ _ _ _ _ { st with next := s.p + (nodeRec D i).valueFixed }
  simp only [h1, ne_eq, not_true_eq_false, if_false]
  by_cases h2 : (nodeRec D i).sszSize = 0
  · simp only [if_pos h2]; exact part_shift D m w c hc _ _ _ _ _ _ _
  simp only [if_neg h2]
  by_cases h3 : (nodeRec D i).kind = kindContainer
  · simp only [if_pos h3]; exact fields_shift D m w c hc _ _ _ _ _
  simp only [if_neg h3]
  by_cases h4 : (nodeRec D i).kind = kindVector
  · simp only [if_pos h4]
    by_cases h5 : scope ≠ (nodeRec D i).sszSize
    · simp only [if_pos h5, shiftR_error]
    simp only [if_neg h5]
    exact fixedEntries_shift w c hc _ _ _ _ _ _ _
  simp only [if_neg h4]
  exact leaf_shift m w _ _ _ _ _

end

theorem walk_comm (D : Descriptor) (m : Memory) (e : Nat) : ∀ F, Comm (decWalk D m e F)
  | 0 => fun _ _ _ _ _ => rfl
  | F + 1 => fun w i s sc st => step_shift D m w (decWalk D m e F) (walk_comm D m e F) e i s sc st

/-- **R4.** The walk from a cursor with stores `w` already made is the walk from the same
cursor with no stores, with `w` in front of its stores. -/
theorem walk_prefix (D : Descriptor) (m : Memory) (e F i : Nat) (s : SlotRef) (scope p n : Nat)
    (w : List (Nat × ByteArray)) :
    decWalk D m e F i s scope ⟨p, n, w⟩ = shiftR w (decWalk D m e F i s scope ⟨p, n, []⟩) := by
  rw [← shift_nil p n w]
  exact walk_comm D m e F w i s scope _

/-- **R4**, by cases: the same refusal; on acceptance the same cursor, `w` in front. -/
theorem walk_prefix_cases (D : Descriptor) (m : Memory) (e F i : Nat) (s : SlotRef) (scope p n : Nat)
    (w : List (Nat × ByteArray)) :
    (∀ c, decWalk D m e F i s scope ⟨p, n, w⟩ = .error c ↔ decWalk D m e F i s scope ⟨p, n, []⟩ = .error c) ∧
      ∀ r, decWalk D m e F i s scope ⟨p, n, []⟩ = .ok r →
        decWalk D m e F i s scope ⟨p, n, w⟩ = .ok ⟨r.pos, r.next, w ++ r.writes⟩ := by
  rw [walk_prefix]
  refine ⟨fun c => ?_, fun r hr => by rw [hr]; rfl⟩
  cases decWalk D m e F i s scope ⟨p, n, []⟩ with
  | error c' => simp
  | ok r => simp

/-! ## Fuel above the need does not change the walk -/

/-- The walk of a `CallOk` call is the same at every fuel from `F` up. -/
theorem walk_fuel {D : Descriptor} {m : Memory} {e pos0 : Nat} (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) :
    ∀ F G i s scope st, CallOk D e pos0 F i s scope st → F ≤ G →
      decWalk D m e G i s scope st = decWalk D m e F i s scope st
  | 0, _, i, s, _, _, h, _ => by
    obtain ⟨⟨⟨hi, _⟩, _⟩, hF⟩ := h
    unfold needW at hF; omega
  | F + 1, G, i, s, scope, st, h, hle => by
    obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    rw [decWalk_succ, decWalk_succ]
    rw [step_congr hN hE F i s scope st h (decWalk D m e G')
      (fun j s' sc st' hj => walk_fuel hN hE F G' j s' sc st' hj (by omega))]

/-- **R2, same memory.** A child call `(j, t, sc)` of the caller's top step from the walk
state `st'`: the caller's walk of it (fuel `childFuel`, after the stores `st'.writes`) is the
walk the child's contract runs at the caller's descriptor and memory (fuel `valueFuel`,
from `st'`'s cursor, no stores), with `st'.writes` in front. -/
theorem child_walk_prefix {m : Memory} {a : Contract.DecodeValue.Args} {j : Nat} {t : SlotRef} {sc : Nat}
    {st' : DState} (he : Contract.DecodeValue.entry m a) (h : CallSite.DecodeChild.TopCall m a j t sc st') :
    decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc st' =
      shiftR st'.writes (decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) j t sc ⟨st'.pos, st'.next, []⟩) := by
  obtain ⟨hco, _⟩ := CallSite.DecodeChild.top_callOk he h
  obtain ⟨_, hN, hE⟩ := callOk_of_entry m a he []
  have hco0 : CallOk (Contract.DecodeValue.D m a) (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.pos m a)
      (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc ⟨st'.pos, st'.next, []⟩ := hco
  have hf := walk_fuel (m := m) hN hE _ (valueFuel (Contract.DecodeValue.D m a)) j t sc _ hco0
    (by rw [CallSite.DecodeChild.valueFuel_eq]; omega)
  rw [hf, ← walk_prefix]

/-! ## The stores of a call at another descriptor copy and memory (x86-64 R2) -/

/-- `SRes` at a descriptor with the same records is `SRes` at the first one. -/
theorem sRes_same {D D' : Descriptor} (hS : Frame.DescSame D D') {i : Nat} (hi : i < D.nodesCount) (s : SlotRef)
    (nx : Nat) (v : Value) (ws : List (Nat × ByteArray)) (h : SRes D' i s nx v ws) : SRes D i s nx v ws := by
  have hnr := Frame.nodeRec_same hS hi
  unfold SRes ImgF ImgP ImgV at h ⊢
  simp only [hnr, hS.nodesCount, Frame.fixedImage_same hS, Frame.partImage_same hS, Frame.varImage_same hS] at h
  exact h

/-- Two accepted runs of the same call from the same cursor with no stores, at descriptors
with the same records, at memories with the same encoded bytes `[p, e)`, at any fuels above
the need: their stores leave the same byte at every address. -/
theorem frame_stores {D D' : Descriptor} {m m' : Memory} (hS : Frame.DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hN' : MerkleSeq.AllValid D') (hE' : D'.NoEmptyVector)
    {e F F' i : Nat} {s : SlotRef} {sc p n : Nat} {st1 st2 : DState}
    (hb : bytesAt m' p (e - p) = bytesAt m p (e - p))
    (hi : i < D.nodesCount) (hF : needW D i s ≤ F) (hF' : needW D i s ≤ F') (hform : FormOk D i s)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hpe : p ≤ e)
    (hpart : s.form = formPlace → (nodeRec D i).sszSize = 0 → s.p + 16 ≤ n)
    (h1 : decWalk D m e F i s sc ⟨p, n, []⟩ = .ok st1) (h2 : decWalk D' m' e F' i s sc ⟨p, n, []⟩ = .ok st2) :
    ∀ x, lastStore st1.writes x = lastStore st2.writes x := by
  obtain ⟨dd, hdd, hwd⟩ := hwf
  have hdd' : D'.descOf i = some dd := (Frame.descOf_same hS i).trans hdd
  have hi' : i < D'.nodesCount := by rw [hS.nodesCount]; exact hi
  have hnr := Frame.nodeRec_same hS hi
  have hF2 : needW D' i s ≤ F' := by unfold needW at hF' ⊢; rw [hS.nodesCount]; exact hF'
  have hform' : FormOk D' i s := by unfold FormOk at hform ⊢; rw [hnr]; exact hform
  have hpart' : s.form = formPlace → (nodeRec D' i).sszSize = 0 → s.p + 16 ≤ n := by rw [hnr]; exact hpart
  have r1 := walkOk_all (m := m) hpe hN hE F i s sc 0 D.fuel ⟨p, n, []⟩ dd hi hF hform hdd hwd (by simp) (by omega)
  have S1 := sOk_all (m := m) hpe hN hE F i s sc 0 D.fuel ⟨p, n, []⟩ dd hi hF hform hdd hwd (by simp) (by omega)
    hpart
  have S2 := sOk_all (m := m') hpe hN' hE' F' i s sc 0 D'.fuel ⟨p, n, []⟩ dd hi' hF2 hform' hdd' hwd (by simp)
    (by omega) hpart'
  rw [h1] at r1
  cases hv : V010.deser dd (dat m p e) 0 sc with
  | error c => rw [hv] at r1; cases r1
  | ok vp =>
    obtain ⟨v, rel'⟩ := vp
    rw [hv] at r1
    obtain ⟨_, e1, _, _, haft⟩ := r1
    cases e1
    have hv' : V010.deser dd (dat m' p e) 0 sc = .ok (v, rel') := by
      show V010.deser dd (bytesAt m' p (e - p)) 0 sc = _
      rw [hb]; exact hv
    obtain ⟨ws1, hws1, hsr1⟩ := S1 v rel' st1 hv h1
    obtain ⟨ws2, hws2, hsr2⟩ := S2 v rel' st2 hv' h2
    simp only [List.nil_append] at hws1 hws2
    rw [hws1, hws2]
    have hsr2' := sRes_same hS hi s n v ws2 hsr2
    unfold SRes at hsr1 hsr2'
    unfold After at haft
    intro x
    by_cases hpl : s.form = formPlace
    · rw [if_pos hpl] at hsr1 hsr2' haft
      by_cases hs : (nodeRec D i).sszSize ≠ 0
      · rw [if_pos hs] at hsr1 hsr2' haft
        obtain ⟨_, img, himg, _⟩ := haft
        rw [(hsr1 img himg).2 x, (hsr2' img himg).2 x]
      · rw [if_neg hs] at hsr1 hsr2' haft
        obtain ⟨pc, hpc, _⟩ := haft
        rw [(hsr1 pc hpc).2 x, (hsr2' pc hpc).2 x]
    · rw [if_neg hpl] at hsr1 hsr2' haft
      obtain ⟨img, himg, _⟩ := haft
      rw [(hsr1 img himg).2 x, (hsr2' img himg).2 x]

/-- **R2** (stores up to the byte each leaves). A child call `(j, t, sc)` of the caller's
top step from the walk state `st'`, with the call memory `ChildSetup m m' a sl t sc st'`,
any room: the walk the child's contract runs (at `m'`, the child's arguments, fuel
`valueFuel`, no stores) and the caller's walk of the call (at `m`, fuel `childFuel`, from
`st'`) have the same refusal; on acceptance the caller's walk ends with the same cursor
and the stores `st'.writes ++ ws`, where `ws` leaves at every address the byte the child's
stores leave (`lastStore`). -/
theorem child_walk_stores {m m' : Memory} {a : Contract.DecodeValue.Args} {j sl room : Nat} {t : SlotRef}
    {sc : Nat} {st' : DState} (he : Contract.DecodeValue.entry m a)
    (hs : CallSite.DecodeChild.ChildSetup m m' a sl t sc st') (h : CallSite.DecodeChild.TopCall m a j t sc st') :
    (∀ c, decWalk (Contract.DecodeValue.D m' (CallSite.DecodeChild.childArgs m a j sl room)) m'
          (Contract.DecodeValue.endAddr m' (CallSite.DecodeChild.childArgs m a j sl room))
          (valueFuel (Contract.DecodeValue.D m' (CallSite.DecodeChild.childArgs m a j sl room)))
          (Contract.DecodeValue.nodeIndex m' (CallSite.DecodeChild.childArgs m a j sl room))
          (Contract.DecodeValue.slotRef m' (CallSite.DecodeChild.childArgs m a j sl room))
          (Contract.DecodeValue.scope m' (CallSite.DecodeChild.childArgs m a j sl room))
          ⟨Contract.DecodeValue.pos m' (CallSite.DecodeChild.childArgs m a j sl room),
            Contract.DecodeValue.next m' (CallSite.DecodeChild.childArgs m a j sl room), []⟩ = .error c ↔
        decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
          (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc st' = .error c) ∧
    (∀ r, decWalk (Contract.DecodeValue.D m' (CallSite.DecodeChild.childArgs m a j sl room)) m'
          (Contract.DecodeValue.endAddr m' (CallSite.DecodeChild.childArgs m a j sl room))
          (valueFuel (Contract.DecodeValue.D m' (CallSite.DecodeChild.childArgs m a j sl room)))
          (Contract.DecodeValue.nodeIndex m' (CallSite.DecodeChild.childArgs m a j sl room))
          (Contract.DecodeValue.slotRef m' (CallSite.DecodeChild.childArgs m a j sl room))
          (Contract.DecodeValue.scope m' (CallSite.DecodeChild.childArgs m a j sl room))
          ⟨Contract.DecodeValue.pos m' (CallSite.DecodeChild.childArgs m a j sl room),
            Contract.DecodeValue.next m' (CallSite.DecodeChild.childArgs m a j sl room), []⟩ = .ok r →
      ∃ ws, decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
          (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc st' =
          .ok ⟨r.pos, r.next, st'.writes ++ ws⟩ ∧ ∀ x, lastStore ws x = lastStore r.writes x) := by
  obtain ⟨hx, _, _, _, _, _, _, hpf, _⟩ := id he
  obtain ⟨hS, hi, hr, hsc, hp, hn, hend, _⟩ :=
    CallSite.DecodeChild.child_nums (j := j) (room := room) hx hs
  have hpre := child_walk_prefix he h
  obtain ⟨hco, _⟩ := CallSite.DecodeChild.top_callOk he h
  obtain ⟨_, hN, hE⟩ := callOk_of_entry m a he []
  have hda : Frame.AgreeOn (descriptorBytes m a.desc) m m' := hs.shared.mono fun p hp => Or.inl hp
  have hdv' := Frame.descriptorValid_frame hx.1 hda
  obtain ⟨⟨hjl, hform, hwf, hpe, hpart⟩, hp0, _⟩ := hco.1
  have hb : SameBytes m m' st'.pos (Contract.DecodeValue.endAddr m a - st'.pos) := by
    have h0 := Frame.sameBytes_of_agree hs.enc hpf
    exact Frame.sb_sub h0 hp0 (by omega)
  have hrun := Frame.decWalk_frame (s := t) (scope := sc) (next := st'.next) hx.1 hda hb hjl hpe hform hwf hpart
  rw [hi, hr, hsc, hp, hn, hend, CallSite.DecodeChild.child_D, hpre]
  clear hpre
  have hD : Contract.DecodeValue.D m a = descriptorAt m a.desc := rfl
  rw [hD] at hjl hform hwf hpart hN hE ⊢
  have hS' : Frame.DescSame (descriptorAt m a.desc) (descriptorAt m' a.desc) := hS
  have hbytes := Frame.bytesAt_same hb
  have hN' := allValid_of m' a.desc hdv'
  have hE' := noEmpty_of m' a.desc hdv'
  have hF : needW (descriptorAt m a.desc) j t ≤ valueFuel (descriptorAt m a.desc) := CallSite.DecodeRef.needW_le t hjl
  have hF' : needW (descriptorAt m a.desc) j t ≤ valueFuel (descriptorAt m' a.desc) := by
    rw [Frame.valueFuel_same hS']; exact hF
  generalize hW : decWalk (descriptorAt m a.desc) m (Contract.DecodeValue.endAddr m a)
    (valueFuel (descriptorAt m a.desc)) j t sc ⟨st'.pos, st'.next, []⟩ = W1 at hrun ⊢
  cases W1 with
  | error c =>
    refine ⟨fun c' => ?_, fun r hr2 => ?_⟩
    · rw [hrun.1 c']; simp
    · exact absurd ((hrun.1 c).mpr rfl) (by rw [hr2]; intro h; cases h)
  | ok r0 =>
    obtain ⟨st2, h2, p2, n2⟩ := hrun.2 r0 rfl
    refine ⟨fun c' => ?_, fun r hr2 => ?_⟩
    · rw [h2]; simp
    · rw [h2] at hr2
      simp only [Except.ok.injEq] at hr2
      subst hr2
      refine ⟨r0.writes, by rw [shiftR_ok, p2, n2]; rfl, ?_⟩
      exact frame_stores hS' hN hE hN' hE' hbytes hjl hF hF' hform hwf hpe hpart hW h2

/-! ## Round 3: offset base, descriptor end, `NestedPart`, stores apart from the cursor -/

/-- **PartBase / PlaceBase.** A variable-size value in place has its offset base at or below
its `PartRef` (entry conjunct 24), and its `PartRef` below the room (`slot.p + 16 ≤
cursor.next`), so `slot.b ≤ cursor.next`. Both modes. -/
theorem part_base_le (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hpl : (Contract.DecodeValue.slotRef m a).form = formPlace)
    (hs : (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).sszSize = 0) :
    (Contract.DecodeValue.slotRef m a).b ≤ (Contract.DecodeValue.slotRef m a).p ∧
      (Contract.DecodeValue.slotRef m a).p + 16 ≤ Contract.DecodeValue.next m a ∧
      (Contract.DecodeValue.slotRef m a).b ≤ Contract.DecodeValue.next m a := by
  have hi := nodeIndex_lt_of_entry m a he
  have hpb := placeBase_of_entry m a he
  rw [nodeOf_eq m a hi] at hpb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpart, _⟩ := he
  rw [node_getD_eq m a hi] at hpart
  have h1 := hpb hpl hs
  have h2 := hpart hpl hs
  exact ⟨h1, h2, by omega⟩

/-- **FEnd.** For every container node `j` of the descriptor, its field records lie in the
field table and end below 2^64 (entry conjunct 25 with `DescriptorValid`): the end pointer
`fieldAddr (element + length)`, which equals `ctx.fields + 32 × (element + length)`, does not
wrap. -/
theorem fields_end_lt (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (j : Nat) (hj : j < (Contract.DecodeValue.D m a).nodesCount)
    (hk : (nodeRec (Contract.DecodeValue.D m a) j).kind = kindContainer) :
    (nodeRec (Contract.DecodeValue.D m a) j).element + (nodeRec (Contract.DecodeValue.D m a) j).length ≤
        (Contract.DecodeValue.D m a).fieldsCount ∧
      (Contract.DecodeValue.D m a).fieldAddr
          ((nodeRec (Contract.DecodeValue.D m a) j).element + (nodeRec (Contract.DecodeValue.D m a) j).length) <
        2 ^ 64 ∧
      ctxFields m a.ctx + 32 * ((nodeRec (Contract.DecodeValue.D m a) j).element +
          (nodeRec (Contract.DecodeValue.D m a) j).length) < 2 ^ 64 ∧
      (Contract.DecodeValue.D m a).fieldAddr
          ((nodeRec (Contract.DecodeValue.D m a) j).element + (nodeRec (Contract.DecodeValue.D m a) j).length) =
        ctxFields m a.ctx + 32 * ((nodeRec (Contract.DecodeValue.D m a) j).element +
          (nodeRec (Contract.DecodeValue.D m a) j).length) := by
  obtain ⟨_, hN, _⟩ := callOk_of_entry m a he []
  have hde := descEnd_of_entry m a he
  obtain ⟨⟨hdv, hcx⟩, _⟩ := he
  obtain ⟨_, _, _, _, _, _, hfs, _⟩ := hdv
  obtain ⟨_, _, _, hfl, _⟩ := hcx
  have hfs' : (Contract.DecodeValue.D m a).fieldsOffset + 32 * (Contract.DecodeValue.D m a).fieldsCount ≤
      (Contract.DecodeValue.D m a).size := hfs
  have hfl' : ctxFields m a.ctx = a.desc + (Contract.DecodeValue.D m a).fieldsOffset := hfl
  have hfa : ∀ k, (Contract.DecodeValue.D m a).fieldAddr k = a.desc + (Contract.DecodeValue.D m a).fieldsOffset + 32 * k :=
    fun _ => rfl
  have hn := node_of_lt (D := Contract.DecodeValue.D m a) hj
  rw [hfa, hfl']
  clear hfs hfl hfa
  generalize Contract.DecodeValue.D m a = D at *
  generalize nodeRec D j = n at hn hk ⊢
  have hcount : n.element + n.length ≤ D.fieldsCount := by
    obtain ⟨fs, hfs, hne, _⟩ := EncodeComposes.container_facts D hN _ _ hn hk
    have hfl := MerkleNodes.fieldsOf_length D _ fs hfs
    have hpos : 1 ≤ n.length := by
      cases fs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hfl; omega
    obtain ⟨_, hget⟩ := MerkleBase.option_mapM_spec _ _ fs hfs
    have h := hget (n.length - 1) (by simp only [List.length_range]; omega) (by omega)
    simp only [List.getElem_range] at h
    unfold Descriptor.field? at h
    split at h
    · omega
    · cases h
  refine ⟨hcount, ?_, ?_, by omega⟩
  · have : 32 * (n.element + n.length) ≤ 32 * D.fieldsCount := Nat.mul_le_mul_left _ hcount
    omega
  · have : 32 * (n.element + n.length) ≤ 32 * D.fieldsCount := Nat.mul_le_mul_left _ hcount
    omega

/-- Write mode, not in place: the room holds the value's fixed part (`WriteOk` puts the
walk's end, at least `slot.p + value_fixed` by `nonplace_vf`, within `slot.p + room`). -/
theorem nested_vf_room (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true)
    (hpl : (Contract.DecodeValue.slotRef m a).form ≠ formPlace) :
    (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).valueFixed ≤ a.room := by
  obtain ⟨r, hr, _, hroom⟩ := walk_of_write m a he hw1
  obtain ⟨hco, hN, hE⟩ := callOk_of_entry m a he []
  clear he
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  rw [if_neg hpl] at hroom
  have := (nonplace_vf hN hE _ i s sc _ r hco hpl hr).1
  omega

/-- **NestedPart** (RISC-V E-R1). Write mode, a value not in place of a kind other than a
container (so a `ByteList`, `BitList`, `Vector` or `List` with its 24-byte fixed part): the
room holds the 24 bytes, and `slot.p + value_fixed < 2^64` (`nest_fit`). -/
theorem nested_part (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true)
    (hpl : (Contract.DecodeValue.slotRef m a).form ≠ formPlace)
    (hk : (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).kind ≠ kindContainer) :
    24 ≤ a.room ∧
      (Contract.DecodeValue.slotRef m a).p +
        (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).valueFixed < 2 ^ 64 := by
  have hfit := nest_fit m a he hpl (Or.inl hw1)
  have hroom := nested_vf_room m a he hw1 hpl
  have hi := nodeIndex_lt_of_entry m a he
  obtain ⟨hco, hN, _⟩ := callOk_of_entry m a he []
  clear he
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  have hs : (nodeRec D i).sszSize = 0 := by
    rcases hco.1.1.2.1 with h | ⟨h, _⟩
    · exact absurd h hpl
    · exact h
  obtain ⟨dd, hdd, hwd⟩ := hco.1.1.2.2.1
  have hn := node_of_lt (D := D) hi
  have hvf : (nodeRec D i).valueFixed = 24 := by
    apply var_vf24 hN i _ hn hs
    rcases var_kinds hN D.fuel i dd hdd hwd _ hn hs with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h hk
  exact ⟨by omega, hfit⟩

section
-- `valueRegion` is an `if` on the slot's form read from memory: kept folded here so that no
-- `whnf` below runs the readers.
attribute [local irreducible] Contract.DecodeValue.valueRegion

/-- Every byte the stores of the walk state `st` leave is below 2^64 and in the value
region (write mode). -/
def WalkStoresIn (m : Memory) (a : Contract.DecodeValue.Args) (st : DState) : Prop :=
  Contract.DecodeValue.writes m a = true → ∀ x y, lastStore st.writes x = some y →
    x < 2 ^ 64 ∧ Contract.DecodeValue.valueRegion m a (addr x)

theorem walkStoresIn_nil (m : Memory) (a : Contract.DecodeValue.Args) (p n : Nat) :
    WalkStoresIn m a ⟨p, n, []⟩ := by
  intro _ x y h; simp [lastStore] at h

/-- A run of the walk only adds stores at the end. -/
theorem walk_grows (D : Descriptor) (m : Memory) (e F i : Nat) (s : SlotRef) (scope : Nat) (st st' : DState)
    (h : decWalk D m e F i s scope st = .ok st') : ∃ ws, st'.writes = st.writes ++ ws := by
  obtain ⟨p, n, w⟩ := st
  rw [walk_prefix] at h
  cases h0 : decWalk D m e F i s scope ⟨p, n, []⟩ with
  | error c => rw [h0] at h; cases h
  | ok r =>
    rw [h0] at h
    simp only [shiftR_ok, Except.ok.injEq] at h
    subst h
    exact ⟨r.writes, rfl⟩

/-- A fold whose steps only add stores at the end only adds stores at the end. -/
theorem foldlM_grows {α : Type} (g : DState → α → Except Nat DState)
    (hg : ∀ st x st', g st x = .ok st' → ∃ ws, st'.writes = st.writes ++ ws) :
    ∀ (l : List α) (st st' : DState), l.foldlM g st = .ok st' → ∃ ws, st'.writes = st.writes ++ ws
  | [], st, st', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨[], by simp⟩
  | x :: l, st, st', h => by
    simp only [List.foldlM_cons] at h
    cases h1 : g st x with
    | error c => rw [h1] at h; cases h
    | ok s1 =>
      have h' : l.foldlM g s1 = .ok st' := by rw [h1] at h; exact h
      obtain ⟨w1, e1⟩ := hg st x s1 h1
      obtain ⟨w2, e2⟩ := foldlM_grows g hg l s1 st' h'
      exact ⟨w1 ++ w2, by rw [e2, e1, List.append_assoc]⟩

/-- Write mode: the value region is apart from `cursor`, the slot, the encoding and the
shared reads (`WriteRegion`). -/
theorem region_apart (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (p : Address) (hp : Contract.DecodeValue.valueRegion m a p) :
    ¬Within a.cursor 16 p ∧ ¬Within a.slot 32 p ∧
      ¬Within (Contract.DecodeValue.pos m a) (Contract.DecodeValue.endAddr m a - Contract.DecodeValue.pos m a) p ∧
      ¬Contract.L0.sharedReads m a.ctx a.desc p := by
  obtain ⟨_, hap, _⟩ := (Contract.DecodeValue.writeRegion_iff m a).mp (writeRegion_of_entry m a he) hw1
  exact hap p hp

/-- **StoreOut, reference part.** Every byte the stores of a `WalkStoresIn` state leave is
below 2^64, in the value region, and apart from `cursor`, the slot, the encoding and the
shared reads. -/
theorem walkStoresIn_apart (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) {st : DState} (si : WalkStoresIn m a st) :
    ∀ x y, lastStore st.writes x = some y →
      x < 2 ^ 64 ∧ Contract.DecodeValue.valueRegion m a (addr x) ∧ ¬Within a.cursor 16 (addr x) ∧
        ¬Within a.slot 32 (addr x) ∧
        ¬Within (Contract.DecodeValue.pos m a) (Contract.DecodeValue.endAddr m a - Contract.DecodeValue.pos m a)
          (addr x) ∧ ¬Contract.L0.sharedReads m a.ctx a.desc (addr x) := by
  intro x y h
  obtain ⟨h1, h2⟩ := si hw1 x y h
  exact ⟨h1, h2, region_apart m a he hw1 _ h2⟩

/-- `WalkStoresIn` after one store whose bytes lie in the value region. -/
theorem walkStoresIn_store {m : Memory} {a : Contract.DecodeValue.Args} {st : DState} (si : WalkStoresIn m a st)
    (w : Nat × ByteArray)
    (hw : Contract.DecodeValue.writes m a = true → ∀ k, k < w.2.size →
      w.1 + k < 2 ^ 64 ∧ Contract.DecodeValue.valueRegion m a (addr (w.1 + k))) :
    WalkStoresIn m a (st.store w) := by
  intro hw1 x y hx
  change lastStore (st.writes ++ [w]) x = some y at hx
  rw [lastStore_append] at hx
  cases hl : lastStore [w] x with
  | some z =>
    obtain ⟨w', hw', h1, h2⟩ := lastStore_mem [w] x z hl
    rw [List.mem_singleton] at hw'
    rw [hw'] at h1 h2
    have := hw hw1 (x - w.1) (by omega)
    rw [show w.1 + (x - w.1) = x by omega] at this
    exact this
  | none =>
    rw [hl] at hx
    simp only [Option.none_or] at hx
    exact si hw1 x y hx

/-- `WalkStoresIn` after a child call of the top step (the child's stores lie in its region,
inside the caller's value region). -/
theorem walkStoresIn_call {m : Memory} {a : Contract.DecodeValue.Args} (he : Contract.DecodeValue.entry m a)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' st'' : DState} (h : CallSite.DecodeChild.TopCall m a j t sc st')
    (hok : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc st' = .ok st'')
    (si : WalkStoresIn m a st') : WalkStoresIn m a st'' := by
  intro hw x y hx
  obtain ⟨_, _, _, _, v, N, hN64, _, hmap, hstep⟩ := write_inside_entry m a he hw
  obtain ⟨_, hN, hE⟩ := callOk_of_entry m a he []
  have hacc := CallSite.DecodeRel.call_acc hN hE hstep h
  obtain ⟨_, hreg, st2, hw2, _, ws, hws, hin⟩ := room_clause hN hE _ j t sc st' hacc hN64
  have e2 : st2 = st'' := by
    rw [hok] at hw2; cases hw2; rfl
  subst e2
  rw [hws, lastStore_append] at hx
  cases hl : lastStore ws x with
  | some z =>
    obtain ⟨h1, h2⟩ := hreg x (hin x (by rw [hl]; simp))
    have hx64 : x < 2 ^ 64 := by omega
    refine ⟨hx64, CallSite.DecodeChild.parent_region m a (nodeIndex_lt_of_entry m a he) hmap (addr x) ?_ ?_⟩
    · simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]; exact h1
    · simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]; exact h2
  | none =>
    rw [hl] at hx
    simp only [Option.none_or] at hx
    exact si hw x y hx

/-- **Prefix states.** In write mode, a state whose stores stand in front of the stores of
the accepted walk (`r.writes = st.writes ++ ws`; `walk_grows` and `foldlM_grows` give this
for the states inside the run) meets `WalkStoresIn`. -/
theorem walkStoresIn_prefix (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (r : DState)
    (hr : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok r)
    (st : DState) (ws : List (Nat × ByteArray)) (hws : r.writes = st.writes ++ ws) : WalkStoresIn m a st := by
  intro _ x y hx
  obtain ⟨w, hwm, h1, h2⟩ := lastStore_mem st.writes x y hx
  have hwm' : w ∈ r.writes := by rw [hws]; exact List.mem_append_left _ hwm
  obtain ⟨hx64, _⟩ := stores_nat m a he hw1 r hr w hwm' x h1 h2
  refine ⟨hx64, stores_in_region m a he hw1 r hr w hwm' (addr x) ?_⟩
  unfold Within
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]
  exact ⟨h1, h2⟩

end

end Ssz.Proofs.Reference.DecodeRequests
