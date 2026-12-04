import SszProofs.Reference.DecodeEntry2Links
import SszProofs.Reference.DecodeEntry2Top
import SszProofs.Reference.DecodeEntry2Write
import SszProofs.Reference.DecodeStoresMain

/-!
From the `ssz_decode_value` contract entry to the walk-level conditions, and from them to
the contract result with no side condition.

- `nodeOf_eq`, `node_getD_eq`: the entry's node is `nodeRec` of its index.
- `mok_of_entry`: in measure mode (`ctx.write` 0) the call meets `MOk` (`MeasureOk` gives
  `MB`), so by `mWalk_eq` every call it makes, at every depth, meets `MOk`.
- `walk_of_write`: in write mode (`ctx.write` 1) the walk accepts, with `cursor.next` after
  below 2^64 and within the room (`WriteOk` through `DecodeComposes`).
- `write_inside_entry`: in write mode every call the walk makes, at every depth, meets
  `AccOk` for an interval inside the call's value region (`write_inside`); with
  `room_clause` each of them meets the room clause of the entry.
- `walk_bounds_entry`: in both modes `cursor.pos` and `cursor.next` after an accepted walk
  are below 2^64.
- `decodeValue_link_entry`: the contract result from the walk's verdict, with the two
  cursor words given as plain `u64At` equalities: their `HoldsU64` bounds come from the
  entry.

- `walk_of_reference`, `reference_next_lt`: an accepted reference is the walk; its final
  `cursor.pos` and `cursor.next` are below 2^64.
- `*_entry_projects`: every conjunct of the three decode entries projects.

Elaboration traps (each one a `whnf` timeout): a type headed by an `if` on a number read
from memory (the slot's form, the node's `ssz_size`) makes `whnf` evaluate the descriptor
readers. It happens when an application's result type is such an `if` (so `MB` is now
irreducible), on `h.1` of a conjunction whose left part is such an `if` (use `obtain`), on
`by_cases` and on `isDefEq` of two such `if`s that differ. The proofs here `generalize` the
memory reads (`D m a`, `slotRef m a`, `next m a`, ...) to variables before any case split.
-/
namespace Ssz.Proofs.Reference.DecodeEntry3

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2 Ssz.Proofs.Reference.DecodeEntry2

/-! ## The entry's node -/

theorem node_getD_eq (m : Memory) (a : Contract.DecodeValue.Args)
    (hi : Contract.DecodeValue.nodeIndex m a < (Contract.DecodeValue.D m a).nodesCount) :
    (((Contract.DecodeValue.D m a).node? (Contract.DecodeValue.nodeIndex m a)).getD default) =
      nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a) := by
  have h : (Contract.DecodeValue.D m a).node? (Contract.DecodeValue.nodeIndex m a) =
      some (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)) := by
    unfold Descriptor.node?; exact if_pos hi
  rw [h]; rfl

theorem nodeOf_eq (m : Memory) (a : Contract.DecodeValue.Args)
    (hi : Contract.DecodeValue.nodeIndex m a < (Contract.DecodeValue.D m a).nodesCount) :
    Contract.DecodeValue.nodeOf m a =
      nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a) := by
  unfold Contract.DecodeValue.nodeOf; exact node_getD_eq m a hi

theorem nodeIndex_lt_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a) :
    Contract.DecodeValue.nodeIndex m a < (Contract.DecodeValue.D m a).nodesCount := by
  obtain ⟨_, hnode, _⟩ := he
  exact nodeIndex_lt _ _ hnode

/-! ## Projections of the entry (each named part once) -/

theorem writeRegion_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a) :
    Contract.DecodeValue.WriteRegion m a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he
  exact h

theorem nodeBounds_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a) :
    Contract.DecodeValue.NodeBounds m a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he
  exact h

theorem writeOk_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a) :
    Contract.DecodeValue.WriteOk m a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he
  exact h

theorem measureOk_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a) :
    Contract.DecodeValue.MeasureOk m a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he
  exact h

theorem writeAligned_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a) :
    Contract.DecodeValue.WriteAligned m a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he
  exact h

/-- Conjunct 24 (finding `PartBase` / `PlaceBase`): a variable-size value in place has its
offset base at or below its `PartRef`. -/
theorem placeBase_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a) :
    (Contract.DecodeValue.slotRef m a).form = formPlace → (Contract.DecodeValue.nodeOf m a).sszSize = 0 →
      (Contract.DecodeValue.slotRef m a).b ≤ (Contract.DecodeValue.slotRef m a).p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he
  exact h

/-- Conjunct 25 (finding `fend`): the descriptor ends below address 2^64. -/
theorem descEnd_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a) :
    a.desc + (Contract.DecodeValue.D m a).size < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := he
  exact h

theorem vfB_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a) :
    VfB (Contract.DecodeValue.D m a) := by
  obtain ⟨_, _, h⟩ := (Contract.DecodeValue.nodeBounds_iff m a).mp (nodeBounds_of_entry m a he)
  exact h

/-! ## Measure mode -/

/-- `cursor.next` at entry is a u64. -/
theorem next_lt (m : Memory) (a : Contract.DecodeValue.Args) : Contract.DecodeValue.next m a < 2 ^ 64 := by
  unfold Contract.DecodeValue.next cursorNext u64At
  exact MerklePacked.readLE_lt m 8 (a.cursor + 8)

/-- `MeasureOk` gives `MB` for the call (any store list). -/
theorem mb_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw0 : Contract.DecodeValue.writes m a = false) (w : List (Nat × ByteArray)) :
    MB (Contract.DecodeValue.D m a) (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, w⟩ := by
  have hi := nodeIndex_lt_of_entry m a he
  have hmo := (Contract.DecodeValue.measureOk_iff m a).mp (measureOk_of_entry m a he) hw0
  rw [nodeOf_eq m a hi] at hmo
  clear he hi
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  exact mb_of _ _ _ _ _ hmo.1 hmo.2

/-- Measure mode: the call meets `MOk` with `pos0 = cursor.pos` and the walk fuel
`valueFuel`, with the descriptor facts `mWalk_eq` takes. -/
theorem mok_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw0 : Contract.DecodeValue.writes m a = false) (w : List (Nat × ByteArray)) :
    MOk (Contract.DecodeValue.D m a) (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.pos m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, w⟩ ∧
      MerkleSeq.AllValid (Contract.DecodeValue.D m a) ∧ (Contract.DecodeValue.D m a).NoEmptyVector ∧
      VfB (Contract.DecodeValue.D m a) := by
  obtain ⟨hco, hN, hE, _⟩ := callOk_of_entry m a he w
  exact ⟨⟨hco, mb_of_entry m a he hw0 w⟩, hN, hE, vfB_of_entry m a he⟩

/-- Measure mode: an accepted walk leaves `cursor.next` below 2^64 (a fixed-size type
keeps the caller's `cursor.next`, a u64; a variable-size type ends below 2^62). -/
theorem measure_next_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw0 : Contract.DecodeValue.writes m a = false) (st : DState)
    (hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) :
    st.next < 2 ^ 64 := by
  obtain ⟨hmok, hN, hE, _⟩ := mok_of_entry m a he hw0 []
  have hnx : Contract.DecodeValue.next m a < 2 ^ 64 := next_lt m a
  clear he
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  obtain ⟨h1, h2⟩ := measure_next_lt hN hE hmok hw
  rcases Classical.em ((nodeRec D i).sszSize = 0) with hs | hs
  · have := h2 hs; omega
  · have := h1 hs; simp only at this; omega

/-! ## The reference is the walk -/

/-- When the reference accepts, the walk from the entry's cursor accepts with the same
`cursor.pos` and `cursor.next` (`DecodeComposes`). -/
theorem walk_of_reference (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (r : Decoded) (hr : Contract.DecodeValue.reference m a = .ok r) :
    ∃ st, decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st ∧
      st.pos = r.pos ∧ st.next = r.next := by
  obtain ⟨⟨hdv, _⟩, hnode, _, _, _, _, hpe, _, hform, _, _, _, hpart, _, hwf, _⟩ := he
  have hi := nodeIndex_lt _ _ hnode
  have hnr := node_getD_eq m a hi
  obtain ⟨_, hok⟩ := decodeComposes m a.desc _ _ _ _ _ _ hdv hi hpe
    (by simp only [Contract.DecodeValue.D] at hform hnr; rw [hnr] at hform; exact hform) hwf (by
    intro h1 h2; apply hpart h1; simp only [Contract.DecodeValue.D] at h2 hnr ⊢; rw [hnr]; exact h2)
  have hr' : decodeValue (descriptorAt m a.desc) m (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) (Contract.DecodeValue.pos m a)
      (Contract.DecodeValue.next m a) (Contract.DecodeValue.endAddr m a) = .ok r := by
    unfold Contract.DecodeValue.reference at hr; exact hr
  obtain ⟨st, hst, hp, hnx, _⟩ := hok r hr'
  exact ⟨st, hst, hp, hnx⟩

/-! ## Write mode -/

/-- Write mode: the walk accepts, with `cursor.next` after below 2^64 and within the room
(`WriteOk`, the reference being the walk by `DecodeComposes`). -/
theorem walk_of_write (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) :
    ∃ r, decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok r ∧ r.next < 2 ^ 64 ∧
      (if (Contract.DecodeValue.slotRef m a).form = formPlace then
        r.next ≤ Contract.DecodeValue.next m a + a.room
      else r.next ≤ (Contract.DecodeValue.slotRef m a).p + a.room) := by
  have hwo := (Contract.DecodeValue.writeOk_iff m a).mp (writeOk_of_entry m a he) hw1
  obtain ⟨r, hr, h64, hroom⟩ := hwo
  obtain ⟨st, hst, _, hnx⟩ := walk_of_reference m a he r hr
  clear he hr
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  refine ⟨st, hst, by rw [hnx]; exact h64, ?_⟩
  rw [hnx]; exact hroom

/-- Write mode, the room clause of every call inside: the walk (fuel `F + 1 = valueFuel`)
accepts, `cursor.next` after is below 2^64, and every call the top step makes, at every
depth, meets `AccOk` for an interval `[v, N)` inside the call's value region
(`write_inside`). `room_clause` then gives each of those calls the room clause of the
entry. -/
theorem write_inside_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) :
    valueFuel (Contract.DecodeValue.D m a) = (4 * (Contract.DecodeValue.D m a).nodesCount + 7) + 1 ∧
    ∃ r, decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        ((4 * (Contract.DecodeValue.D m a).nodesCount + 7) + 1) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok r ∧
      r.next < 2 ^ 64 ∧
      ∃ v N, N ≤ 2 ^ 64 ∧
        ((nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).sszSize = 0 → N < 2 ^ 64) ∧
        (∀ x, v ≤ x → x < N → if (Contract.DecodeValue.slotRef m a).form = formPlace then
            ((Contract.DecodeValue.slotRef m a).p ≤ x ∧ x < (Contract.DecodeValue.slotRef m a).p +
              inPlaceOf (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)
                (Contract.DecodeValue.slotRef m a)) ∨
              (Contract.DecodeValue.next m a ≤ x ∧ x < Contract.DecodeValue.next m a + a.room)
          else (Contract.DecodeValue.slotRef m a).p ≤ x ∧ x < (Contract.DecodeValue.slotRef m a).p + a.room) ∧
        ∀ o, decStep (Contract.DecodeValue.D m a) m
            (aChild (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.pos m a)
              v N (4 * (Contract.DecodeValue.D m a).nodesCount + 7) o)
            (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.nodeIndex m a) (Contract.DecodeValue.slotRef m a)
            (Contract.DecodeValue.scope m a) ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ =
          decStep (Contract.DecodeValue.D m a) m
            (decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
              (4 * (Contract.DecodeValue.D m a).nodesCount + 7))
            (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.nodeIndex m a) (Contract.DecodeValue.slotRef m a)
            (Contract.DecodeValue.scope m a) ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ := by
  have hi := nodeIndex_lt_of_entry m a he
  obtain ⟨r, hr, h64, hroom⟩ := walk_of_write m a he hw1
  -- `obtain`, not `.1`: the projection's elaboration puts the `if` on the slot's form in `whnf`.
  obtain ⟨hwr, _⟩ := (Contract.DecodeValue.writeRegion_iff m a).mp (writeRegion_of_entry m a he) hw1
  obtain ⟨hco, hN, hE, _⟩ := callOk_of_entry m a he []
  simp only [Contract.DecodeValue.inPlace, node_getD_eq m a hi] at hwr
  clear he hi
  -- Every number read from memory becomes a variable: no `whnf` below can evaluate the
  -- descriptor or the slot.
  generalize Contract.DecodeValue.D m a = D at *
  generalize Contract.DecodeValue.slotRef m a = s at *
  generalize Contract.DecodeValue.next m a = nx at *
  generalize Contract.DecodeValue.pos m a = ps at *
  generalize Contract.DecodeValue.endAddr m a = e at *
  generalize Contract.DecodeValue.scope m a = sc at *
  generalize Contract.DecodeValue.nodeIndex m a = i at *
  have hF : valueFuel D = (4 * D.nodesCount + 7) + 1 := by unfold valueFuel; omega
  rw [hF] at hr hco
  have hfits : if s.form = formPlace then Fits s.p (inPlaceOf D i s) ∧ Fits nx a.room else Fits s.p a.room := by
    rcases Classical.em (s.form = formPlace) with hpl | hpl
    · rw [if_pos hpl] at hwr ⊢
      unfold inPlaceOf; rw [if_pos hpl]
      exact hwr
    · rw [if_neg hpl] at hwr ⊢; exact hwr
  exact ⟨hF, r, hr, h64, write_inside hN hE _ _ _ _ _ hco r hr h64 a.room hroom hfits⟩

/-! ## Both modes: the cursor words after an accepted walk -/

/-- After an accepted walk, `cursor.pos` and `cursor.next` are below 2^64, in both modes. -/
theorem walk_bounds_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (st : DState)
    (hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) :
    st.pos < 2 ^ 64 ∧ st.next < 2 ^ 64 := by
  obtain ⟨hco, hN, hE, _⟩ := callOk_of_entry m a he []
  have hp := (acc_pos hN hE _ _ _ _ _ _ hco hw).2
  have hend : Contract.DecodeValue.endAddr m a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he
    exact h
  refine ⟨by omega, ?_⟩
  cases hwr : Contract.DecodeValue.writes m a with
  | false => exact measure_next_entry m a he hwr st hw
  | true =>
    obtain ⟨r, hr, h64, _⟩ := walk_of_write m a he hwr
    rw [hr] at hw
    cases hw
    exact h64

/-! ## The contract result from the entry alone -/

/-- `ssz_decode_value` through the walk, from the entry alone (both modes): the contract
result from the walk's verdict, with `cursor.pos` and `cursor.next` in `m'` given as plain
`u64At` equalities. Their `HoldsU64` bounds come from the entry (`walk_bounds_entry`). -/
theorem decodeValue_link_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (status : Nat) (m' : Memory)
    (hw : match decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ with
      | .ok st => status = Status.OK ∧ u64At m' a.cursor = st.pos ∧ u64At m' (a.cursor + 8) = st.next ∧
          (Contract.DecodeValue.writes m a = true → HoldsStores m' st.writes)
      | .error c => status = c) :
    Contract.DecodeValue.spec.result m a status m' := by
  apply decodeValue_link m a he status m'
  cases hwk : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
      ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ with
  | error c => rw [hwk] at hw; exact hw
  | ok st =>
    rw [hwk] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    obtain ⟨b1, b2⟩ := walk_bounds_entry m a he st hwk
    exact ⟨h1, ⟨b1, h2⟩, ⟨b2, h3⟩, h4⟩

/-- Measure mode in the contract's own words: when the reference accepts, its final
`cursor.next` is below 2^64, so the `HoldsU64` of `result` asks only `u64At`. -/
theorem reference_next_lt (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (r : Decoded) (hr : Contract.DecodeValue.reference m a = .ok r) : r.pos < 2 ^ 64 ∧ r.next < 2 ^ 64 := by
  obtain ⟨st, hst, hp, hnx⟩ := walk_of_reference m a he r hr
  obtain ⟨b1, b2⟩ := walk_bounds_entry m a he st hst
  rw [← hp, ← hnx]
  exact ⟨b1, b2⟩

/-! ## Every conjunct of the three entries projects (elaboration check) -/

/-- Each of the 25 conjuncts of the `ssz_decode_value` entry projects with no `whnf`
blow-up; the five named parts stay folded. -/
theorem decodeValue_entry_projects (m : Memory) (a : Contract.DecodeValue.Args)
    (he : Contract.DecodeValue.entry m a) : True := by
  have _h1 := he.1
  have _h2 := he.2.1
  have _h3 := he.2.2.1
  have _h4 := he.2.2.2.1
  have _h5 := he.2.2.2.2.1
  have _h6 := he.2.2.2.2.2.1
  have _h7 := he.2.2.2.2.2.2.1
  have _h8 := he.2.2.2.2.2.2.2.1
  have _h9 := he.2.2.2.2.2.2.2.2.1
  have _h10 := he.2.2.2.2.2.2.2.2.2.1
  have _h11 := he.2.2.2.2.2.2.2.2.2.2.1
  have _h12 := he.2.2.2.2.2.2.2.2.2.2.2.1
  have _h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h14 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h15 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h16 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h17 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h18 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h19 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h20 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h21 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h22 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h23 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h24 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h25 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  trivial

/-- Each of the 18 conjuncts of the `ssz_deserialize` entry projects. -/
theorem deserialize_entry_projects (m : Memory) (a : Contract.Deserialize.Args)
    (he : Contract.Deserialize.entry m a) : True := by
  have _h1 := he.1
  have _h2 := he.2.1
  have _h3 := he.2.2.1
  have _h4 := he.2.2.2.1
  have _h5 := he.2.2.2.2.1
  have _h6 := he.2.2.2.2.2.1
  have _h7 := he.2.2.2.2.2.2.1
  have _h8 := he.2.2.2.2.2.2.2.1
  have _h9 := he.2.2.2.2.2.2.2.2.1
  have _h10 := he.2.2.2.2.2.2.2.2.2.1
  have _h11 := he.2.2.2.2.2.2.2.2.2.2.1
  have _h12 := he.2.2.2.2.2.2.2.2.2.2.2.1
  have _h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h14 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h15 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h16 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h17 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h18 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  trivial

/-- Each of the 17 conjuncts of the `ssz_deserialize_size` entry projects. -/
theorem deserializeSize_entry_projects (m : Memory) (a : Contract.DeserializeSize.Args)
    (he : Contract.DeserializeSize.entry m a) : True := by
  have _h1 := he.1
  have _h2 := he.2.1
  have _h3 := he.2.2.1
  have _h4 := he.2.2.2.1
  have _h5 := he.2.2.2.2.1
  have _h6 := he.2.2.2.2.2.1
  have _h7 := he.2.2.2.2.2.2.1
  have _h8 := he.2.2.2.2.2.2.2.1
  have _h9 := he.2.2.2.2.2.2.2.2.1
  have _h10 := he.2.2.2.2.2.2.2.2.2.1
  have _h11 := he.2.2.2.2.2.2.2.2.2.2.1
  have _h12 := he.2.2.2.2.2.2.2.2.2.2.2.1
  have _h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h14 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h15 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h16 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have _h17 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  trivial

end Ssz.Proofs.Reference.DecodeEntry3
