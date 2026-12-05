import SszProofs.Reference.DecodeEntry2Room

/-!
Write mode with the new entry condition "when `ctx.write` is 1, the reference accepts,
with `cursor.next` after the call below 2^64 and within the room".

- `write_inside`: for a call meeting that condition, every call it makes, at every depth,
  meets `AccOk` for an interval `[v, N)` that lies in the call's own value region
  (`N ≤ 2^64`, `N < 2^64` for a variable-size value). With `room_clause` each of those
  calls then meets the room clause of the `ssz_decode_value` entry inside its parent's
  value region, with no further side condition.
- `write_pass_c7`: the write pass of `ssz_deserialize` meets the condition for its
  `DE_TOP` call: it is accepted (`write_pass_room`: the verdict does not depend on the
  value start, `TopComposes`), and `cursor.next` after it is `value + size < 2^64`.
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2

variable {D : Descriptor} {m : Memory} {e pos0 v N : Nat}

/-- The child function of `aWalk` one level down. -/
noncomputable def aChild (D : Descriptor) (m : Memory) (e pos0 v N F : Nat) (o : DecChild) : DecChild :=
  open Classical in
  fun j s' sc st' => if AccOk D m e pos0 v N F j s' sc st' then aWalk D m e pos0 v N o F j s' sc st'
    else o j s' sc st'

theorem aChild_agree (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F : Nat) (o : DecChild) :
    AgreeA D m e pos0 v N F (aChild D m e pos0 v N F o) := by
  intro j s sc st h
  unfold aChild
  simp only [if_pos h]
  exact aWalk_eq hN hE o F j s sc st h

/-- A variable-size value in place: its children lie at or after `cursor.next`. -/
theorem placevar_step (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) (hco : CallOk D e pos0 (F + 1) i s scope st) (hpl : s.form = formPlace)
    (hs : (nodeRec D i).sszSize = 0) (r : DState) (hr : decWalk D m e (F + 1) i s scope st = .ok r)
    (hrN : r.next ≤ N) (hvn : v ≤ st.next) (c : DecChild) (hc : AgreeA D m e pos0 v N F c) :
    decStep D m c e i s scope st = decStep D m (decWalk D m e F) e i s scope st := by
  obtain ⟨⟨⟨hi, hform, hwf, hpe, hpart⟩, hp0, hb1, hb2, hsc⟩, hF⟩ := hco
  unfold needW at hF
  rw [if_pos hpl] at hF
  rw [decWalk_succ] at hr
  obtain ⟨st'', hinner, _, hnx⟩ := finish_inv _ _ _ hr
  unfold decStep
  dsimp only at hinner ⊢
  simp only [hpl, ne_eq, not_true_eq_false, if_false, if_pos hs] at hinner ⊢
  rw [part_acc hN hE ⟨hb1, hb2⟩ i hi hwf hs F (by omega) (fun _ => by omega) c hc s.p s.b scope
    (by rcases hsc with h | h <;> omega) st st'' ⟨hp0, hpe, hvn⟩ hinner (by omega)]

/-- Task 3a with no side condition: a call in write mode that meets the new entry
condition (accepted, `cursor.next` after below 2^64 and within the room) makes no call at
any depth outside `AccOk` for an interval `[v, N)` inside its own value region. -/
theorem write_inside (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) (hco : CallOk D e pos0 (F + 1) i s scope st) (r : DState)
    (hr : decWalk D m e (F + 1) i s scope st = .ok r) (hr64 : r.next < 2 ^ 64) (room : Nat)
    (hroom : if s.form = formPlace then r.next ≤ st.next + room else r.next ≤ s.p + room)
    (hfits : if s.form = formPlace then Fits s.p (inPlaceOf D i s) ∧ Fits st.next room else Fits s.p room) :
    ∃ v N, N ≤ 2 ^ 64 ∧ ((nodeRec D i).sszSize = 0 → N < 2 ^ 64) ∧
      (∀ x, v ≤ x → x < N → if s.form = formPlace then
          (s.p ≤ x ∧ x < s.p + inPlaceOf D i s) ∨ (st.next ≤ x ∧ x < st.next + room)
        else s.p ≤ x ∧ x < s.p + room) ∧
      ∀ o, decStep D m (aChild D m e pos0 v N F o) e i s scope st = decStep D m (decWalk D m e F) e i s scope st := by
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at hroom hfits
    have hnx := next_ge_of_walk D m hN hE e (F + 1) i s scope st r hco.1.1 hpl hco.2 hr
    by_cases hs : (nodeRec D i).sszSize = 0
    · refine ⟨st.next, r.next, by omega, fun _ => hr64, fun x h1 h2 => ?_, fun o => ?_⟩
      · rw [if_pos hpl]; exact Or.inr ⟨h1, by omega⟩
      · exact placevar_step hN hE F i s scope st hco hpl hs r hr (Nat.le_refl _) (Nat.le_refl _) _
          (aChild_agree hN hE F o)
    · have hin : inPlaceOf D i s = (nodeRec D i).memSize := by unfold inPlaceOf; rw [if_pos hpl, if_pos hs]
      refine ⟨s.p, s.p + inPlaceOf D i s, by unfold Fits at hfits; omega, fun h => absurd h hs,
        fun x h1 h2 => by rw [if_pos hpl]; exact Or.inl ⟨h1, h2⟩, fun o => ?_⟩
      have hacc : AccOk D m e pos0 s.p (s.p + inPlaceOf D i s) (F + 1) i s scope st :=
        ⟨hco, ⟨r, hr, Or.inl hs⟩, Nat.le_refl _, Nat.le_refl _, fun _ h => absurd h hs⟩
      exact aWalk_eq hN hE o (F + 1) i s scope st hacc
  · rw [if_neg hpl] at hroom hfits
    have hnx := nonplace_next hN hE (F + 1) i s scope st r hco hpl hr
    refine ⟨s.p, r.next, by omega, fun _ => hr64, fun x h1 h2 => by rw [if_neg hpl]; exact ⟨h1, by omega⟩,
      fun o => ?_⟩
    have hacc : AccOk D m e pos0 s.p r.next (F + 1) i s scope st :=
      ⟨hco, ⟨r, hr, Or.inr (Nat.le_refl _)⟩, Nat.le_refl _,
        by unfold inPlaceOf; rw [if_neg hpl]; omega, fun h => absurd h hpl⟩
    exact aWalk_eq hN hE o (F + 1) i s scope st hacc

/-- The write pass of `ssz_deserialize` meets the write-mode entry condition for its
`DE_TOP` call: accepted, with `cursor.next` after at most `value + size < 2^64` (room
`size` for a variable-size root, none for a fixed-size root whose `cursor.next` stays
`value + mem_size = value + size`). -/
theorem write_pass_c7 (m : Memory) (a : Contract.Deserialize.Args) (he : Contract.Deserialize.entry m a)
    (st0 : DState) (size : Nat)
    (h0 : deTopWalk (descriptorAt m a.type) m 0 (a.serialized + byteListOffset m a.serialized)
      (byteListCount m a.serialized) = .ok (st0, size))
    (hroom : ¬((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 ∧
      u64At m a.value < size)) :
    a.value + size < 2 ^ 64 ∧
      ∃ r, decWalk (descriptorAt m a.type) m (a.serialized + byteListOffset m a.serialized +
        byteListCount m a.serialized) (valueFuel (descriptorAt m a.type)) (descriptorAt m a.type).root
        (if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then
          ⟨a.value, a.value, formPlace⟩ else ⟨a.value, a.value, formTop⟩)
        (byteListCount m a.serialized)
        ⟨a.serialized + byteListOffset m a.serialized,
          if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then
            a.value + (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize else 0, []⟩ = .ok r ∧
        r.next ≤ a.value + size := by
  have hent := he
  obtain ⟨hdv, _, _, _, _, _, _, _, _, _, _, hend, _⟩ := he
  obtain ⟨hlt, st, hst⟩ := write_pass_room m a hent st0 size h0 hroom
  have hacc := top_acc m a.type a.value _ _ hdv (MerkleWalkBounds.u64At_lt _ _) hend st size hst
  obtain ⟨hco, ⟨r, hr, hrN⟩, _, hin, _⟩ := hacc
  refine ⟨hlt, r, hr, ?_⟩
  rcases hrN with hs | h'
  · have hN : MerkleSeq.AllValid (descriptorAt m a.type) := allValid_of m _ hdv
    have hE : (descriptorAt m a.type).NoEmptyVector := noEmpty_of m _ hdv
    have := (fixed_acc hN hE _ _ _ _ _ _ hco hs hr).1
    rw [this]
    simp only [if_pos hs] at hin ⊢
    unfold inPlaceOf at hin
    rw [if_pos rfl, if_pos hs] at hin
    exact hin
  · exact h'

end Ssz.Proofs.Reference.DecodeEntry2
