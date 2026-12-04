import SszProofs.Reference.CallSiteDecodeMeasure

/-!
Call-site lemmas, decode part 7: `ssz_decode_value` → `ssz_decode_value` in write mode
(`ctx.write` 1), every call site of `DecCall`.

`write_inside_entry` gives the caller an interval `[v, N)` inside its value region such
that every call of its walk meets `AccOk` for it; `call_acc` gives that to the `DecCall`
child, and `room_clause` its room. The child's ghost room is `childRoom`: none for a
fixed-size type, `N − cursor.next` in place, `N − slot.p` nested. With it the child meets
`WriteRegion` (its region lies in `[v, N)`, so in the caller's region, and every byte its
reference writes lies there: `ref_region`) and `WriteOk` (the walk accepts the call, `ref_walk`
gives the reference's `cursor.next`, a fixed-size value keeps `cursor.next`, a variable-size
one ends at most at `N < 2^64`).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.DecodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes
  Ssz.Proofs.Reference.DecodeEntry Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.Measure
  Ssz.Proofs.Reference.CallSite.DecodeRel

/-- The ghost room of a child call whose value lies in `[v, N)`. -/
def childRoom (D : Descriptor) (j : Nat) (t : SlotRef) (st' : DState) (N : Nat) : Nat :=
  if t.form = formPlace then (if (nodeRec D j).sszSize ≠ 0 then 0 else N - st'.next) else N - t.p

theorem addr_toNat (q : Nat) (h : q < 2 ^ 64) : (addr q).toNat = q := by
  unfold addr; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- An address of `[v, N)` lies in the caller's value region (`write_inside_entry`'s map). -/
theorem parent_region (m : Memory) (a : DArgs)
    (hi : DecodeValue.nodeIndex m a < (DecodeValue.D m a).nodesCount) {v N : Nat}
    (hmap : ∀ x, v ≤ x → x < N → if (DecodeValue.slotRef m a).form = formPlace then
        ((DecodeValue.slotRef m a).p ≤ x ∧ x < (DecodeValue.slotRef m a).p +
          inPlaceOf (DecodeValue.D m a) (DecodeValue.nodeIndex m a) (DecodeValue.slotRef m a)) ∨
          (DecodeValue.next m a ≤ x ∧ x < DecodeValue.next m a + a.room)
      else (DecodeValue.slotRef m a).p ≤ x ∧ x < (DecodeValue.slotRef m a).p + a.room)
    (p : Address) (h1 : v ≤ p.toNat) (h2 : p.toNat < N) : DecodeValue.valueRegion m a p := by
  have hx := hmap _ h1 h2
  unfold DecodeValue.valueRegion DecodeValue.inPlace
  rw [DecodeEntry3.node_getD_eq m a hi]
  generalize DecodeValue.slotRef m a = s at *
  generalize DecodeValue.D m a = D at *
  generalize DecodeValue.nodeIndex m a = i at *
  generalize DecodeValue.next m a = nx at *
  unfold inPlaceOf at hx
  unfold Within
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at hx ⊢
    rw [if_pos hpl] at hx
    by_cases hs0 : (nodeRec D i).sszSize ≠ 0
    · rw [if_pos hs0] at hx ⊢; exact hx
    · rw [if_neg hs0] at hx ⊢; exact hx
  · rw [if_neg hpl] at hx ⊢; exact hx

section
variable {m m' : Memory} {a : DArgs} {j sl : Nat} {t : SlotRef} {sc : Nat} {st' : DState}

theorem child_inPlace (hx : Context m a.ctx a.desc) (hs : ChildSetup m m' a sl t sc st')
    (hj : j < (DecodeValue.D m a).nodesCount) (room : Nat) :
    DecodeValue.inPlace m' (childArgs m a j sl room) =
      if (nodeRec (DecodeValue.D m a) j).sszSize ≠ 0 then (nodeRec (DecodeValue.D m a) j).memSize else 16 := by
  have h := child_nodeOf (room := room) hx hs hj
  unfold DecodeValue.nodeOf at h
  unfold DecodeValue.inPlace
  dsimp only
  rw [h]

/-- The child's value region lies in its `RegionOf` for `N`. -/
theorem child_vr {D : Descriptor} {N : Nat} (hx : Context m a.ctx a.desc) (hs : ChildSetup m m' a sl t sc st')
    (hD : DecodeValue.D m a = D) (hj : j < D.nodesCount)
    (hle1 : t.form = formPlace → (nodeRec D j).sszSize = 0 → st'.next ≤ N)
    (hle2 : t.form ≠ formPlace → t.p ≤ N) (p : Address)
    (hvr : DecodeValue.valueRegion m' (childArgs m a j sl (childRoom D j t st' N)) p) :
    RegionOf D j t st' N p.toNat := by
  obtain ⟨_, _, hr, _, _, hn, _, _⟩ := child_nums (j := j) (room := childRoom D j t st' N) hx hs
  have hinp := child_inPlace hx hs (by rw [hD]; exact hj) (childRoom D j t st' N)
  rw [hD] at hinp
  unfold DecodeValue.valueRegion at hvr
  rw [hr, hinp, hn] at hvr
  have hroom : (childArgs m a j sl (childRoom D j t st' N)).room = childRoom D j t st' N := rfl
  rw [hroom] at hvr
  unfold RegionOf inPlaceOf
  unfold childRoom Within at hvr
  by_cases hpl : t.form = formPlace
  · by_cases hs0 : (nodeRec D j).sszSize = 0
    · have := hle1 hpl hs0
      simp only [hpl, hs0, if_true, ne_eq, not_true_eq_false, if_false, true_and] at hvr ⊢
      rcases hvr with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, by omega⟩
    · simp only [hpl, hs0, if_true, ne_eq, not_false_eq_true, if_true] at hvr ⊢
      omega
  · have := hle2 hpl
    simp only [hpl, if_false] at hvr ⊢
    omega

end

end Ssz.Proofs.Reference.CallSite.DecodeChild
