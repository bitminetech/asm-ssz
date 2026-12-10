import SszProofs.Reference.DecodeComposesVarSeq

/-!
An accepted v0.1.0 decode of a fixed-size type reads exactly its fixed size, and its
scope is that size. The container walk reads a variable field's offset at the field's
SSZ offset from the container start; v0.1.0 reads it where the fixed fields before it
end. This fact makes the two the same place.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open EthLib.Serialization.Ssz Ssz.Reference

theorem readElems_rep (element : Desc) (w : Nat)
    (hc : ∀ data pos scope v p, V010.deser element data pos scope = .ok (v, p) → p = pos + w ∧ scope = w) :
    ∀ (count : Nat) (data : ByteArray) (pos : Nat) (vs : List Value) (q : Nat),
      V010.readElems element data pos (List.replicate count w) = .ok (vs, q) → q = pos + w * count
  | 0, data, pos, vs, q, h => by
    rw [List.replicate_zero, V010.readElems] at h
    cases h; simp
  | count + 1, data, pos, vs, q, h => by
    rw [List.replicate_succ, V010.readElems] at h
    cases hd : V010.deser element data pos w with
    | error f => rw [hd] at h; cases h
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hd] at h
      dsimp only at h
      have h1 := (hc data pos w v p hd).1
      cases hr : V010.readElems element data p (List.replicate count w) with
      | error f => rw [hr] at h; cases h
      | ok wq =>
        obtain ⟨ws, q'⟩ := wq
        rw [hr] at h
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
        have h2 := readElems_rep element w hc count data p ws q' hr
        rw [← h.2, h2, h1, Nat.mul_succ]
        omega

theorem readFields_fixed (data : ByteArray) :
    ∀ (fields : List Desc) (w : Nat), Desc.fieldsFixedSize fields = some w →
      (∀ f ∈ fields, ∀ w', f.fixedSize = some w' →
        ∀ pos scope v p, V010.deser f data pos scope = .ok (v, p) → p = pos + w' ∧ scope = w') →
      ∀ (pos : Nat) slots offsets n q, V010.readFields fields data pos = .ok (slots, offsets, n, q) →
        offsets = [] ∧ n = w ∧ q = pos + w
  | [], w, hw, _, pos, slots, offsets, n, q, h => by
    simp only [Desc.fieldsFixedSize, Option.some.injEq] at hw
    rw [V010.readFields] at h
    cases h; exact ⟨rfl, hw, by omega⟩
  | f :: rest, w, hw, hc, pos, slots, offsets, n, q, h => by
    simp only [Desc.fieldsFixedSize] at hw
    cases hf : f.fixedSize with
    | none => rw [hf] at hw; cases hw
    | some wf =>
      cases hr : Desc.fieldsFixedSize rest with
      | none => rw [hf, hr] at hw; cases hw
      | some wr =>
        rw [hf, hr] at hw
        simp only [Option.some.injEq] at hw
        rw [V010.readFields] at h
        simp only [hf] at h
        cases hd : V010.deser f data pos wf with
        | error x => rw [hd] at h; cases h
        | ok vp =>
          obtain ⟨v, p⟩ := vp
          rw [hd] at h
          dsimp only at h
          have h1 := (hc f (List.mem_cons_self ..) wf hf pos wf v p hd).1
          cases hrf : V010.readFields rest data p with
          | error x => rw [hrf] at h; cases h
          | ok r =>
            obtain ⟨slots', offs', n', q'⟩ := r
            rw [hrf] at h
            simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, ho, hn, hq⟩ := h
            obtain ⟨ho', hn', hq'⟩ := readFields_fixed data rest wr hr
              (fun g hg => hc g (List.mem_cons_of_mem _ hg)) p slots' offs' n' q' hrf
            refine ⟨by rw [← ho, ho'], by rw [← hn, hn', hw], by rw [← hq, hq', h1, ← hw]; omega⟩

/-- An accepted decode of a fixed-size type reads exactly its size, from a scope of
that size. -/
theorem consumes : ∀ (d : Desc) (w : Nat), d.fixedSize = some w →
    ∀ (data : ByteArray) (pos scope : Nat) (v : Value) (p : Nat),
      V010.deser d data pos scope = .ok (v, p) → p = pos + w ∧ scope = w
  | .bool, w, hw, data, pos, scope, v, p, h => by
    simp only [Desc.fixedSize, Option.some.injEq] at hw
    subst hw
    rw [V010.deser] at h
    split at h
    · cases h
    · rename_i hs
      dsimp only at h
      try unfold V010.boolBytes at h
      split at h
      · cases h
      · rename_i hsz
        refine ⟨?_, by simpa using hs⟩
        split at h <;> (try split at h) <;> simp only [Except.map, Except.ok.injEq, Prod.mk.injEq,
          reduceCtorEq] at h <;> (rw [← h.2]; simp at hsz ⊢; omega)
  | .uint width, w, hw, data, pos, scope, v, p, h => by
    simp only [Desc.fixedSize, Option.some.injEq] at hw
    subst hw
    rw [V010.deser] at h
    split at h
    · cases h
    · rename_i hs
      split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨h.2.symm, by simpa using hs⟩
  | .byteVector length, w, hw, data, pos, scope, v, p, h => by
    simp only [Desc.fixedSize, Option.some.injEq] at hw
    subst hw
    rw [V010.deser] at h
    split at h
    · cases h
    · rename_i hs
      have hs' : scope = length := by simpa using hs
      split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨by rw [← h.2, hs'], hs'⟩
  | .bitVector length, w, hw, data, pos, scope, v, p, h => by
    simp only [Desc.fixedSize, Option.some.injEq] at hw
    subst hw
    rw [V010.deser] at h
    split at h
    · cases h
    · rename_i hs
      have hs' : scope = (length + 7) / 8 := by simpa using hs
      split at h
      · cases h
      · unfold V010.bitVectorBytes at h
        split at h
        · cases h
        · simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨by rw [← h.2, hs'], hs'⟩
  | .vector element length, w, hw, data, pos, scope, v, p, h => by
    simp only [Desc.fixedSize] at hw
    cases he : element.fixedSize with
    | none => rw [he] at hw; cases hw
    | some we =>
      rw [he] at hw
      simp only [Option.map_some, Option.some.injEq] at hw
      rw [V010.deser] at h
      simp only [he] at h
      split at h
      · cases h
      · rename_i hs
        cases hr : V010.readElems element data pos (List.replicate length we) with
        | error f => rw [hr] at h; cases h
        | ok vq =>
          obtain ⟨vs, q⟩ := vq
          rw [hr] at h
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          have := readElems_rep element we (fun data pos scope v p hd => consumes element we he data pos scope v p hd)
            length data pos vs q hr
          refine ⟨by rw [← h.2, this, ← hw], by rw [← hw]; simpa using hs⟩
  | .container names fields, w, hw, data, pos, scope, v, p, h => by
    simp only [Desc.fixedSize] at hw
    rw [V010.deser] at h
    cases hr : V010.readFields fields data pos with
    | error f => rw [hr] at h; cases h
    | ok r =>
      obtain ⟨slots, offsets, n, q⟩ := r
      rw [hr] at h
      obtain ⟨ho, hn, hq⟩ := readFields_fixed data fields w hw
        (fun f hf w' hw' pos scope v p hd => consumes f w' hw' data pos scope v p hd) pos slots offsets n q hr
      subst ho
      simp only [List.isEmpty_nil, if_true] at h
      split at h
      · cases h
      · rename_i hs
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨by rw [← h.2, hq], by rw [← hn]; simpa using hs⟩
  | .byteList _, w, hw, _, _, _, _, _, _ => by simp [Desc.fixedSize] at hw
  | .bitList _, w, hw, _, _, _, _, _, _ => by simp [Desc.fixedSize] at hw
  | .list _ _, w, hw, _, _, _, _, _, _ => by simp [Desc.fixedSize] at hw
  | .progressiveBitList _, w, hw, _, _, _, _, _, _ => by simp [Desc.fixedSize] at hw
  | .progressiveList _ _, w, hw, _, _, _, _, _, _ => by simp [Desc.fixedSize] at hw
  | .progressiveContainer _ names fields, w, hw, data, pos, scope, v, p, h => by
    simp only [Desc.fixedSize] at hw
    rw [V010.deser] at h
    cases hr : V010.readFields fields data pos with
    | error f => rw [hr] at h; cases h
    | ok r =>
      obtain ⟨slots, offsets, n, q⟩ := r
      rw [hr] at h
      obtain ⟨ho, hn, hq⟩ := readFields_fixed data fields w hw
        (fun f hf w' hw' pos scope v p hd => consumes f w' hw' data pos scope v p hd) pos slots offsets n q hr
      subst ho
      simp only [List.isEmpty_nil, if_true] at h
      split at h
      · cases h
      · rename_i hs
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨by rw [← h.2, hq], by rw [← hn]; simpa using hs⟩
  | .compatibleUnion _ _, w, hw, _, _, _, _, _, _ => by simp [Desc.fixedSize] at hw
termination_by d => sizeOf d
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ fields›; simp_wf; omega)

end Ssz.Proofs.Reference.DecodeComposes
