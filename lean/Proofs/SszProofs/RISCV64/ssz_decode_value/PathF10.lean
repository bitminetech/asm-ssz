import SszProofs.RISCV64.ssz_decode_value.PathF4

/-! Group F, the walk side of labels 47 and 49 (no machine): the variable fields, their
spans, the checks of label 47 and the bodies of label 49 as loops, and pass 1's cursor.

- `fR C k hk`: field record `k` (use it in proof text).
- `VL C`: the variable fields of the container; `spF C`: their spans (`varSpans`) with
  the encoding start `pos C.m C.a`; `rest47 C st1`: the verdict of label 40 once the first
  offset is checked.
- `vs_len`, `vs_get`, `stopOf_lt`, `stopOf_last`: the span `k` of a list of fields.
- `chk_ok`, `chk_bad`: one more span check.
- `bod_succ`, `bod_err`, `bod_all`: one more body of label 49.
- `PosF C i k`: record `i` is the variable field `k` (`posF_lt`, `posF_get`, `posF_next`,
  `posF_last`, `posF_first`).
- `fieldsAt40`, `take_succ_sum`.
- `passPos : PassPos` (pass 1 moves `cursor.pos` by the field widths, within `ctx.end`).
-/

namespace Ssz.RISCV64.ssz_decode_value

open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Bytes)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Field record `k` with its bound named. In proof text `(fRecs C)[k]` runs
`get_elem_tactic`, whose `assumption` can time out comparing the bound with other `<`
hypotheses (descriptor reads); `fR C k hk` unfolds to it by reducible unfolding. -/
abbrev fR (C : Call) (k : Nat) (h : k < (fRecs C).length) : TypeField := (fRecs C)[k]

/-- The variable fields of the container. -/
abbrev VL (C : Call) : List TypeField := (fRecs C).filter fieldVariable

/-- The end of span `k`: the offset of the next field, or the scope. -/
def stopOf (m : Bytes) (e sc : Nat) (l : List TypeField) (k : Nat) : Nat :=
  match l[k + 1]? with
  | none => sc
  | some g => u32At m (e + g.sszOffset)

/-- The spans of the variable fields. -/
@[irreducible] def spF (C : Call) : List (TypeField × Nat × Nat) := varSpans C.m (pos C.m C.a) (scope C.m C.a) (VL C)

/-- The verdict of label 40 once the first offset is checked. -/
def rest47 (C : Call) (st1 : DState) : Except Nat DState :=
  match checkSpans (spF C) with
  | .error c => .error c
  | .ok () => decBodies (childOf C) (sl C).p (spF C) st1

/-! ## Spans -/

theorem vs_len (m : Bytes) (e sc : Nat) : ∀ l : List TypeField, (varSpans m e sc l).length = l.length
  | [] => rfl
  | f :: rest => by
    simp only [varSpans, List.length_cons]
    rw [vs_len m e sc rest]

theorem vs_get (m : Bytes) (e sc : Nat) : ∀ (l : List TypeField) (k : Nat) (hk : k < l.length),
    (varSpans m e sc l)[k]'(by rw [vs_len]; exact hk) =
      (l[k], u32At m (e + (l[k]).sszOffset), stopOf m e sc l k)
  | [], k, hk => absurd hk (by simp)
  | f :: rest, 0, _ => by
    cases rest with
    | nil => rfl
    | cons g rest' => rfl
  | f :: rest, k + 1, hk => by
    simp only [varSpans, List.getElem_cons_succ]
    rw [vs_get m e sc rest k (by simp at hk; omega)]
    rfl

theorem stopOf_lt {m : Bytes} {e sc : Nat} {l : List TypeField} {k : Nat} (h : k + 1 < l.length) :
    stopOf m e sc l k = u32At m (e + (l[k + 1]).sszOffset) := by
  unfold stopOf; rw [List.getElem?_eq_getElem h]

theorem stopOf_last {m : Bytes} {e sc : Nat} {l : List TypeField} {k : Nat} (h : l.length ≤ k + 1) :
    stopOf m e sc l k = sc := by
  unfold stopOf; rw [List.getElem?_eq_none h]

/-! ## Label 47: the span checks -/

theorem chk_ok (l : List (TypeField × Nat × Nat)) {k : Nat} (hk : k < l.length) (h : ¬(l[k]).2.2 < (l[k]).2.1) :
    checkSpans (l.drop k) = checkSpans (l.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk]
  generalize l[k] = x at h
  obtain ⟨f, a, b⟩ := x
  simp only at h
  simp only [checkSpans, if_neg h]

theorem chk_bad (l : List (TypeField × Nat × Nat)) {k : Nat} (hk : k < l.length) (h : (l[k]).2.2 < (l[k]).2.1) :
    checkSpans (l.drop k) =
      .error (if k + 1 = l.length then Status.OFFSET_PAST_SCOPE else Status.OFFSET_UNORDERED) := by
  have he : (l.drop (k + 1)).isEmpty = decide (k + 1 = l.length) := by
    rcases Nat.lt_or_ge (k + 1) l.length with h1 | h1
    · rw [List.drop_eq_getElem_cons h1, decide_eq_false (by omega)]; rfl
    · rw [List.drop_eq_nil_of_le h1, decide_eq_true (by omega)]; rfl
  rw [List.drop_eq_getElem_cons hk]
  generalize l[k] = x at h
  obtain ⟨f, a, b⟩ := x
  simp only at h
  simp only [checkSpans, if_pos h, he]
  by_cases h1 : k + 1 = l.length
  · simp [h1]
  · simp [h1]

/-! ## Label 49: the bodies -/

theorem bod_succ {c : DecChild} {v : Nat} {sp : List (TypeField × Nat × Nat)} {k : Nat} (hk : k < sp.length)
    {st1 st : DState} (h : decBodies c v (sp.take k) st1 = .ok st) :
    decBodies c v (sp.take (k + 1)) st1 =
      c (sp[k]).1.node ⟨v + (sp[k]).1.memOffset, v, formPlace⟩ ((sp[k]).2.2 - (sp[k]).2.1) st := by
  unfold decBodies at h ⊢
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldlM_append, h]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  generalize sp[k] = x
  obtain ⟨f, a, b⟩ := x
  rfl

theorem bod_err {c : DecChild} {v : Nat} {sp : List (TypeField × Nat × Nat)} {k : Nat} {st1 : DState} {x : Nat}
    (h : decBodies c v (sp.take k) st1 = .error x) : decBodies c v sp st1 = .error x := by
  unfold decBodies at h ⊢
  conv => lhs; rw [← List.take_append_drop k sp]
  rw [List.foldlM_append, h]
  rfl

theorem bod_all {c : DecChild} {v : Nat} {sp : List (TypeField × Nat × Nat)} {st1 : DState} :
    decBodies c v (sp.take sp.length) st1 = decBodies c v sp st1 := by
  rw [List.take_of_length_le (le_refl _)]

/-! ## The variable fields by record index

Bound proofs of `fRecs C` and `VL C` indices come from hypotheses in context (`xs[i]` with
`get_elem_tactic`): an explicit `xs[i]'h` on these lists times out at `whnf`. -/

/-- Record `i` is the variable field number `k`. -/
def PosF (C : Call) (i k : Nat) : Prop :=
  ∃ hi : i < (fRecs C).length, fieldVariable (fRecs C)[i] = true ∧
    ((fRecs C).drop i).filter fieldVariable = (VL C).drop k

theorem filter_drop_var {fs : List TypeField} {i : Nat} (hi : i < fs.length) (hv : fieldVariable fs[i] = true) :
    (fs.drop i).filter fieldVariable = fs[i] :: (fs.drop (i + 1)).filter fieldVariable := by
  rw [List.drop_eq_getElem_cons hi, List.filter_cons_of_pos hv]

theorem filter_drop_fix {fs : List TypeField} {i : Nat} (hi : i < fs.length) (hv : fieldVariable fs[i] = false) :
    (fs.drop i).filter fieldVariable = (fs.drop (i + 1)).filter fieldVariable := by
  rw [List.drop_eq_getElem_cons hi, List.filter_cons_of_neg (by simp [hv])]

/-- Skipping fixed fields. -/
theorem filter_skip {fs : List TypeField} : ∀ (d i : Nat), i + d ≤ fs.length →
    (∀ (l : Nat) (h : l < fs.length), i ≤ l → l < i + d → fieldVariable fs[l] = false) →
    (fs.drop i).filter fieldVariable = (fs.drop (i + d)).filter fieldVariable
  | 0, i, _, _ => rfl
  | d + 1, i, hd, hf => by
    have hi : i < fs.length := by omega
    rw [filter_drop_fix hi (hf i hi (le_refl _) (by omega))]
    rw [filter_skip d (i + 1) (by omega) (fun l h h1 h2 => hf l h (by omega) (by omega))]
    rw [show i + 1 + d = i + (d + 1) by omega]

section
variable {C : Call}

theorem posF_lt {i k : Nat} (h : PosF C i k) : k < (VL C).length := by
  obtain ⟨hi, hv, he⟩ := h
  rw [filter_drop_var hi hv] at he
  have := congrArg List.length he
  simp only [List.length_cons, List.length_drop] at this
  omega

theorem posF_get {i k : Nat} (h : PosF C i k) (hk : k < (VL C).length) (hi : i < (fRecs C).length) :
    (VL C)[k] = (fRecs C)[i] := by
  obtain ⟨hi', hv, he⟩ := h
  rw [filter_drop_var hi hv] at he
  have e2 := congrArg (fun l => l[0]?) he
  simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at e2
  rw [List.getElem?_eq_getElem hk] at e2
  exact (Option.some.inj e2).symm

/-- The next variable field. -/
theorem posF_next {i k j : Nat} (h : PosF C i k) (hj : j < (fRecs C).length) (hij : i < j)
    (hv : fieldVariable (fRecs C)[j] = true)
    (hf : ∀ (l : Nat) (hl : l < (fRecs C).length), i < l → l < j → fieldVariable (fRecs C)[l] = false) :
    PosF C j (k + 1) := by
  obtain ⟨hi, hvi, he⟩ := h
  refine ⟨hj, hv, ?_⟩
  rw [filter_drop_var hi hvi] at he
  have e1 : (VL C).drop (k + 1) = ((fRecs C).drop (i + 1)).filter fieldVariable := by
    rw [← List.tail_drop, ← he]; rfl
  rw [e1, filter_skip (j - (i + 1)) (i + 1) (by omega) (fun l hl h1 h2 => hf l hl (by omega) (by omega))]
  rw [show i + 1 + (j - (i + 1)) = j by omega]

/-- No variable field after `i`: `k` is the last. -/
theorem posF_last {i k : Nat} (h : PosF C i k)
    (hf : ∀ (l : Nat) (hl : l < (fRecs C).length), i < l → fieldVariable (fRecs C)[l] = false) :
    k + 1 = (VL C).length := by
  have hk := posF_lt h
  obtain ⟨hi, hvi, he⟩ := h
  rw [filter_drop_var hi hvi] at he
  have e1 : (VL C).drop (k + 1) = ((fRecs C).drop (i + 1)).filter fieldVariable := by
    rw [← List.tail_drop, ← he]; rfl
  rw [filter_skip ((fRecs C).length - (i + 1)) (i + 1) (by omega)
    (fun l hl h1 _ => hf l hl (by omega))] at e1
  rw [show i + 1 + ((fRecs C).length - (i + 1)) = (fRecs C).length by omega, List.drop_length,
    List.filter_nil] at e1
  have := congrArg List.length e1
  simp only [List.length_drop, List.length_nil] at this
  omega

/-- The first variable field is number 0. -/
theorem posF_first {i0 : Nat} (hi : i0 < (fRecs C).length) (hv : fieldVariable (fRecs C)[i0] = true)
    (hb : ∀ (i : Nat) (h : i < (fRecs C).length), i < i0 → fieldVariable (fRecs C)[i] = false) : PosF C i0 0 := by
  refine ⟨hi, hv, ?_⟩
  have e := filter_skip (fs := fRecs C) i0 0 (by omega) (fun l hl _ h2 => hb l hl (by omega))
  rw [List.drop_zero, Nat.zero_add] at e
  rw [List.drop_zero, ← e]

end

/-! ## Pass 1 moves the cursor by the field widths -/

theorem fieldsAt40 {C : Call} (h40 : Is40 C) :
    FieldsAt (D C.m C.a) (nodeIndex C.m C.a) (sl C) (st0 C) (sl C).p (stA C) := by
  refine ⟨h40.kind, rfl, ?_⟩
  unfold stA
  rcases h40 with ⟨hp, hs, _⟩ | ⟨hp, _⟩
  · exact Or.inr ⟨hp, hs, by rw [if_neg (fun h => h hp)]⟩
  · exact Or.inl ⟨hp, by rw [if_pos hp]; rfl⟩

theorem take_succ_sum {fs : List TypeField} {k : Nat} (hk : k < fs.length) (w : TypeField → Nat) :
    ((fs.take (k + 1)).map w).sum = ((fs.take k).map w).sum + w fs[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append]
  simp

/-- **`PassPos` holds**: pass 1 moves `cursor.pos` by the widths of the fields read, within
`ctx.end` (fixed fields by `fixed_acc` and `pos_le_of_walk` at each child call). -/
theorem passPos : PassPos := by
  intro C g h40 k hk st hst
  have hkd := h40.kind
  obtain ⟨hco0, hN, hE⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C.m C.a g.ent []
  obtain ⟨⟨⟨-, -, -, hpe, -⟩, -⟩, -⟩ := hco0
  induction k generalizing st with
  | zero =>
    rw [List.take_zero] at hst
    unfold decFixedPass at hst
    simp only [List.foldlM_nil] at hst
    have e : stA C = st := Except.ok.inj hst
    subst e
    refine ⟨by simp, ?_⟩
    rw [stA_pos]; exact hpe
  | succ k ih =>
    have hk' : k < (fRecs C).length := by omega
    cases h0 : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) ((fRecs C).take k) (stA C) with
    | error x =>
      have h1 := fPass_err (fs := (fRecs C).take (k + 1)) (k := k)
        (by rw [List.take_take, Nat.min_eq_left (by omega)]; exact h0)
      rw [hst] at h1
      cases h1
    | ok s0 =>
      obtain ⟨ih1, ih2⟩ := ih (by omega) s0 h0
      have hs := fPass_succ hk' h0
      rw [hs] at hst
      have hsum := take_succ_sum hk' (fw (D C.m C.a))
      obtain ⟨-, hvz, -⟩ := fFacts g.ent hkd hk'
      by_cases hv : fieldVariable (fRecs C)[k] = true
      · rw [if_pos hv] at hst
        have hz : (nodeRec (D C.m C.a) (fRecs C)[k].node).sszSize = 0 := by rw [hvz] at hv; simpa using hv
        have hfw : fw (D C.m C.a) (fRecs C)[k] = 4 := by
          unfold fw Ssz.Proofs.Reference.EncodeComposes.headOf; rw [if_pos hz]
        split at hst
        · cases hst
        · rename_i hlt
          have e : { s0 with pos := s0.pos + 4 } = st := Except.ok.inj hst
          subst e
          exact ⟨by simp only; rw [hsum, hfw, ih1]; omega, by simp only; omega⟩
      · rw [if_neg hv] at hst
        have hvf : fieldVariable (fRecs C)[k] = false := by simpa using hv
        have hz : (nodeRec (D C.m C.a) (fRecs C)[k].node).sszSize ≠ 0 := by rw [hvz] at hvf; simpa using hvf
        have hfw : fw (D C.m C.a) (fRecs C)[k] = (nodeRec (D C.m C.a) (fRecs C)[k].node).sszSize := by
          unfold fw Ssz.Proofs.Reference.EncodeComposes.headOf; rw [if_neg hz]
        have hcall : KidF C (fRecs C)[k].node ⟨(sl C).p + (fRecs C)[k].memOffset, (sl C).p, formPlace⟩
            (nodeRec (D C.m C.a) (fRecs C)[k].node).sszSize s0 :=
          DecCall.fixedField (sl C).p (stA C) (fieldsAt40 h40) k hk' hvf s0 h0
        have hco := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g.ent hcall).1
        have hst' : decWalk (D C.m C.a) C.m (endAddr C.m C.a) (childFuel (D C.m C.a)) (fRecs C)[k].node
            ⟨(sl C).p + (fRecs C)[k].memOffset, (sl C).p, formPlace⟩
            (nodeRec (D C.m C.a) (fRecs C)[k].node).sszSize s0 = .ok st := hst
        have hfx := (Ssz.Proofs.Reference.DecodeEntry2.fixed_acc hN hE _ _ _ _ _ _ hco hz hst').2
        have hle := Ssz.Proofs.Reference.DecodeEntry.pos_le_of_walk _ _ hN hE _ _ _ _ _ _ _ hco.1.1 hco.2 hst'
        exact ⟨by rw [hfx, hsum, hfw, ih1]; omega, hle⟩

end Ssz.RISCV64.ssz_decode_value
