import SszProofs.ARM64.ssz_decode_value.PathFA

/-!
Group (f), label 47 and 49, the walk side (no machine). Generic in the field list `fs`
and in the list `V` of its variable fields.

- `stopOf`, `vs_len`, `vs_get`, `stopOf_lt`, `stopOf_last`: span `k` of the variable fields.
- `chk_ok`, `chk_bad`: one more span check.
- `bod_succ`, `bod_err`: one more body of label 49.
- `PosF fs V i k`: record `i` is the variable field `k` (`posF_lt`, `posF_get`, `posF_next`,
  `posF_last`, `posF_first`).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue
open Ssz.Layout (TypeField)
open Ssz.Reference (u32At DState DecChild varSpans checkSpans decBodies fieldVariable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The end of span `k`: the offset of the next variable field, or the scope. -/
def stopOf (m : Bytes) (e sc : Nat) (l : List TypeField) (k : Nat) : Nat :=
  match l[k + 1]? with
  | none => sc
  | some g => u32At m (e + g.sszOffset)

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
      .error (if k + 1 = l.length then Ssz.Status.OFFSET_PAST_SCOPE else Ssz.Status.OFFSET_UNORDERED) := by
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
      c (sp[k]).1.node ⟨v + (sp[k]).1.memOffset, v, Ssz.Layout.formPlace⟩ ((sp[k]).2.2 - (sp[k]).2.1) st := by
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

/-! ## The variable fields by record index -/

/-- Record `i` of `fs` is the variable field number `k` of `V`. -/
def PosF (fs V : List TypeField) (i k : Nat) : Prop :=
  ∃ hi : i < fs.length, fieldVariable fs[i] = true ∧ (fs.drop i).filter fieldVariable = V.drop k

theorem filter_drop_var {fs : List TypeField} {i : Nat} (hi : i < fs.length) (hv : fieldVariable fs[i] = true) :
    (fs.drop i).filter fieldVariable = fs[i] :: (fs.drop (i + 1)).filter fieldVariable := by
  rw [List.drop_eq_getElem_cons hi, List.filter_cons_of_pos hv]

theorem filter_drop_fix {fs : List TypeField} {i : Nat} (hi : i < fs.length) (hv : fieldVariable fs[i] = false) :
    (fs.drop i).filter fieldVariable = (fs.drop (i + 1)).filter fieldVariable := by
  rw [List.drop_eq_getElem_cons hi, List.filter_cons_of_neg (by simp [hv])]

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
variable {fs V : List TypeField}

theorem posF_lt {i k : Nat} (h : PosF fs V i k) : k < V.length := by
  obtain ⟨hi, hv, he⟩ := h
  rw [filter_drop_var hi hv] at he
  have := congrArg List.length he
  simp only [List.length_cons, List.length_drop] at this
  omega

theorem posF_get {i k : Nat} (h : PosF fs V i k) (hk : k < V.length) (hi : i < fs.length) :
    V[k] = fs[i] := by
  obtain ⟨hi', hv, he⟩ := h
  rw [filter_drop_var hi hv] at he
  have e2 := congrArg (fun l => l[0]?) he
  simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at e2
  rw [List.getElem?_eq_getElem hk] at e2
  exact (Option.some.inj e2).symm

/-- The next variable field. -/
theorem posF_next {i k j : Nat} (h : PosF fs V i k) (hj : j < fs.length) (hij : i < j)
    (hv : fieldVariable fs[j] = true)
    (hf : ∀ (l : Nat) (hl : l < fs.length), i < l → l < j → fieldVariable fs[l] = false) :
    PosF fs V j (k + 1) := by
  obtain ⟨hi, hvi, he⟩ := h
  refine ⟨hj, hv, ?_⟩
  rw [filter_drop_var hi hvi] at he
  have e1 : V.drop (k + 1) = (fs.drop (i + 1)).filter fieldVariable := by
    rw [← List.tail_drop, ← he]; rfl
  rw [e1, filter_skip (j - (i + 1)) (i + 1) (by omega) (fun l hl h1 h2 => hf l hl (by omega) (by omega))]
  rw [show i + 1 + (j - (i + 1)) = j by omega]

/-- No variable field after `i`: `k` is the last. -/
theorem posF_last {i k : Nat} (h : PosF fs V i k)
    (hf : ∀ (l : Nat) (hl : l < fs.length), i < l → fieldVariable fs[l] = false) :
    k + 1 = V.length := by
  have hk := posF_lt h
  obtain ⟨hi, hvi, he⟩ := h
  rw [filter_drop_var hi hvi] at he
  have e1 : V.drop (k + 1) = (fs.drop (i + 1)).filter fieldVariable := by
    rw [← List.tail_drop, ← he]; rfl
  rw [filter_skip (fs.length - (i + 1)) (i + 1) (by omega)
    (fun l hl h1 _ => hf l hl (by omega))] at e1
  rw [show i + 1 + (fs.length - (i + 1)) = fs.length by omega, List.drop_length,
    List.filter_nil] at e1
  have := congrArg List.length e1
  simp only [List.length_drop, List.length_nil] at this
  omega

/-- The first variable field is number 0. -/
theorem posF_first (hV : fs.filter fieldVariable = V) {i0 : Nat} (hi : i0 < fs.length)
    (hv : fieldVariable fs[i0] = true)
    (hb : ∀ (i : Nat) (h : i < fs.length), i < i0 → fieldVariable fs[i] = false) : PosF fs V i0 0 := by
  refine ⟨hi, hv, ?_⟩
  have e := filter_skip (fs := fs) i0 0 (by omega) (fun l hl _ h2 => hb l hl (by omega))
  rw [List.drop_zero, Nat.zero_add] at e
  rw [List.drop_zero, ← hV, ← e]

end

/-! ## The checks of label 47 as a prefix -/

/-- The spans before `k` are in order: the check of the whole list is the check from `k`. -/
theorem chk_prefix (m : Bytes) (e sc : Nat) (V : List TypeField) : ∀ k, k ≤ V.length →
    (∀ j (hj : j < k) (hjl : j < V.length), ¬stopOf m e sc V j < u32At m (e + (V[j]).sszOffset)) →
    checkSpans (varSpans m e sc V) = checkSpans ((varSpans m e sc V).drop k)
  | 0, _, _ => by simp
  | k + 1, hk, h => by
    rw [chk_prefix m e sc V k (by omega) (fun j hj hjl => h j (by omega) hjl)]
    have hkl : k < (varSpans m e sc V).length := by rw [vs_len]; omega
    apply chk_ok _ hkl
    rw [vs_get m e sc V k (by omega)]
    exact h k (by omega) (by omega)

/-- The first span out of order: the verdict of the checks. -/
theorem chk_fail (m : Bytes) (e sc : Nat) (V : List TypeField) {k : Nat} (hk : k < V.length)
    (hpre : ∀ j (hj : j < k) (hjl : j < V.length), ¬stopOf m e sc V j < u32At m (e + (V[j]).sszOffset))
    (hbad : stopOf m e sc V k < u32At m (e + (V[k]).sszOffset)) :
    checkSpans (varSpans m e sc V) =
      .error (if k + 1 = V.length then Ssz.Status.OFFSET_PAST_SCOPE else Ssz.Status.OFFSET_UNORDERED) := by
  have hkl : k < (varSpans m e sc V).length := by rw [vs_len]; exact hk
  rw [chk_prefix m e sc V k (by omega) hpre]
  have := chk_bad (varSpans m e sc V) hkl (by rw [vs_get m e sc V k hk]; exact hbad)
  rw [this, vs_len]

/-- Every span in order: the checks pass. -/
theorem chk_all (m : Bytes) (e sc : Nat) (V : List TypeField)
    (h : ∀ j (hjl : j < V.length), ¬stopOf m e sc V j < u32At m (e + (V[j]).sszOffset)) :
    checkSpans (varSpans m e sc V) = .ok () := by
  rw [chk_prefix m e sc V V.length (le_refl _) (fun j _ hjl => h j hjl),
    List.drop_eq_nil_of_le (by rw [vs_len])]
  rfl

end Ssz.ARM64.ssz_decode_value
