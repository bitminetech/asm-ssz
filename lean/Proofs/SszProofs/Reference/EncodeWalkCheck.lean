import SszProofs.Reference.EncodeWalkLink

/-!
The encode walk with its refusals (`encWalkC`) against the walk (`encWalk`):

- `encWalkC_ok`: an accepted call gives the bytes of the walk;
- `encWalkC_error`: a refusal is `RANGE`;
- `foldlM_ok_eq`, `foldlM_prefix`: the loops, for the call sites.
-/
namespace Ssz.Proofs.Reference.EncodeWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference

/-! ## Loops -/

/-- An accepted loop whose accepted steps are the steps of `f` gives the fold of `f`. -/
theorem foldlM_ok_eq {α β : Type} (f : β → α → β) (fC : β → α → Except Nat β)
    (h : ∀ o x o', fC o x = .ok o' → o' = f o x) :
    ∀ (l : List α) (o r : β), l.foldlM fC o = .ok r → r = l.foldl f o
  | [], o, r, hr => by simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hr; exact hr.symm
  | x :: l, o, r, hr => by
    rw [List.foldlM_cons] at hr
    cases hx : fC o x with
    | error c => rw [hx] at hr; cases hr
    | ok o' =>
      rw [hx] at hr
      rw [List.foldl_cons, ← h o x o' hx]
      exact foldlM_ok_eq f fC h l o' r hr

/-- In an accepted loop, step `k` is taken from the fold of `f` over the steps before it,
and is accepted. -/
theorem foldlM_prefix {α β : Type} (f : β → α → β) (fC : β → α → Except Nat β)
    (h : ∀ o x o', fC o x = .ok o' → o' = f o x) :
    ∀ (l : List α) (o r : β), l.foldlM fC o = .ok r → ∀ k (hk : k < l.length),
      ∃ o', fC ((l.take k).foldl f o) l[k] = .ok o'
  | [], _, _, _, k, hk => by simp at hk
  | x :: l, o, r, hr, k, hk => by
    rw [List.foldlM_cons] at hr
    cases hx : fC o x with
    | error c => rw [hx] at hr; cases hr
    | ok o' =>
      rw [hx] at hr
      cases k with
      | zero => exact ⟨o', by simpa using hx⟩
      | succ k =>
        have := foldlM_prefix f fC h l o' r hr k (by simpa using hk)
        simpa [← h o x o' hx] using this

/-- A loop whose refusals are `RANGE` refuses with `RANGE`. -/
theorem foldlM_error {α β : Type} (fC : β → α → Except Nat β)
    (h : ∀ o x c, fC o x = .error c → c = Status.RANGE) :
    ∀ (l : List α) (o : β) (c : Nat), l.foldlM fC o = .error c → c = Status.RANGE
  | [], o, c, hr => by simp [pure, Except.pure] at hr
  | x :: l, o, c, hr => by
    rw [List.foldlM_cons] at hr
    cases hx : fC o x with
    | error c' => rw [hx] at hr; cases hr; exact h o x _ hx
    | ok o' => rw [hx] at hr; exact foldlM_error fC h l o' c hr

/-! ## One call -/

section
variable {D : Descriptor} {m : Memory} {child : EncChild} {childC : EncChildC}

theorem elemsC_ok (h : ∀ j t o r, childC j t o = .ok r → r = child j t o) (e count a : Nat) (out r : ByteArray)
    (hr : encElemsC D m childC e count a out = .ok r) : r = encElems D m child e count a out := by
  unfold encElemsC at hr
  unfold encElems
  dsimp only at hr ⊢
  split at hr
  · split at hr
    · rename_i h1 h2
      rw [if_pos h1, if_pos h2]
      simp only [Except.ok.injEq] at hr; exact hr.symm
    · rename_i h1 h2
      rw [if_pos h1, if_neg h2]
      exact foldlM_ok_eq _ _ (fun o x o' ho => h _ _ _ _ ho) _ _ _ hr
  · rename_i h1
    rw [if_neg h1]
    refine foldlM_ok_eq _ _ (fun o x o' ho => ?_) _ _ _ hr
    split at ho
    · exact h _ _ _ _ ho
    · cases ho

theorem fieldsC_ok (h : ∀ j t o r, childC j t o = .ok r → r = child j t o) (n : TypeNode) (v : Nat)
    (out r : ByteArray) (hr : encFieldsC D childC n v out = .ok r) : r = encFields D child n v out := by
  unfold encFieldsC at hr
  unfold encFields
  dsimp only at hr ⊢
  split at hr
  · cases hr
  · rename_i o1 h1
    have e1 : o1 = encFixedPass child v (fieldRecs D n) out := by
      unfold encFixedPassC at h1
      unfold encFixedPass
      refine foldlM_ok_eq _ _ (fun o x o' ho => ?_) _ _ _ h1
      by_cases hv : fieldVariable x = true
      · rw [if_pos hv] at ho ⊢; simp only [Except.ok.injEq] at ho; exact ho.symm
      · rw [if_neg hv] at ho ⊢; exact h _ _ _ _ ho
    rw [← e1]
    unfold encVarPassC at hr
    unfold encVarPass
    refine foldlM_ok_eq _ _ (fun o x o' ho => ?_) _ _ _ hr
    by_cases hv : fieldVariable x = true
    · rw [if_pos hv] at ho ⊢
      split at ho
      · exact h _ _ _ _ ho
      · cases ho
    · rw [if_neg hv] at ho ⊢; simp only [Except.ok.injEq] at ho; exact ho.symm

theorem partC_ok (h : ∀ j t o r, childC j t o = .ok r → r = child j t o) (n : TypeNode) (ref b : Nat)
    (out r : ByteArray) (hr : encPartC D m childC n ref b out = .ok r) : r = encPart D m child n ref b out := by
  unfold encPartC at hr
  unfold encPart
  dsimp only at hr ⊢
  split at hr
  · rename_i h1; rw [if_pos h1]; exact fieldsC_ok h _ _ _ _ hr
  · rename_i h1
    rw [if_neg h1]
    split at hr
    · rename_i h2; rw [if_pos h2]; simp only [Except.ok.injEq] at hr; exact hr.symm
    · rename_i h2
      rw [if_neg h2]
      split at hr
      · rename_i h3; rw [if_pos h3]; simp only [Except.ok.injEq] at hr; exact hr.symm
      · rename_i h3; rw [if_neg h3]; exact elemsC_ok h _ _ _ _ _ hr

theorem stepC_ok (h : ∀ j t o r, childC j t o = .ok r → r = child j t o) (i : Nat) (s : SlotRef)
    (out r : ByteArray) (hr : encStepC D m childC i s out = .ok r) : r = encStep D m child i s out := by
  unfold encStepC at hr
  unfold encStep
  dsimp only at hr ⊢
  split at hr
  · rename_i h1
    rw [if_pos h1]
    split at hr
    · rename_i h2; rw [if_pos h2]; exact fieldsC_ok h _ _ _ _ hr
    · rename_i h2; rw [if_neg h2]; exact partC_ok h _ _ _ _ _ hr
  · rename_i h1
    rw [if_neg h1]
    split at hr
    · rename_i h2; rw [if_pos h2]; exact partC_ok h _ _ _ _ _ hr
    · rename_i h2
      rw [if_neg h2]
      split at hr
      · rename_i h3; rw [if_pos h3]; exact fieldsC_ok h _ _ _ _ hr
      · rename_i h3
        rw [if_neg h3]
        split at hr
        · rename_i h4; rw [if_pos h4]; exact elemsC_ok h _ _ _ _ _ hr
        · rename_i h4; rw [if_neg h4]; simp only [Except.ok.injEq] at hr; exact hr.symm

theorem elemsC_error (h : ∀ j t o c, childC j t o = .error c → c = Status.RANGE) (e count a : Nat)
    (out : ByteArray) (c : Nat) (hr : encElemsC D m childC e count a out = .error c) : c = Status.RANGE := by
  unfold encElemsC at hr
  dsimp only at hr
  split at hr
  · split at hr
    · cases hr
    · exact foldlM_error _ (fun o x c ho => h _ _ _ _ ho) _ _ _ hr
  · refine foldlM_error _ (fun o x c ho => ?_) _ _ _ hr
    split at ho
    · exact h _ _ _ _ ho
    · simp only [Except.error.injEq] at ho; exact ho.symm

theorem fieldsC_error (h : ∀ j t o c, childC j t o = .error c → c = Status.RANGE) (n : TypeNode) (v : Nat)
    (out : ByteArray) (c : Nat) (hr : encFieldsC D childC n v out = .error c) : c = Status.RANGE := by
  unfold encFieldsC at hr
  dsimp only at hr
  split at hr
  · rename_i c' h1
    simp only [Except.error.injEq] at hr; subst hr
    unfold encFixedPassC at h1
    refine foldlM_error _ (fun o x c ho => ?_) _ _ _ h1
    split at ho
    · cases ho
    · exact h _ _ _ _ ho
  · unfold encVarPassC at hr
    refine foldlM_error _ (fun o x c ho => ?_) _ _ _ hr
    split at ho
    · split at ho
      · exact h _ _ _ _ ho
      · simp only [Except.error.injEq] at ho; exact ho.symm
    · cases ho

theorem stepC_error (h : ∀ j t o c, childC j t o = .error c → c = Status.RANGE) (i : Nat) (s : SlotRef)
    (out : ByteArray) (c : Nat) (hr : encStepC D m childC i s out = .error c) : c = Status.RANGE := by
  have hpart : ∀ n ref b, encPartC D m childC n ref b out = .error c → c = Status.RANGE := by
    intro n ref b hp
    unfold encPartC at hp
    dsimp only at hp
    split at hp
    · exact fieldsC_error h _ _ _ _ hp
    · split at hp
      · cases hp
      · split at hp
        · cases hp
        · exact elemsC_error h _ _ _ _ _ hp
  unfold encStepC at hr
  dsimp only at hr
  split at hr
  · split at hr
    · exact fieldsC_error h _ _ _ _ hr
    · exact hpart _ _ _ hr
  · split at hr
    · exact hpart _ _ _ hr
    · split at hr
      · exact fieldsC_error h _ _ _ _ hr
      · split at hr
        · exact elemsC_error h _ _ _ _ _ hr
        · cases hr

end

/-- An accepted call of the walk with its refusals gives the bytes of the walk. -/
theorem encWalkC_ok (D : Descriptor) (m : Memory) : ∀ (f i : Nat) (s : SlotRef) (out r : ByteArray),
    encWalkC D m f i s out = .ok r → r = encWalk D m f i s out
  | 0, _, _, _, _, h => by simp only [encWalkC, Except.ok.injEq] at h; exact h.symm
  | f + 1, i, s, out, r, h => stepC_ok (fun j t o r' => encWalkC_ok D m f j t o r') i s out r h

/-- A refusal of the walk is `RANGE`. -/
theorem encWalkC_error (D : Descriptor) (m : Memory) : ∀ (f i : Nat) (s : SlotRef) (out : ByteArray) (c : Nat),
    encWalkC D m f i s out = .error c → c = Status.RANGE
  | 0, _, _, _, _, h => by simp [encWalkC] at h
  | f + 1, i, s, out, c, h => stepC_error (fun j t o c' => encWalkC_error D m f j t o c') i s out c h

end Ssz.Proofs.Reference.EncodeWalk
