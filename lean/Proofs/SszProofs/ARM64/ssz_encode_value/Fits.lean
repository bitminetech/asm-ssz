import SszProofs.Reference.CallSiteEncodeChildRel

/-!
In an accepted step of the walk with refusals, the offset at each nested element and at each
variable field is below 2^32: the check the code makes at labels 46 and 71 passes. The proofs
are those of `callC_ok`, which keep the condition.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference

section

variable {D : Descriptor} {m : Memory} {child : EncChild} {childC : EncChildC}

/-- The offset of nested element `k` is below 2^32. -/
theorem nest_fits (hag : ∀ j t o r, childC j t o = .ok r → r = child j t o) {i : Nat} {s : SlotRef}
    {out : ByteArray} {e c a k : Nat} (hb : encBody D m i s = .elems e c a)
    (hs : (nodeRec D e).sszSize = 0) (hk : k < c) {r : ByteArray}
    (hr : encStepC D m childC i s out = .ok r) :
    (nestBefore m child e c a k out).size - out.size < 2 ^ 32 := by
  rw [stepC_elems hb] at hr
  simp only [encElemsC, hs, ne_eq, not_true_eq_false, if_false] at hr
  have := EncodeWalk.foldlM_prefix (nestStep m child e a out.size) _ (fun o x o' ho => by
    split at ho
    · exact hag _ _ _ _ ho
    · cases ho) _ _ _ hr k (by rw [List.length_range]; exact hk)
  simp only [List.getElem_range, List.take_range, Nat.min_eq_left (Nat.le_of_lt hk)] at this
  obtain ⟨o', ho'⟩ := this
  split at ho'
  · rename_i hlt; exact hlt
  · cases ho'

/-- The offset of variable field `k` is below 2^32. -/
theorem var_fits (hag : ∀ j t o r, childC j t o = .ok r → r = child j t o) {i : Nat} {s : SlotRef}
    {out : ByteArray} {v k : Nat} (hb : encBody D m i s = .fields v)
    (hk : k < (fieldRecs D (nodeRec D i)).length)
    (hv : fieldVariable ((fieldRecs D (nodeRec D i))[k]) = true) {r : ByteArray}
    (hr : encStepC D m childC i s out = .ok r) :
    (varBefore child v (fieldRecs D (nodeRec D i)) k out).size - out.size < 2 ^ 32 := by
  rw [stepC_fields hb] at hr
  unfold encFieldsC at hr
  dsimp only at hr
  split at hr
  · cases hr
  · rename_i o1 h1
    have e1 : o1 = encFixedPass child v (fieldRecs D (nodeRec D i)) out := by
      unfold encFixedPassC at h1
      unfold encFixedPass
      refine EncodeWalk.foldlM_ok_eq _ _ (fun o x o' ho => ?_) _ _ _ h1
      by_cases hx : fieldVariable x = true
      · rw [if_pos hx] at ho ⊢; simp only [Except.ok.injEq] at ho; exact ho.symm
      · rw [if_neg hx] at ho ⊢; exact hag _ _ _ _ ho
    rw [e1] at hr
    unfold encVarPassC at hr
    have := EncodeWalk.foldlM_prefix (varStep child v out.size) _ (fun o x o' ho => by
      unfold varStep
      by_cases hx : fieldVariable x = true
      · rw [if_pos hx] at ho ⊢
        split at ho
        · exact hag _ _ _ _ ho
        · cases ho
      · rw [if_neg hx] at ho ⊢; simp only [Except.ok.injEq] at ho; exact ho.symm) _ _ _ hr k hk
    rw [if_pos hv] at this
    obtain ⟨o', ho'⟩ := this
    split at ho'
    · rename_i hlt; unfold varBefore; exact hlt
    · cases ho'

end

end Ssz.Proofs.Reference.CallSite.EncodeChild
