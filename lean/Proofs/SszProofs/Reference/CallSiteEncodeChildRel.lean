import SszProofs.Reference.EncodeComposes
import SszProofs.Reference.EncodeWalkCheck

/-!
Call-site lemmas, part 7e: the recursive calls of the encode walk, named.

`encBody` says what one call of `ssz_encode_value` does with its node `i` and slot `s`
(labels of asm/core/arm64/ssz.s, `ssz_encode_value`):
- `elems e count a`: `count` entries of node `e` from `a` (label 60), reached from a fixed
  vector in place (label 20) or from a part (label 30);
- `fields v`: the fields of a container at `v` (label 40), reached in place, from a value
  with a size header, or from a part;
- `leaf`: bytes only, no recursive call.

`EncCall D m child i s out j t pre` is the relation "the step of node `i` at slot `s`, which
starts with the walk state `out`, calls the child (node `j`, slot `t`) when the walk state
is `pre`". One constructor per `SER_CHILD` call site, indexed by the element or field
number `k`, so that a loop invariant of an ISA proof names the call by `k`:
- `elemFixed`: element `k` of a sequence of a fixed-size composite type, in place at
  `a + k × mem_size`, after the elements before it (`elemPre`);
- `elemVar`: element `k` of a sequence of a variable-size type, the nested value at
  `walkFrom k a`, after the offset table of holes, the earlier bodies, and its own offset
  written at the table start plus `4k` (`nestPre`);
- `fieldFixed`: fixed field `k` in the container's pass 1, after the fields before it,
  variable ones as 4-byte holes (`fixedPre`);
- `fieldVar`: variable field `k` in pass 2, after pass 1, the earlier variable fields, and
  its own offset written at the container's start plus `ssz_offset` (`varPre`).

`call_after`: the walk state never shrinks, so the state right after the call is at most
the step's whole result.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference

/-! ## Sizes never shrink -/

theorem u32Bytes_size (v : Nat) : (u32Bytes v).size = 4 := by
  simp [u32Bytes, ByteArray.size]

theorem patch_size (o : ByteArray) (at_ v : Nat) : o.size ≤ (patchOffset o at_ v).size := by
  unfold patchOffset
  simp only [ByteArray.size_append, ByteArray.size_extract, u32Bytes_size]
  omega

theorem patch_size_eq (o : ByteArray) (at_ v : Nat) (h : at_ + 4 ≤ o.size) : (patchOffset o at_ v).size = o.size := by
  unfold patchOffset
  simp only [ByteArray.size_append, ByteArray.size_extract, u32Bytes_size]
  omega

theorem delim_size (o : ByteArray) (count : Nat) : o.size ≤ (markDelimiter o count).size := by
  unfold markDelimiter
  split
  · simp [ByteArray.size_push]
  · rcases o with ⟨d⟩
    change d.size ≤ (d.set! _ _).size
    simp

theorem fold_mono {α : Type} (g : ByteArray → α → ByteArray) (hg : ∀ o x, o.size ≤ (g o x).size) :
    ∀ (l : List α) (o : ByteArray), o.size ≤ (l.foldl g o).size
  | [], _ => Nat.le_refl _
  | x :: l, o => Nat.le_trans (hg o x) (fold_mono g hg l (g o x))

/-- The state right after entry `k` of a fold is at most the fold's result. -/
theorem fold_at {α : Type} (g : ByteArray → α → ByteArray) (hg : ∀ o x, o.size ≤ (g o x).size)
    (l : List α) (k : Nat) (hk : k < l.length) (o : ByteArray) :
    (g ((l.take k).foldl g o) l[k]).size ≤ (l.foldl g o).size := by
  have hl : l = l.take k ++ l[k] :: l.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  conv => rhs; rw [hl]
  rw [List.foldl_append, List.foldl_cons]
  exact fold_mono g hg _ _

section
variable (D : Descriptor) (m : Memory) (child : EncChild)

theorem elems_size (hc : ∀ j t o, o.size ≤ (child j t o).size) (e count a : Nat) (out : ByteArray) :
    out.size ≤ (encElems D m child e count a out).size := by
  simp only [encElems]
  split
  · split
    · simp
    · exact fold_mono _ (fun o k => hc _ _ _) _ _
  · refine Nat.le_trans ?_ (fold_mono _ (fun o k => Nat.le_trans (patch_size _ _ _) (hc _ _ _)) _ _)
    simp

theorem fields_size (hc : ∀ j t o, o.size ≤ (child j t o).size) (n : TypeNode) (v : Nat) (out : ByteArray) :
    out.size ≤ (encFields D child n v out).size := by
  simp only [encFields, encVarPass, encFixedPass]
  refine Nat.le_trans (fold_mono _ (fun o f => ?_) _ _) (fold_mono _ (fun o f => ?_) _ _)
  · split
    · simp
    · exact hc _ _ _
  · split
    · exact Nat.le_trans (patch_size _ _ _) (hc _ _ _)
    · exact Nat.le_refl _

theorem part_size (hc : ∀ j t o, o.size ≤ (child j t o).size) (n : TypeNode) (r b : Nat) (out : ByteArray) :
    out.size ≤ (encPart D m child n r b out).size := by
  simp only [encPart]
  split
  · exact fields_size D child hc _ _ _
  split
  · simp
  split
  · exact Nat.le_trans (by simp) (delim_size _ _)
  · exact elems_size D m child hc _ _ _ _

theorem step_size (hc : ∀ j t o, o.size ≤ (child j t o).size) (i : Nat) (s : SlotRef) (out : ByteArray) :
    out.size ≤ (encStep D m child i s out).size := by
  simp only [encStep]
  split
  · split
    · exact fields_size D child hc _ _ _
    · exact part_size D m child hc _ _ _ _
  split
  · exact part_size D m child hc _ _ _ _
  split
  · exact fields_size D child hc _ _ _
  split
  · exact elems_size D m child hc _ _ _ _
  · simp

end

/-- The walk state never shrinks. -/
theorem walk_size (D : Descriptor) (m : Memory) : ∀ (f j : Nat) (t : SlotRef) (o : ByteArray),
    o.size ≤ (encWalk D m f j t o).size
  | 0, _, _, _ => Nat.le_refl _
  | f + 1, j, t, o => step_size D m (encWalk D m f) (fun j' t' o' => walk_size D m f j' t' o') j t o

/-! ## What one call does -/

inductive Body where
  | elems (e count a : Nat)
  | fields (v : Nat)
  | leaf

/-- Label 30: the part of node `n` whose `PartRef` is at `r`, its offset from `b`. -/
def partBody (m : Memory) (n : TypeNode) (r b : Nat) : Body :=
  if n.kind = kindContainer then .fields (b + partOffset m r)
  else if n.kind = kindByteList then .leaf
  else if n.kind = kindBitList then .leaf
  else .elems n.element (partCount m r) (b + partOffset m r)

/-- What the call of node `i` at slot `s` does, branch by branch of `encStep`. -/
def encBody (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : Body :=
  if s.form ≠ formPlace then
    if (nodeRec D i).kind = kindContainer then .fields s.p else partBody m (nodeRec D i) (s.p + 8) s.p
  else if (nodeRec D i).sszSize = 0 then partBody m (nodeRec D i) s.p s.b
  else if (nodeRec D i).kind = kindContainer then .fields s.p
  else if (nodeRec D i).kind = kindVector then .elems (nodeRec D i).element (nodeRec D i).length s.p
  else .leaf

section
variable {D : Descriptor} {m : Memory} {child : EncChild}

theorem part_elems {n : TypeNode} {r b e c a : Nat} (h : partBody m n r b = .elems e c a) (out : ByteArray) :
    encPart D m child n r b out = encElems D m child e c a out := by
  unfold partBody at h
  by_cases h1 : n.kind = kindContainer
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h4 : n.kind = kindByteList
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases h6 : n.kind = kindBitList
  · rw [if_pos h6] at h; cases h
  rw [if_neg h6] at h
  cases h
  simp only [encPart, h1, h4, h6, if_false]

theorem part_fields {n : TypeNode} {r b v : Nat} (h : partBody m n r b = .fields v) (out : ByteArray) :
    encPart D m child n r b out = encFields D child n v out ∧ n.kind = kindContainer := by
  unfold partBody at h
  by_cases h1 : n.kind = kindContainer
  · rw [if_pos h1] at h; cases h
    refine ⟨?_, h1⟩
    simp only [encPart, h1, if_true]
  rw [if_neg h1] at h
  by_cases h4 : n.kind = kindByteList
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases h6 : n.kind = kindBitList
  · rw [if_pos h6] at h; cases h
  rw [if_neg h6] at h
  cases h

theorem step_elems {i : Nat} {s : SlotRef} {e c a : Nat} (h : encBody D m i s = .elems e c a) (out : ByteArray) :
    encStep D m child i s out = encElems D m child e c a out := by
  unfold encBody at h
  by_cases hf : s.form ≠ formPlace
  · rw [if_pos hf] at h
    by_cases hk : (nodeRec D i).kind = kindContainer
    · rw [if_pos hk] at h; cases h
    rw [if_neg hk] at h
    rw [EncodeWalk.step_top_part D m child i s out hf hk]
    exact part_elems h out
  rw [if_neg hf] at h
  have hf' : s.form = formPlace := Decidable.of_not_not hf
  by_cases hs : (nodeRec D i).sszSize = 0
  · rw [if_pos hs] at h
    rw [EncodeWalk.step_place_part D m child i s out hf' hs]
    exact part_elems h out
  rw [if_neg hs] at h
  by_cases hk : (nodeRec D i).kind = kindContainer
  · rw [if_pos hk] at h; cases h
  rw [if_neg hk] at h
  by_cases hv : (nodeRec D i).kind = kindVector
  · rw [if_pos hv] at h; cases h
    exact EncodeWalk.step_place_vector D m child i s out hf' hs hv
  · rw [if_neg hv] at h; cases h

theorem step_fields {i : Nat} {s : SlotRef} {v : Nat} (h : encBody D m i s = .fields v) (out : ByteArray) :
    encStep D m child i s out = encFields D child (nodeRec D i) v out ∧ (nodeRec D i).kind = kindContainer := by
  unfold encBody at h
  by_cases hf : s.form ≠ formPlace
  · rw [if_pos hf] at h
    by_cases hk : (nodeRec D i).kind = kindContainer
    · rw [if_pos hk] at h; cases h
      exact ⟨EncodeWalk.step_top_container D m child i s out hf hk, hk⟩
    rw [if_neg hk] at h
    rw [EncodeWalk.step_top_part D m child i s out hf hk]
    exact part_fields h out
  rw [if_neg hf] at h
  have hf' : s.form = formPlace := Decidable.of_not_not hf
  by_cases hs : (nodeRec D i).sszSize = 0
  · rw [if_pos hs] at h
    rw [EncodeWalk.step_place_part D m child i s out hf' hs]
    exact part_fields h out
  rw [if_neg hs] at h
  by_cases hk : (nodeRec D i).kind = kindContainer
  · rw [if_pos hk] at h; cases h
    exact ⟨EncodeWalk.step_place_container D m child i s out hf' hs hk, hk⟩
  rw [if_neg hk] at h
  by_cases hv : (nodeRec D i).kind = kindVector
  · rw [if_pos hv] at h; cases h
  · rw [if_neg hv] at h; cases h

end

/-! ## The call sites -/

/-- Element `k` in place (label 60, composite branch). -/
def elemSlot (D : Descriptor) (e a k : Nat) : SlotRef :=
  ⟨a + k * (nodeRec D e).memSize, a + k * (nodeRec D e).memSize, formPlace⟩

/-- Nested element `k` (label 60, variable branch). -/
def nestSlot (m : Memory) (a k : Nat) : SlotRef := ⟨walkFrom m k a, walkFrom m k a, formNested⟩

/-- Field `f` of a container at `v` (label 40). -/
def fieldSlot (v : Nat) (f : TypeField) : SlotRef := ⟨v + f.memOffset, v, formPlace⟩

/-- One element in place. -/
def elemStep (D : Descriptor) (child : EncChild) (e a : Nat) (o : ByteArray) (k : Nat) : ByteArray :=
  child e (elemSlot D e a k) o

/-- One nested element: its offset at the table start plus `4k`, then its body. -/
def nestStep (m : Memory) (child : EncChild) (e a start : Nat) (o : ByteArray) (k : Nat) : ByteArray :=
  child e (nestSlot m a k) (patchOffset o (start + 4 * k) (o.size - start))

/-- One field of pass 1. -/
def fixedStep (child : EncChild) (v : Nat) (o : ByteArray) (f : TypeField) : ByteArray :=
  if fieldVariable f then o ++ holeBytes 4 else child f.node (fieldSlot v f) o

/-- One field of pass 2. -/
def varStep (child : EncChild) (v start : Nat) (o : ByteArray) (f : TypeField) : ByteArray :=
  if fieldVariable f then child f.node (fieldSlot v f) (patchOffset o (start + f.sszOffset) (o.size - start)) else o

/-- The walk state at the call of element `k` in place. -/
def elemPre (D : Descriptor) (child : EncChild) (e a k : Nat) (out : ByteArray) : ByteArray :=
  (List.range k).foldl (elemStep D child e a) out

/-- The walk state before nested element `k`: the table of `c` holes, then the earlier
elements, each with its offset written. -/
def nestBefore (m : Memory) (child : EncChild) (e c a k : Nat) (out : ByteArray) : ByteArray :=
  (List.range k).foldl (nestStep m child e a out.size) (out ++ holeBytes (4 * c))

/-- The walk state at the call of nested element `k`: its offset written. -/
def nestPre (m : Memory) (child : EncChild) (e c a k : Nat) (out : ByteArray) : ByteArray :=
  patchOffset (nestBefore m child e c a k out) (out.size + 4 * k) ((nestBefore m child e c a k out).size - out.size)

/-- The walk state at the call of fixed field `k` in pass 1. -/
def fixedPre (child : EncChild) (v : Nat) (fs : List TypeField) (k : Nat) (out : ByteArray) : ByteArray :=
  (fs.take k).foldl (fixedStep child v) out

/-- The walk state before variable field `k` in pass 2. -/
def varBefore (child : EncChild) (v : Nat) (fs : List TypeField) (k : Nat) (out : ByteArray) : ByteArray :=
  (fs.take k).foldl (varStep child v out.size) (encFixedPass child v fs out)

/-- The walk state at the call of variable field `k`: its offset written. -/
def varPre (child : EncChild) (v : Nat) (fs : List TypeField) (k : Nat) (out : ByteArray) : ByteArray :=
  patchOffset (varBefore child v fs k out) (out.size + (fs[k]?.getD default).sszOffset)
    ((varBefore child v fs k out).size - out.size)

/-- The step of node `i` at slot `s` from the walk state `out` calls `child j t` with the
walk state `pre`. -/
inductive EncCall (D : Descriptor) (m : Memory) (child : EncChild) (i : Nat) (s : SlotRef) (out : ByteArray) :
    Nat → SlotRef → ByteArray → Prop
  | elemFixed {e c a k : Nat} (hb : encBody D m i s = .elems e c a) (hs : (nodeRec D e).sszSize ≠ 0)
      (hbk : ¬(nodeRec D e).kind ≤ kindBoolean) (hk : k < c) :
      EncCall D m child i s out e (elemSlot D e a k) (elemPre D child e a k out)
  | elemVar {e c a k : Nat} (hb : encBody D m i s = .elems e c a) (hs : (nodeRec D e).sszSize = 0) (hk : k < c) :
      EncCall D m child i s out e (nestSlot m a k) (nestPre m child e c a k out)
  | fieldFixed {v k : Nat} (hb : encBody D m i s = .fields v) (hk : k < (fieldRecs D (nodeRec D i)).length)
      (hv : fieldVariable ((fieldRecs D (nodeRec D i))[k]) = false) :
      EncCall D m child i s out ((fieldRecs D (nodeRec D i))[k]).node (fieldSlot v ((fieldRecs D (nodeRec D i))[k]))
        (fixedPre child v (fieldRecs D (nodeRec D i)) k out)
  | fieldVar {v k : Nat} (hb : encBody D m i s = .fields v) (hk : k < (fieldRecs D (nodeRec D i)).length)
      (hv : fieldVariable ((fieldRecs D (nodeRec D i))[k]) = true) :
      EncCall D m child i s out ((fieldRecs D (nodeRec D i))[k]).node (fieldSlot v ((fieldRecs D (nodeRec D i))[k]))
        (varPre child v (fieldRecs D (nodeRec D i)) k out)

section
variable {D : Descriptor} {m : Memory} {child : EncChild}

theorem elems_comp {e c a : Nat} (out : ByteArray) (hs : (nodeRec D e).sszSize ≠ 0)
    (hbk : ¬(nodeRec D e).kind ≤ kindBoolean) :
    encElems D m child e c a out = (List.range c).foldl (elemStep D child e a) out := by
  simp only [encElems, hs, hbk, ne_eq, not_false_eq_true, if_true, if_false]
  rfl

theorem elems_nest {e c a : Nat} (out : ByteArray) (hs : (nodeRec D e).sszSize = 0) :
    encElems D m child e c a out = (List.range c).foldl (nestStep m child e a out.size) (out ++ holeBytes (4 * c)) := by
  simp only [encElems, hs, ne_eq, not_true_eq_false, if_false]
  rfl

/-- The state right after the call is at most the step's result. -/
theorem call_after (hc : ∀ j t o, o.size ≤ (child j t o).size) {i : Nat} {s : SlotRef} {out : ByteArray}
    {j : Nat} {t : SlotRef} {pre : ByteArray} (h : EncCall D m child i s out j t pre) :
    (child j t pre).size ≤ (encStep D m child i s out).size := by
  cases h with
  | elemFixed hb hs hbk hk =>
    rename_i c a k
    rw [step_elems hb, elems_comp out hs hbk]
    have := fold_at (elemStep D child j a) (fun o k => hc _ _ _) (List.range c) k (by rw [List.length_range]; exact hk) out
    simp only [List.getElem_range, List.take_range, Nat.min_eq_left (Nat.le_of_lt hk)] at this
    exact this
  | elemVar hb hs hk =>
    rename_i c a k
    rw [step_elems hb, elems_nest out hs]
    have := fold_at (nestStep m child j a out.size) (fun o k => Nat.le_trans (patch_size _ _ _) (hc _ _ _))
      (List.range c) k (by rw [List.length_range]; exact hk) (out ++ holeBytes (4 * c))
    simp only [List.getElem_range, List.take_range, Nat.min_eq_left (Nat.le_of_lt hk)] at this
    unfold nestPre nestBefore
    exact this
  | fieldFixed hb hk hv =>
    rename_i v k
    rw [(step_fields hb out).1, EncodeWalk.fields_passes]
    refine Nat.le_trans ?_ (fold_mono _ (fun o f => ?_) _ _)
    · have := fold_at (fixedStep child v) (fun o f => ?_) _ _ hk out
      · unfold fixedStep at this
        rw [if_neg (by rw [hv]; decide)] at this
        exact this
      · unfold fixedStep; split
        · simp
        · exact hc _ _ _
    · split
      · exact Nat.le_trans (patch_size _ _ _) (hc _ _ _)
      · exact Nat.le_refl _
  | fieldVar hb hk hv =>
    rename_i v k
    rw [(step_fields hb out).1, EncodeWalk.fields_passes]
    have := fold_at (varStep child v out.size) (fun o f => ?_) _ _ hk (encFixedPass child v (fieldRecs D (nodeRec D i)) out)
    · unfold varStep at this
      rw [if_pos hv] at this
      unfold varPre varBefore
      rw [List.getElem?_eq_getElem hk, Option.getD_some]
      exact this
    · unfold varStep; split
      · exact Nat.le_trans (patch_size _ _ _) (hc _ _ _)
      · exact Nat.le_refl _

/-! ## The call sites of an accepted call -/

section
variable {childC : EncChildC}

theorem partC_elems {n : TypeNode} {r b e c a : Nat} (h : partBody m n r b = .elems e c a) (out : ByteArray) :
    encPartC D m childC n r b out = encElemsC D m childC e c a out := by
  unfold partBody at h
  by_cases h1 : n.kind = kindContainer
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h4 : n.kind = kindByteList
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases h6 : n.kind = kindBitList
  · rw [if_pos h6] at h; cases h
  rw [if_neg h6] at h
  cases h
  simp only [encPartC, h1, h4, h6, if_false]

theorem partC_fields {n : TypeNode} {r b v : Nat} (h : partBody m n r b = .fields v) (out : ByteArray) :
    encPartC D m childC n r b out = encFieldsC D childC n v out := by
  unfold partBody at h
  by_cases h1 : n.kind = kindContainer
  · rw [if_pos h1] at h; cases h
    simp only [encPartC, h1, if_true]
  rw [if_neg h1] at h
  by_cases h4 : n.kind = kindByteList
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases h6 : n.kind = kindBitList
  · rw [if_pos h6] at h; cases h
  rw [if_neg h6] at h
  cases h

theorem stepC_elems {i : Nat} {s : SlotRef} {e c a : Nat} (h : encBody D m i s = .elems e c a) (out : ByteArray) :
    encStepC D m childC i s out = encElemsC D m childC e c a out := by
  unfold encBody at h
  by_cases hf : s.form ≠ formPlace
  · rw [if_pos hf] at h
    by_cases hk : (nodeRec D i).kind = kindContainer
    · rw [if_pos hk] at h; cases h
    rw [if_neg hk] at h
    rw [← partC_elems h out]
    simp [encStepC, hf, hk]
  rw [if_neg hf] at h
  have hf' : s.form = formPlace := Decidable.of_not_not hf
  by_cases hs : (nodeRec D i).sszSize = 0
  · rw [if_pos hs] at h
    rw [← partC_elems h out]
    simp [encStepC, hf', hs]
  rw [if_neg hs] at h
  by_cases hk : (nodeRec D i).kind = kindContainer
  · rw [if_pos hk] at h; cases h
  rw [if_neg hk] at h
  by_cases hv : (nodeRec D i).kind = kindVector
  · rw [if_pos hv] at h; cases h
    have h2 : (kindVector = kindContainer) ↔ False := by decide
    simp [encStepC, hf', hs, hv, h2]
  · rw [if_neg hv] at h; cases h

theorem stepC_fields {i : Nat} {s : SlotRef} {v : Nat} (h : encBody D m i s = .fields v) (out : ByteArray) :
    encStepC D m childC i s out = encFieldsC D childC (nodeRec D i) v out := by
  unfold encBody at h
  by_cases hf : s.form ≠ formPlace
  · rw [if_pos hf] at h
    by_cases hk : (nodeRec D i).kind = kindContainer
    · rw [if_pos hk] at h; cases h
      simp [encStepC, hf, hk]
    rw [if_neg hk] at h
    rw [← partC_fields h out]
    simp [encStepC, hf, hk]
  rw [if_neg hf] at h
  have hf' : s.form = formPlace := Decidable.of_not_not hf
  by_cases hs : (nodeRec D i).sszSize = 0
  · rw [if_pos hs] at h
    rw [← partC_fields h out]
    simp [encStepC, hf', hs]
  rw [if_neg hs] at h
  by_cases hk : (nodeRec D i).kind = kindContainer
  · rw [if_pos hk] at h; cases h
    simp [encStepC, hf', hs, hk]
  rw [if_neg hk] at h
  by_cases hv : (nodeRec D i).kind = kindVector
  · rw [if_pos hv] at h; cases h
  · rw [if_neg hv] at h; cases h

/-- In an accepted call with refusals whose accepted recursive calls give the bytes of
`child`, every recursive call is made at its walk state `pre` and is accepted. -/
theorem callC_ok (hag : ∀ j t o r, childC j t o = .ok r → r = child j t o) {i : Nat} {s : SlotRef}
    {out : ByteArray} {j : Nat} {t : SlotRef} {pre : ByteArray} (h : EncCall D m child i s out j t pre)
    {r : ByteArray} (hr : encStepC D m childC i s out = .ok r) : ∃ r', childC j t pre = .ok r' := by
  cases h with
  | elemFixed hb hs hbk hk =>
    rename_i c a k
    rw [stepC_elems hb] at hr
    simp only [encElemsC, hs, hbk, ne_eq, not_false_eq_true, if_true, if_false] at hr
    have := EncodeWalk.foldlM_prefix (elemStep D child j a) _ (fun o x o' ho => hag _ _ _ _ ho) _ _ _ hr k
      (by rw [List.length_range]; exact hk)
    simp only [List.getElem_range, List.take_range, Nat.min_eq_left (Nat.le_of_lt hk)] at this
    exact this
  | elemVar hb hs hk =>
    rename_i c a k
    rw [stepC_elems hb] at hr
    simp only [encElemsC, hs, ne_eq, not_true_eq_false, if_false] at hr
    have := EncodeWalk.foldlM_prefix (nestStep m child j a out.size) _ (fun o x o' ho => by
      split at ho
      · exact hag _ _ _ _ ho
      · cases ho) _ _ _ hr k (by rw [List.length_range]; exact hk)
    simp only [List.getElem_range, List.take_range, Nat.min_eq_left (Nat.le_of_lt hk)] at this
    obtain ⟨o', ho'⟩ := this
    split at ho'
    · exact ⟨o', ho'⟩
    · cases ho'
  | fieldFixed hb hk hv =>
    rename_i v k
    rw [stepC_fields hb] at hr
    unfold encFieldsC at hr
    dsimp only at hr
    split at hr
    · cases hr
    · rename_i o1 h1
      unfold encFixedPassC at h1
      have := EncodeWalk.foldlM_prefix (fixedStep child v) _ (fun o x o' ho => by
        unfold fixedStep
        by_cases hx : fieldVariable x = true
        · rw [if_pos hx] at ho ⊢; simp only [Except.ok.injEq] at ho; exact ho.symm
        · rw [if_neg hx] at ho ⊢; exact hag _ _ _ _ ho) _ _ _ h1 k hk
      rw [if_neg (by rw [hv]; decide)] at this
      exact this
  | fieldVar hb hk hv =>
    rename_i v k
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
      · unfold varPre varBefore
        rw [List.getElem?_eq_getElem hk, Option.getD_some]
        exact ⟨o', ho'⟩
      · cases ho'

end

end

end Ssz.Proofs.Reference.CallSite.EncodeChild
