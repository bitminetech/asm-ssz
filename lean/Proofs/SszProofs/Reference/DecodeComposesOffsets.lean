import SszProofs.Reference.DecodeComposesFixedSeq

/-!
`DecodeComposes`, labels 65 and 67: the offset checks of the walk (`checkOffsets`)
are v0.1.0 `offset_table_spans` (`V010.spans`), and the nested entries
(`decNestedEntries`) are v0.1.0 `_read_elements` over those spans.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

/-- The `count` offsets of the table at `t`. -/
def offs (m : Memory) (t count : Nat) : List Nat := (List.range count).map fun k => u32At m (t + 4 * k)

/-- The span of each entry: to the next offset, or to the scope for the last. -/
def spanList (m : Memory) (t scope count : Nat) : List Nat :=
  (List.range count).map fun k =>
    (if k + 1 < count then u32At m (t + 4 * (k + 1)) else scope) - u32At m (t + 4 * k)

theorem offs_succ (m : Memory) (t count : Nat) : offs m t (count + 1) = u32At m t :: offs m (t + 4) count := by
  unfold offs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left; intro k _; simp only [Function.comp]; congr 1; omega

theorem spanList_succ (m : Memory) (t scope count : Nat) :
    spanList m t scope (count + 1) =
      ((if 0 + 1 < count + 1 then u32At m (t + 4) else scope) - u32At m t) :: spanList m (t + 4) scope count := by
  unfold spanList
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left; intro k _; simp only [Function.comp]
  have h1 : (k + 1 + 1 < count + 1) = (k + 1 < count) := propext (by omega)
  simp only [Nat.succ_eq_add_one, h1]
  rw [show t + 4 * (k + 1 + 1) = t + 4 + 4 * (k + 1) by omega, show t + 4 * (k + 1) = t + 4 + 4 * k by omega]

/-- One step of label 65. -/
def chk (m : Memory) (t scope count k : Nat) : Except Nat Unit :=
  if k + 1 < count then
    (if u32At m (t + 4 * (k + 1)) < u32At m (t + 4 * k) then .error Status.OFFSET_UNORDERED else .ok ())
  else if scope < u32At m (t + 4 * k) then .error Status.OFFSET_PAST_SCOPE else .ok ()

theorem checkOffsets_eq (m : Memory) (t scope count : Nat) :
    checkOffsets m t scope count = (List.range count).foldlM (fun _ k => chk m t scope count k) () := rfl

theorem chk_succ (m : Memory) (t scope count k : Nat) : chk m t scope (count + 1) (k + 1) = chk m (t + 4) scope count k := by
  unfold chk
  have h1 : (k + 1 + 1 < count + 1) = (k + 1 < count) := propext (by omega)
  simp only [h1]
  rw [show t + 4 * (k + 1 + 1) = t + 4 + 4 * (k + 1) by omega, show t + 4 * (k + 1) = t + 4 + 4 * k by omega]

theorem checkOffsets_succ (m : Memory) (t scope count : Nat) :
    checkOffsets m t scope (count + 1) =
      match chk m t scope (count + 1) 0 with
      | .error c => .error c
      | .ok () => checkOffsets m (t + 4) scope count := by
  rw [checkOffsets_eq, checkOffsets_eq, List.range_succ_eq_map, List.foldlM_cons]
  cases chk m t scope (count + 1) 0 with
  | error c => rfl
  | ok u =>
    show List.foldlM _ () (List.map Nat.succ (List.range count)) = _
    rw [foldlM_map']
    exact congrArg (fun f => List.foldlM f () (List.range count)) (by funext u k; exact chk_succ m t scope count k)

theorem chk_zero (m : Memory) (t scope count : Nat) :
    chk m t scope (count + 1) 0 =
      if 0 < count then (if u32At m (t + 4) < u32At m t then .error Status.OFFSET_UNORDERED else .ok ())
      else if scope < u32At m t then .error Status.OFFSET_PAST_SCOPE else .ok () := by
  unfold chk
  simp only [Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.lt_add_left_iff_pos]

/-- The offset checks are `offset_table_spans`: the same refusal, and on acceptance
the spans `spanList`. -/
theorem spans_eq (m : Memory) (scope : Nat) : ∀ (count t : Nat),
    V010.spans (offs m t count) scope = (checkOffsets m t scope count).map (fun _ => spanList m t scope count)
  | 0, t => rfl
  | count + 1, t => by
    unfold V010.spans
    rw [offs_succ, checkOffsets_succ, spanList_succ, chk_zero]
    cases count with
    | zero =>
      simp only [offs, List.range_zero, List.map_nil, V010.spans.go, Nat.lt_irrefl, if_false]
      by_cases h : scope < u32At m t
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl
    | succ c =>
      rw [offs_succ]
      simp only [V010.spans.go, show 0 < c + 1 by omega, show 0 + 1 < c + 1 + 1 by omega, if_true]
      have ih := spans_eq m scope (c + 1) (t + 4)
      unfold V010.spans at ih
      rw [offs_succ] at ih
      by_cases h : u32At m (t + 4) < u32At m t
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h, ih]
        cases checkOffsets m (t + 4) scope (c + 1) with
        | error x => rfl
        | ok u => rfl

theorem nestedEntries_cons (child : DecChild) (j t scope count : Nat) (st : DState) :
    decNestedEntries m child j t scope (count + 1) st =
      match child j ⟨st.next, st.next, formNested⟩
          ((if 0 + 1 < count + 1 then u32At m (t + 4) else scope) - u32At m t) st with
      | .error c => .error c
      | .ok st' => decNestedEntries m child j (t + 4) scope count st' := by
  unfold decNestedEntries
  rw [List.range_succ_eq_map, List.foldlM_cons]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  have hf : (fun (st : DState) (k : Nat) =>
      child j ⟨st.next, st.next, formNested⟩
        ((if k + 1 + 1 < count + 1 then u32At m (t + 4 * (k + 1 + 1)) else scope) - u32At m (t + 4 * (k + 1))) st) =
      (fun (st : DState) (k : Nat) =>
      child j ⟨st.next, st.next, formNested⟩
        ((if k + 1 < count then u32At m (t + 4 + 4 * (k + 1)) else scope) - u32At m (t + 4 + 4 * k)) st) := by
    funext st k
    have h1 : (k + 1 + 1 < count + 1) = (k + 1 < count) := propext (by omega)
    simp only [h1]
    rw [show t + 4 * (k + 1 + 1) = t + 4 + 4 * (k + 1) by omega, show t + 4 * (k + 1) = t + 4 + 4 * k by omega]
  cases child j ⟨st.next, st.next, formNested⟩ ((if 0 + 1 < count + 1 then u32At m (t + 4) else scope) - u32At m t) st with
  | error c => rfl
  | ok st' =>
    show List.foldlM _ st' (List.map Nat.succ (List.range count)) = _
    rw [foldlM_map']
    exact congrArg (fun f => List.foldlM f st' (List.range count)) hf

/-- The size of the nested image of `x` at node `j`. -/
def sizeV (D : Descriptor) (j : Nat) (x : Value) : Nat :=
  ((varImage D (2 * (D.nodesCount - j) + 2) j x).map Image.size).getD 0

theorem sizeV_of (j : Nat) (x : Value) (img : Image) (h : ImgV D j x img) : sizeV D j x = img.size := by
  unfold sizeV
  rw [h _ (by split <;> omega)]
  rfl

/-- Nested entries of node `j`, each read by a call at fuel `F`. -/
theorem nested_loop (hW : WalkOk D m e pos0 F) (j : Nat) (hj : j < D.nodesCount)
    (hF : 2 * (D.nodesCount - j) ≤ F) (g : Nat) (ed : Desc) (hd : D.desc g j = some ed)
    (hw : ed.wellFormed = .ok ()) (hsz : (nodeRec D j).sszSize = 0) (scope : Nat) :
    ∀ (count t rel : Nat) (st : DState), st.pos = pos0 + rel → rel ≤ e - pos0 →
      LRes e pos0 count st (fun x => ∃ img, ImgV D j x img ∧ img.size % 8 = 0)
        (fun vs nx => nx = st.next + (vs.map (sizeV D j)).sum)
        (V010.readElems ed (dat m pos0 e) rel (spanList m t scope count))
        (decNestedEntries m (decWalk D m e F) j t scope count st)
  | 0, t, rel, st, hpos, hrel => by
    simp only [spanList, List.range_zero, List.map_nil]
    rw [V010.readElems]
    exact ⟨st, rfl, hpos, hrel, rfl, by simp, by simp⟩
  | count + 1, t, rel, st, hpos, hrel => by
    rw [spanList_succ, V010.readElems, nestedEntries_cons]
    have hc := hW j ⟨st.next, st.next, formNested⟩
      ((if 0 + 1 < count + 1 then u32At m (t + 4) else scope) - u32At m t) rel g st ed hj
      (by unfold needW; dsimp only; rw [if_neg (show ¬formNested = formPlace by decide)]; omega)
      (Or.inr ⟨hsz, Or.inl rfl⟩) hd hw hpos hrel
    cases hr : V010.deser ed (dat m pos0 e) rel
        ((if 0 + 1 < count + 1 then u32At m (t + 4) else scope) - u32At m t) with
    | error c =>
      rw [hr] at hc
      simp only [Res] at hc
      rw [hc]; rfl
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hr] at hc
      obtain ⟨st1, h1, hp1, hpl, haft⟩ := hc
      unfold After at haft
      rw [if_neg (show ¬formNested = formPlace by decide)] at haft
      obtain ⟨img, himg, hn1, h8⟩ := haft
      dsimp only at hn1
      rw [h1]
      dsimp only
      have ih := nested_loop hW j hj hF g ed hd hw hsz scope count (t + 4) p st1 hp1 hpl
      cases hr2 : V010.readElems ed (dat m pos0 e) p (spanList m (t + 4) scope count) with
      | error c =>
        rw [hr2] at ih
        simp only [LRes] at ih
        rw [ih]; rfl
      | ok vq =>
        obtain ⟨vs, q⟩ := vq
        rw [hr2] at ih
        obtain ⟨st2, h2, hp2, hql, hlen, hall, hnx⟩ := ih
        refine ⟨st2, h2, hp2, hql, by simp [hlen], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨img, himg, h8⟩
          · exact hall x hx
        · show st2.next = st.next + ((v :: vs).map (sizeV D j)).sum
          rw [hnx, hn1, List.map_cons, List.sum_cons, sizeV_of j v img himg]
          omega

/-- Nested images of each value map to one list whose sizes sum as `sizeV`. -/
theorem mapM_varImgs (j : Nat) : ∀ (vs : List Value), (∀ x ∈ vs, ∃ img, ImgV D j x img ∧ img.size % 8 = 0) →
    ∃ imgs : List Image, (∀ G, 2 * (D.nodesCount - j) + 2 ≤ G → vs.mapM (varImage D G j) = some imgs) ∧
      (imgs.map Image.size).sum = (vs.map (sizeV D j)).sum ∧ (imgs.map Image.size).sum % 8 = 0
  | [], _ => ⟨[], fun _ _ => rfl, rfl, rfl⟩
  | x :: rest, h => by
    obtain ⟨img, himg, h8⟩ := h x (List.mem_cons_self ..)
    obtain ⟨imgs, has, hsum, hm⟩ := mapM_varImgs j rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨img :: imgs, fun G hG => ?_, ?_, ?_⟩
    · simp [List.mapM_cons, himg G (by split <;> omega), has G hG]
    · simp only [List.map_cons, List.sum_cons, hsum, sizeV_of j x img himg]
    · simp only [List.map_cons, List.sum_cons]; omega

end Ssz.Proofs.Reference.DecodeComposes
