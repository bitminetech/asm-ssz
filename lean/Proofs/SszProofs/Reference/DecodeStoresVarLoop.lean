import SszProofs.Reference.DecodeStoresFixedSeq

/-!
Stores of the nested entries (`decNestedEntries`, label 67): entry `k` is a nested value
at the current `cursor.next` and realizes its nested image there, so the loop realizes
the concatenation of the nested images from the `cursor.next` it starts at.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

/-- A `mapM` that gives the same list at every fuel from a bound pairs each value with
its image. -/
theorem mapM_all2 {α : Type} (f : Nat → Value → Option α) (bound : Nat) :
    ∀ (vs : List Value) (as : List α), (∀ G, bound ≤ G → vs.mapM (f G) = some as) →
      All2 (fun x a => ∀ G, bound ≤ G → f G x = some a) vs as
  | [], [], _ => .nil
  | [], a :: as, h => by have := h bound (Nat.le_refl _); simp at this
  | x :: xs, [], h => by
    have := h bound (Nat.le_refl _)
    rw [List.mapM_cons] at this
    cases hx : f bound x with
    | none => simp [hx] at this
    | some a =>
      cases hr : xs.mapM (f bound) with
      | none => simp [hx, hr] at this
      | some l => simp [hx, hr] at this
  | x :: xs, a :: as, h => by
    have key : ∀ G, bound ≤ G → f G x = some a ∧ xs.mapM (f G) = some as := by
      intro G hG
      have := h G hG
      rw [List.mapM_cons] at this
      cases hx : f G x with
      | none => simp [hx] at this
      | some a' =>
        cases hr : xs.mapM (f G) with
        | none => simp [hx, hr] at this
        | some l =>
          simp [hx, hr] at this
          obtain ⟨rfl, rfl⟩ := this; exact ⟨rfl, rfl⟩
    exact .cons (fun G hG => (key G hG).1) (mapM_all2 f bound xs as (fun G hG => (key G hG).2))

/-- The nested image at every fuel from `2 (N − j) + 2`. -/
def ImgV2 (D : Descriptor) (j : Nat) (x : Value) (img : Image) : Prop :=
  ∀ G, 2 * (D.nodesCount - j) + 2 ≤ G → varImage D G j x = some img

theorem imgV2_of {j : Nat} {x : Value} {img : Image} (h : ImgV D j x img) : ImgV2 D j x img :=
  fun G hG => h G (by split <;> omega)

theorem imgV2_uniq {j : Nat} {x : Value} {a b : Image} (ha : ImgV D j x a) (hb : ImgV2 D j x b) : a = b := by
  have h1 := ha (2 * (D.nodesCount - j) + 2) (by split <;> omega)
  rw [hb _ (Nat.le_refl _)] at h1; exact (Option.some.inj h1).symm

theorem nested_stores (hW : WalkOk D m e pos0 F) (hS : SOk D m e pos0 F) (j : Nat) (hj : j < D.nodesCount)
    (hF : 2 * (D.nodesCount - j) ≤ F) (g : Nat) (ed : Desc) (hd : D.desc g j = some ed)
    (hw : ed.wellFormed = .ok ()) (hsz : (nodeRec D j).sszSize = 0) (scope : Nat) :
    ∀ (count t rel : Nat) (st st' : DState) (vs : List Value) (q : Nat), st.pos = pos0 + rel → rel ≤ e - pos0 →
      V010.readElems ed (dat m pos0 e) rel (spanList m t scope count) = .ok (vs, q) →
      decNestedEntries m (decWalk D m e F) j t scope count st = .ok st' →
      ∃ ws, st'.writes = st.writes ++ ws ∧
        ∀ imgs, All2 (ImgV2 D j) vs imgs → Good (Image.concat imgs) ∧ Realizes ws (imgT st.next (Image.concat imgs))
  | 0, t, rel, st, st', vs, q, hpos, hrel, hr, hw' => by
    simp only [spanList, List.range_zero, List.map_nil] at hr
    rw [V010.readElems] at hr
    cases hr
    cases hw'
    refine ⟨[], by simp, fun imgs h => ?_⟩
    cases h
    exact ⟨good_zeros 0, realizes_congr realizes_nil (fun p => (imgT_zeros _ 0 p).symm)⟩
  | count + 1, t, rel, st, st', vs, q, hpos, hrel, hr, hw' => by
    rw [spanList_succ, V010.readElems] at hr
    rw [nestedEntries_cons] at hw'
    have hneed : needW D j ⟨st.next, st.next, formNested⟩ ≤ F := by
      unfold needW; dsimp only; rw [if_neg (show ¬formNested = formPlace by decide)]; omega
    have hc := hW j ⟨st.next, st.next, formNested⟩
      ((if 0 + 1 < count + 1 then u32At m (t + 4) else scope) - u32At m t) rel g st ed hj hneed
      (Or.inr ⟨hsz, Or.inl rfl⟩) hd hw hpos hrel
    cases hd1 : V010.deser ed (dat m pos0 e) rel
        ((if 0 + 1 < count + 1 then u32At m (t + 4) else scope) - u32At m t) with
    | error c => rw [hd1] at hr; cases hr
    | ok vp =>
      obtain ⟨x, p⟩ := vp
      rw [hd1] at hr hc
      simp only at hr
      obtain ⟨st1, h1, hp1, hpl, haft⟩ := hc
      rw [h1] at hw'
      simp only at hw'
      unfold After at haft
      rw [if_neg (show ¬formNested = formPlace by decide)] at haft
      obtain ⟨img0, himg0, hn1, _⟩ := haft
      dsimp only at hn1
      obtain ⟨ws1, hws1, hsr1⟩ := hS j ⟨st.next, st.next, formNested⟩ _ rel g st ed hj hneed
        (Or.inr ⟨hsz, Or.inl rfl⟩) hd hw hpos hrel (fun h => ((show ¬formNested = formPlace by decide) h).elim) x p st1 hd1 h1
      cases hr2 : V010.readElems ed (dat m pos0 e) p (spanList m (t + 4) scope count) with
      | error c => rw [hr2] at hr; cases hr
      | ok vq =>
        obtain ⟨vs', q'⟩ := vq
        rw [hr2] at hr
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨ws2, hws2, hsr2⟩ :=
          nested_stores hW hS j hj hF g ed hd hw hsz scope count (t + 4) p st1 st' vs' q' hp1 hpl hr2 hw'
        refine ⟨ws1 ++ ws2, by rw [hws2, hws1, List.append_assoc], fun imgs h => ?_⟩
        cases h with
        | cons hx hrest =>
          rename_i img imgs'
          unfold SRes at hsr1
          dsimp only at hsr1
          have hnt : ¬formNested = formTop := by decide
          rw [if_neg (show ¬formNested = formPlace by decide)] at hsr1
          simp only [hnt, ↓reduceIte] at hsr1
          have he := imgV2_uniq himg0 hx
          subst he
          obtain ⟨g1, r1⟩ := hsr1 img0 himg0
          obtain ⟨g2, r2⟩ := hsr2 imgs' hrest
          rw [concat_cons]
          refine ⟨good_append _ _ g1 g2, realizes_congr (realizes_append r1 r2) (fun p => ?_)⟩
          dsimp only
          rw [imgT_append _ _ g1.1, hn1]

end Ssz.Proofs.Reference.DecodeStores
