import SszProofs.Reference.DecodeComposesBytes

/-!
`DecodeComposes`: entries in place (`decFixedEntries`, labels 20 and 50 with a fixed
size element) against v0.1.0 `_read_elements` over equal spans, and their images.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

/-- The walk's result of a loop of entries against v0.1.0 `_read_elements`: `count`
values, each with an image `P` holds for, `cursor.next` moved as `nx` says. -/
def LRes (e pos0 count : Nat) (st : DState) (P : Value → Prop) (nx : List Value → Nat → Prop) :
    Except Nat (List Value × Nat) → Except Nat DState → Prop
  | .error c, w => w = .error c
  | .ok (vs, rel'), w => ∃ st', w = .ok st' ∧ st'.pos = pos0 + rel' ∧ rel' ≤ e - pos0 ∧
      vs.length = count ∧ (∀ x ∈ vs, P x) ∧ nx vs st'.next

theorem foldlM_map' {σ α β : Type} (f : σ → β → Except Nat σ) (g : α → β) :
    ∀ (l : List α) (init : σ), (l.map g).foldlM f init = l.foldlM (fun s x => f s (g x)) init
  | [], _ => rfl
  | x :: l, init => by
    simp only [List.map_cons, List.foldlM_cons]
    cases f init (g x) with
    | error c => rfl
    | ok s => exact foldlM_map' f g l s

theorem fixedEntries_cons (child : DecChild) (j count a stride b esz : Nat) (st : DState) :
    decFixedEntries child j (count + 1) a stride b esz st =
      match child j ⟨a, b, formPlace⟩ esz st with
      | .error c => .error c
      | .ok st' => decFixedEntries child j count (a + stride) stride b esz st' := by
  unfold decFixedEntries
  rw [List.range_succ_eq_map, List.foldlM_cons]
  simp only [Nat.zero_mul, Nat.add_zero]
  have hf : (fun st k => child j ⟨a + (k + 1) * stride, b, formPlace⟩ esz st) =
      (fun st k => child j ⟨a + stride + k * stride, b, formPlace⟩ esz st) := by
    funext st k
    rw [Nat.succ_mul, Nat.add_comm (k * stride) stride, Nat.add_assoc]
  cases child j ⟨a, b, formPlace⟩ esz st with
  | error c => rfl
  | ok st' =>
    show List.foldlM (fun st k => child j ⟨a + k * stride, b, formPlace⟩ esz st) st'
      (List.map Nat.succ (List.range count)) = _
    rw [foldlM_map']
    exact congrArg (fun f => List.foldlM f st' (List.range count)) hf

theorem fixedEntries_zero (child : DecChild) (j a stride b esz : Nat) (st : DState) :
    decFixedEntries child j 0 a stride b esz st = .ok st := rfl

/-- Entries in place of node `j`, each read by a call at fuel `F`. -/
theorem fixed_loop (hW : WalkOk D m e pos0 F) (j : Nat) (hj : j < D.nodesCount)
    (hF : 2 * (D.nodesCount - j) + 1 ≤ F) (g : Nat) (ed : Desc) (hd : D.desc g j = some ed)
    (hw : ed.wellFormed = .ok ()) (hsz : (nodeRec D j).sszSize ≠ 0) (stride b : Nat) :
    ∀ (count a rel : Nat) (st : DState), st.pos = pos0 + rel → rel ≤ e - pos0 →
      LRes e pos0 count st (fun x => ∃ img, ImgF D j x img ∧ img.size = (nodeRec D j).memSize)
        (fun _ nx => nx = st.next)
        (V010.readElems ed (dat m pos0 e) rel (List.replicate count (nodeRec D j).sszSize))
        (decFixedEntries (decWalk D m e F) j count a stride b (nodeRec D j).sszSize st)
  | 0, a, rel, st, hpos, hrel => by
    rw [List.replicate_zero, V010.readElems, fixedEntries_zero]
    exact ⟨st, rfl, hpos, hrel, rfl, by simp, rfl⟩
  | count + 1, a, rel, st, hpos, hrel => by
    rw [List.replicate_succ, V010.readElems, fixedEntries_cons]
    have hc := hW j ⟨a, b, formPlace⟩ (nodeRec D j).sszSize rel g st ed hj
      (by unfold needW; simp only [if_true]; omega) (Or.inl rfl) hd hw hpos hrel
    cases hr : V010.deser ed (dat m pos0 e) rel (nodeRec D j).sszSize with
    | error c =>
      rw [hr] at hc
      simp only [Res] at hc
      rw [hc]; rfl
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hr] at hc
      obtain ⟨st1, h1, hp1, hpl, haft⟩ := hc
      unfold After at haft
      rw [if_pos rfl, if_pos hsz] at haft
      obtain ⟨hn1, img, himg, hsize⟩ := haft
      rw [h1]
      dsimp only
      have ih := fixed_loop hW j hj hF g ed hd hw hsz stride b count (a + stride) p st1 hp1 hpl
      cases hr2 : V010.readElems ed (dat m pos0 e) p (List.replicate count (nodeRec D j).sszSize) with
      | error c =>
        rw [hr2] at ih
        simp only [LRes] at ih
        rw [ih]; rfl
      | ok vq =>
        obtain ⟨vs, q⟩ := vq
        rw [hr2] at ih
        obtain ⟨st2, h2, hp2, hql, hlen, hall, hnx⟩ := ih
        refine ⟨st2, h2, hp2, hql, by simp [hlen], ?_, by rw [hnx, hn1]⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨img, himg, hsize⟩
        · exact hall x hx

/-! ## Images of a sequence -/

theorem concat_size_aux : ∀ (imgs : List Image) (acc : Image),
    (imgs.foldl Image.append acc).size = acc.size + (imgs.map Image.size).sum
  | [], acc => by simp
  | x :: rest, acc => by
    rw [List.foldl_cons, concat_size_aux rest, List.map_cons, List.sum_cons]
    simp only [Image.size, Image.append, ByteArray.size_append]
    omega

theorem concat_size (imgs : List Image) : (Image.concat imgs).size = (imgs.map Image.size).sum := by
  unfold Image.concat
  rw [concat_size_aux]
  simp [Image.zeros, Image.size, ByteArray.size]

theorem sum_const (imgs : List Image) (w : Nat) (h : ∀ x ∈ imgs, x.size = w) :
    (imgs.map Image.size).sum = imgs.length * w := by
  induction imgs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [Nat.succ_mul]; omega

/-- Images of each value, at every fuel from a bound, map to one list of images. -/
theorem mapM_imgs {α : Type} (f : Nat → Value → Option α) (bound : Nat) (P : α → Prop) :
    ∀ (vs : List Value), (∀ x ∈ vs, ∃ a, (∀ G, bound ≤ G → f G x = some a) ∧ P a) →
      ∃ as : List α, (∀ G, bound ≤ G → vs.mapM (f G) = some as) ∧ as.length = vs.length ∧ ∀ a ∈ as, P a
  | [], _ => ⟨[], fun _ _ => rfl, rfl, by simp⟩
  | x :: rest, h => by
    obtain ⟨a, ha, hp⟩ := h x (List.mem_cons_self ..)
    obtain ⟨as, has, hl, hall⟩ := mapM_imgs f bound P rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨a :: as, fun G hG => ?_, by simp [hl], ?_⟩
    · simp [List.mapM_cons, ha G hG, has G hG]
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hp
      · exact hall y hy

/-! ## A vector in place and a list of fixed-size elements -/

theorem child_need {D : Descriptor} {i j F : Nat} (hij : i < j) (hj : j < D.nodesCount)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) : 2 * (D.nodesCount - j) + 1 ≤ F := by omega

theorem place_fixedVector (hW : WalkOk D m e pos0 F) {i : Nat} {n : TypeNode} (hN : MerkleSeq.AllValid D)
    (hn : D.node? i = some n) (hk : n.kind = kindVector) (hs : n.sszSize ≠ 0)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hw : (Desc.vector ed n.length).wellFormed = .ok ())
    (s : SlotRef) (hsf : s.form = formPlace) (scope rel : Nat) (st : DState) (hpos : st.pos = pos0 + rel)
    (hrel : rel ≤ e - pos0) :
    Res D e pos0 i s st (V010.deser (.vector ed n.length) (dat m pos0 e) rel scope)
      (if scope ≠ n.sszSize then .error Status.SCOPE
       else decFixedEntries (decWalk D m e F) n.element n.length s.p (nodeRec D n.element).memSize s.b
        (nodeRec D n.element).sszSize st) := by
  obtain ⟨en, hen, hij, hsz⟩ := EncodeComposes.vector_facts D hN i n hn hk
  have hr := EncodeComposes.nodeRec_of hn
  have hre := EncodeComposes.nodeRec_of hen
  have hj := MerkleReaders.node_lt hen
  have hes : en.sszSize ≠ 0 := by intro h; rw [h] at hsz; simp at hsz; exact hs hsz
  rw [if_pos hes] at hsz
  have hew := (wf_vector hw).2
  have hfix := desc_fixed D hN g n.element ed hd hew
  rw [hre] at hfix
  rw [V010.deser]
  simp only [hfix, szOf, if_neg hes]
  by_cases h1 : scope = en.sszSize * n.length
  · rw [if_neg (by simpa using h1), if_neg (show ¬scope ≠ n.sszSize by rw [hsz]; rw [Nat.mul_comm]; omega)]
    have hl := fixed_loop hW n.element hj (child_need hij hj hF) g ed hd hew (by rw [hre]; exact hes)
      (nodeRec D n.element).memSize s.b n.length s.p rel st hpos hrel
    rw [hre] at hl ⊢
    cases hr2 : V010.readElems ed (dat m pos0 e) rel (List.replicate n.length en.sszSize) with
    | error c => rw [hr2] at hl; simp only [LRes] at hl; rw [hl]; rfl
    | ok vq =>
      obtain ⟨vs, q⟩ := vq
      rw [hr2] at hl
      obtain ⟨st2, h2, hp2, hql, hlen, hall, hnx⟩ := hl
      refine ⟨st2, h2, hp2, hql, ?_⟩
      unfold After
      rw [if_pos hsf, if_pos (by rw [hr]; exact hs)]
      refine ⟨hnx, ?_⟩
      obtain ⟨imgs, himgs, hil, hisz⟩ := mapM_imgs (fun G x => fixedImage D G n.element x)
        (2 * (D.nodesCount - n.element) + 2) (fun img => img.size = en.memSize) vs
        (fun x hx => hall x hx)
      refine ⟨Image.concat imgs, fun G hG => ?_, ?_⟩
      · obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
        simp [fixedImage, hn, hs, hk, himgs G' (by omega)]
      · rw [concat_size, sum_const imgs en.memSize hisz, hil, hlen, hr,
          ← ChildBuild.vector_fixed D hN i n hn hk hs en hen]
  · rw [if_pos (by simpa using h1), if_pos (show scope ≠ n.sszSize by rw [hsz]; rw [Nat.mul_comm]; omega)]; rfl

theorem list_fixed (hW : WalkOk D m e pos0 F) {i : Nat} {n : TypeNode} (hN : MerkleSeq.AllValid D)
    (hn : D.node? i = some n) (hk : n.kind = kindList)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hw : (Desc.list ed n.length).wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize ≠ 0)
    (r b scope rel : Nat) (st : DState) (hpos : st.pos = pos0 + rel) (hrel : rel ≤ e - pos0) :
    PRes D e pos0 i st (V010.deser (.list ed n.length) (dat m pos0 e) rel scope)
      (decElems D m (decWalk D m e F) n r b scope e st) := by
  have hv := hN i (MerkleReaders.node_lt hn)
  have hs0 := node_list hv hn hk
  obtain ⟨en, _, hen, _, _⟩ := node_seq hv hn (Or.inr hk)
  have hij : i < n.element := by
    obtain ⟨n', x, hn', _, _, _, _, _, _, _, hseq, _⟩ := hv
    rw [hn] at hn'; cases hn'
    exact (hseq (Or.inr hk)).1
  have hr := EncodeComposes.nodeRec_of hn
  have hre := EncodeComposes.nodeRec_of hen
  have hj := MerkleReaders.node_lt hen
  have hew := wf_list hw
  have hfix := desc_fixed D hN g n.element ed hd hew
  rw [hre] at hfix hes
  rw [V010.deser]
  unfold decElems
  simp only [hre, if_pos hes]
  by_cases h0 : scope = 0
  · rw [if_pos h0, if_pos h0]
    refine ⟨_, rfl, hpos, hrel, (Image.concat [], 0), fun G hG => ?_, by simp [DState.store, concat_size]; rfl⟩
    obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by split at hG <;> omega⟩
    simp [partImage, hn, hs0, hk, hen, hes, show ¬kindList = kindByteList by decide,
      show ¬kindList = kindBitList by decide]
  rw [if_neg h0, if_neg h0, hfix]
  simp only [szOf, if_neg hes]
  by_cases h1 : scope % en.sszSize ≠ 0
  · rw [if_pos h1, if_pos h1]; rfl
  rw [if_neg h1, if_neg h1]
  by_cases h2 : n.length < scope / en.sszSize
  · rw [if_pos h2, if_pos h2]; rfl
  rw [if_neg h2, if_neg h2]
  have hl := fixed_loop hW n.element hj (child_need hij hj hF) g ed hd hew (by rw [hre]; exact hes)
    (nodeRec D n.element).memSize b (scope / en.sszSize) st.next rel
    { st.store (partRefWrite r st.next b (scope / en.sszSize)) with
      next := st.next + roundUp8 (en.memSize * (scope / en.sszSize)) } (by simp [DState.store, hpos]) hrel
  rw [hre] at hl
  cases hr2 : V010.readElems ed (dat m pos0 e) rel (List.replicate (scope / en.sszSize) en.sszSize) with
  | error c => rw [hr2] at hl; simp only [LRes] at hl; rw [hl]; rfl
  | ok vq =>
    obtain ⟨vs, q⟩ := vq
    rw [hr2] at hl
    obtain ⟨st2, h2', hp2, hql, hlen, hall, hnx⟩ := hl
    obtain ⟨imgs, himgs, hil, hisz⟩ := mapM_imgs (fun G x => fixedImage D G n.element x)
      (2 * (D.nodesCount - n.element) + 2) (fun img => img.size = en.memSize) vs
      (fun x hx => hall x hx)
    refine ⟨st2, h2', hp2, hql, (Image.concat imgs, vs.length), fun G hG => ?_, ?_⟩
    · obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by split at hG <;> omega⟩
      simp [partImage, hn, hs0, hk, hen, hes, himgs G' (by split at hG <;> omega),
        show ¬kindList = kindByteList by decide, show ¬kindList = kindBitList by decide]
    · rw [hnx]
      simp only [DState.store]
      rw [concat_size, sum_const imgs en.memSize hisz, hil, hlen, Nat.mul_comm]

end Ssz.Proofs.Reference.DecodeComposes
