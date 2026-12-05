import SszProofs.Reference.DecodeStoresVarLoop

/-!
Stores of a vector of fixed-size elements in place (label 20) and of a list of
fixed-size elements in a part (label 50): the entries' stores realize the concatenated
images; for the list the `PartRef` is stored first.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

/-! ## Images of a sequence -/

theorem imgF_vector_split {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindVector)
    (hs : n.sszSize ≠ 0) (hij : i < n.element) (hj : n.element < D.nodesCount) (vs : List Value) (imgs : List Image)
    (himgs : ∀ G, 2 * (D.nodesCount - n.element) + 2 ≤ G →
      vs.mapM (fun x => fixedImage D G n.element x) = some imgs)
    (img : Image) (h : ImgF D i (.seq vs) img) : img = Image.concat imgs := by
  have h2 : ∀ G, 2 * (D.nodesCount - i) + 2 ≤ G → fixedImage D G i (.seq vs) = some (Image.concat imgs) := by
    intro G hG
    obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    simp [fixedImage, hn, hs, hk, himgs G' (by omega)]
  have h1 := h _ (Nat.le_refl _)
  rw [h2 _ (Nat.le_refl _)] at h1; exact (Option.some.inj h1).symm

theorem imgP_seq_split {i : Nat} {n en : TypeNode} (hn : D.node? i = some n)
    (hkind : n.kind = kindList ∨ n.kind = kindVector) (hs0 : n.sszSize = 0)
    (hen : D.node? n.element = some en) (hij : i < n.element) (hj : n.element < D.nodesCount)
    (vs : List Value) (imgs : List Image)
    (himgs : ∀ G, 2 * (D.nodesCount - n.element) + 2 ≤ G →
      (if en.sszSize ≠ 0 then vs.mapM (fun x => fixedImage D G n.element x)
        else vs.mapM (fun x => varImage D G n.element x)) = some imgs)
    (pc : Image × Nat) (h : ImgP D i (.seq vs) pc) : pc = (Image.concat imgs, vs.length) := by
  have hkc : (nodeRec D i).kind ≠ kindContainer := by
    rw [EncodeComposes.nodeRec_of hn]; rcases hkind with hk | hk <;> rw [hk] <;> decide
  have kb : ¬n.kind = kindByteList := by rcases hkind with hk | hk <;> rw [hk] <;> decide
  have kl : ¬n.kind = kindBitList := by rcases hkind with hk | hk <;> rw [hk] <;> decide
  have h2 : ∀ G, 2 * (D.nodesCount - i) + 1 ≤ G →
      partImage D G i (.seq vs) = some (Image.concat imgs, vs.length) := by
    intro G hG
    obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    have hm := himgs G' (by omega)
    have kk1 : ¬kindList = kindByteList := by decide
    have kk2 : ¬kindList = kindBitList := by decide
    have kk3 : ¬kindVector = kindByteList := by decide
    have kk4 : ¬kindVector = kindBitList := by decide
    by_cases hes : en.sszSize = 0
    · rw [if_neg (by simpa using hes)] at hm
      rcases hkind with hk | hk <;> simp [partImage, hn, hs0, hk, kb, kl, hen, hes, hm, kk1, kk2, kk3, kk4]
    · rw [if_pos hes] at hm
      rcases hkind with hk | hk <;> simp [partImage, hn, hs0, hk, kb, kl, hen, hes, hm, kk1, kk2, kk3, kk4]
  have h1 := h (2 * (D.nodesCount - i) + 1) (by rw [if_neg hkc]; exact Nat.le_refl _)
  rw [h2 _ (Nat.le_refl _)] at h1; exact (Option.some.inj h1).symm

/-! ## A vector in place -/

theorem stores_fixedVector (hW : WalkOk D m e pos0 F) (hS : SOk D m e pos0 F) (hN : MerkleSeq.AllValid D)
    {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindVector) (hs : n.sszSize ≠ 0)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hw : (Desc.vector ed n.length).wellFormed = .ok ()) {s : SlotRef} {scope rel : Nat} {st st' : DState}
    {v : Value} {rel' : Nat} (hpos : st.pos = pos0 + rel) (hrel : rel ≤ e - pos0)
    (hv : V010.deser (.vector ed n.length) (dat m pos0 e) rel scope = .ok (v, rel'))
    (hwk : (if scope ≠ n.sszSize then .error Status.SCOPE
       else decFixedEntries (decWalk D m e F) n.element n.length s.p (nodeRec D n.element).memSize s.b
        (nodeRec D n.element).sszSize st) = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ ∀ img, ImgF D i v img → Good img ∧ Realizes ws (imgT s.p img) := by
  obtain ⟨en, hen, hij, hsz⟩ := EncodeComposes.vector_facts D hN i n hn hk
  have hre := EncodeComposes.nodeRec_of hen
  have hj := MerkleReaders.node_lt hen
  have hes : en.sszSize ≠ 0 := by intro h; rw [h] at hsz; simp at hsz; exact hs hsz
  have hew := (wf_vector hw).2
  have hfix := desc_fixed D hN g n.element ed hd hew
  rw [hre] at hfix
  rw [V010.deser] at hv
  simp only [hfix, szOf, if_neg hes] at hv
  split at hv; · cases hv
  split at hwk; · cases hwk
  have hl := fixed_loop hW n.element hj (child_need hij hj hF) g ed hd hew (by rw [hre]; exact hes)
    (nodeRec D n.element).memSize s.b n.length s.p rel st hpos hrel
  cases hr2 : V010.readElems ed (dat m pos0 e) rel (List.replicate n.length en.sszSize) with
  | error c => rw [hr2] at hv; cases hv
  | ok vq =>
    obtain ⟨vs, q⟩ := vq
    rw [hr2] at hv
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    have hr2' : V010.readElems ed (dat m pos0 e) rel (List.replicate n.length (nodeRec D n.element).sszSize) =
        .ok (vs, q) := by rw [hre]; exact hr2
    rw [hr2', hwk] at hl
    obtain ⟨_, _, _, _, _, hall, _⟩ := hl
    obtain ⟨imgs, himgs, _, _⟩ := mapM_imgs (fun G x => fixedImage D G n.element x)
      (2 * (D.nodesCount - n.element) + 2) (fun _ => True) vs
      (fun x hx => let ⟨im, h1, _⟩ := hall x hx; ⟨im, h1, trivial⟩)
    have hall2 := mapM_all2 _ _ vs imgs himgs
    obtain ⟨ws, hws, _, hsr⟩ := fixed_stores hW hS n.element hj (child_need hij hj hF) g ed hd hew
      (by rw [hre]; exact hes) _ s.b rfl n.length s.p rel st st' vs q hpos hrel hr2' hwk
    refine ⟨ws, hws, fun img himg => ?_⟩
    rw [imgF_vector_split hn hk hs hij hj vs imgs himgs img himg]
    exact hsr imgs hall2

/-! ## A list of fixed-size elements -/

theorem stores_listFixed (hW : WalkOk D m e pos0 F) (hS : SOk D m e pos0 F) (hN : MerkleSeq.AllValid D)
    {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindList)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hw : (Desc.list ed n.length).wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize ≠ 0)
    {r b scope rel : Nat} {st st' : DState} {v : Value} {rel' : Nat} (hpos : st.pos = pos0 + rel)
    (hrel : rel ≤ e - pos0)
    (hv : V010.deser (.list ed n.length) (dat m pos0 e) rel scope = .ok (v, rel'))
    (hwk : decElems D m (decWalk D m e F) n r b scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ PStores D i r b st.next v ws := by
  have hv0 := hN i (MerkleReaders.node_lt hn)
  have hs0 := node_list hv0 hn hk
  obtain ⟨en, _, hen, _, _⟩ := node_seq hv0 hn (Or.inr hk)
  have hij : i < n.element := by
    obtain ⟨n', x, hn', _, _, _, _, _, _, _, hseq, _⟩ := hv0
    rw [hn] at hn'; cases hn'
    exact (hseq (Or.inr hk)).1
  have hre := EncodeComposes.nodeRec_of hen
  have hj := MerkleReaders.node_lt hen
  have hew := wf_list hw
  have hfix := desc_fixed D hN g n.element ed hd hew
  have hes' : en.sszSize ≠ 0 := by rw [← hre]; exact hes
  rw [V010.deser] at hv
  unfold decElems at hwk
  dsimp only at hwk
  rw [if_pos hes] at hwk
  by_cases h0 : scope = 0
  · rw [if_pos h0] at hv hwk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hv hwk
    obtain ⟨rfl, _⟩ := hv
    subst hwk
    refine ⟨[partRefWrite r st.next b 0], rfl, fun pc hpc => ?_⟩
    rw [imgP_seq_split hn (Or.inl hk) hs0 hen hij hj [] [] (fun G _ => by rw [if_pos hes']; rfl) pc hpc]
    refine ⟨good_concat [] (by simp), realizes_congr (realizes_single r _) (fun p => ?_)⟩
    unfold partAt
    rw [concat_nil, imgT_zeros]
    rfl
  rw [if_neg h0] at hv hwk
  rw [hfix] at hv
  simp only [szOf, if_neg hes] at hv
  by_cases h1 : scope % (nodeRec D n.element).sszSize ≠ 0
  · rw [if_pos h1] at hv; cases hv
  rw [if_neg h1] at hv hwk
  by_cases h2 : n.length < scope / (nodeRec D n.element).sszSize
  · rw [if_pos h2] at hv; cases hv
  rw [if_neg h2] at hv hwk
  have hl := fixed_loop hW n.element hj (child_need hij hj hF) g ed hd hew hes
    (nodeRec D n.element).memSize b (scope / (nodeRec D n.element).sszSize) st.next rel
    { st.store (partRefWrite r st.next b (scope / (nodeRec D n.element).sszSize)) with
      next := st.next + roundUp8 ((nodeRec D n.element).memSize * (scope / (nodeRec D n.element).sszSize)) }
    (by simp [DState.store, hpos]) hrel
  cases hr2 : V010.readElems ed (dat m pos0 e) rel
      (List.replicate (scope / (nodeRec D n.element).sszSize) (nodeRec D n.element).sszSize) with
  | error c => rw [hr2] at hv; cases hv
  | ok vq =>
    obtain ⟨vs, q⟩ := vq
    rw [hr2] at hv
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    rw [hr2, hwk] at hl
    obtain ⟨_, _, _, _, hlen, hall, _⟩ := hl
    obtain ⟨imgs, himgs, _, _⟩ := mapM_imgs (fun G x => fixedImage D G n.element x)
      (2 * (D.nodesCount - n.element) + 2) (fun _ => True) vs
      (fun x hx => let ⟨im, h1, _⟩ := hall x hx; ⟨im, h1, trivial⟩)
    have hall2 := mapM_all2 _ _ vs imgs himgs
    obtain ⟨ws, hws, _, hsr⟩ := fixed_stores hW hS n.element hj (child_need hij hj hF) g ed hd hew hes _ b rfl
      _ st.next rel _ st' vs q (by simp [DState.store, hpos]) hrel hr2 hwk
    refine ⟨[partRefWrite r st.next b (scope / (nodeRec D n.element).sszSize)] ++ ws,
      by rw [hws]; simp [DState.store], fun pc hpc => ?_⟩
    rw [imgP_seq_split hn (Or.inl hk) hs0 hen hij hj vs imgs (fun G hG => by rw [if_pos hes']; exact himgs G hG)
      pc hpc]
    obtain ⟨g1, r1⟩ := hsr imgs hall2
    refine ⟨g1, realizes_congr (realizes_append (realizes_single r _) r1) (fun p => ?_)⟩
    unfold partAt
    rw [hlen]
    rfl

end Ssz.Proofs.Reference.DecodeStores
