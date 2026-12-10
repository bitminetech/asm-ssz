import SszProofs.Reference.DecodeStoresStep
import SszProofs.Reference.TopComposesFinal

/-!
The stores of `DE_TOP`: after an accepted write pass at `v`, the stores give every byte
of the top image from `v` (from `v + 8` for a variable-size root, whose size header is
the caller's), padding 0 where no store reaches.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.TopComposes

/-- `decode_bytes` accepts only an encoding of the fixed size of a leaf type. -/
theorem db_cond (dd : Desc) (data : ByteArray) (val : Value) (h : V010.decodeBytes dd data = .ok val)
    (hshape : (∃ w, dd = .uint w) ∨ dd = .bool ∨ (∃ l, dd = .byteVector l) ∨ (∃ l, dd = .byteList l) ∨
      (∃ l, dd = .bitVector l) ∨ (∃ l, dd = .bitList l) ∨ (∃ e l, dd = .vector e l) ∨ (∃ e l, dd = .list e l) ∨
      (∃ ns fs, dd = .container ns fs) ∨ dd = .progressiveBitList none ∨
      (∃ e, dd = .progressiveList e none) ∨ (∃ a ns fs, dd = .progressiveContainer a ns fs)) :
    ∀ w, dd.fixedSize = some w → (∃ e k, dd = .vector e k) ∨ (∃ ns fs, dd = .container ns fs) ∨
      (∃ a ns fs, dd = .progressiveContainer a ns fs) ∨ w = data.size := by
  intro w hw
  rcases hshape with ⟨x, rfl⟩ | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨e, x, rfl⟩ | ⟨e, x, rfl⟩ |
    ⟨ns, fs, rfl⟩ | rfl | ⟨e, rfl⟩ | ⟨a, ns, fs, rfl⟩
  · simp only [Desc.fixedSize, Option.some.injEq] at hw
    subst hw
    unfold V010.decodeBytes at h
    dsimp only at h
    by_cases hc : data.size = x
    · right; right; right; omega
    · rw [if_pos hc] at h; cases h
  · simp only [Desc.fixedSize, Option.some.injEq] at hw
    subst hw
    unfold V010.decodeBytes V010.boolBytes at h
    dsimp only at h
    by_cases hc : data.size = 1
    · right; right; right; omega
    · rw [if_pos hc] at h; cases h
  · simp only [Desc.fixedSize, Option.some.injEq] at hw
    subst hw
    unfold V010.decodeBytes at h
    dsimp only at h
    by_cases hc : data.size = x
    · right; right; right; omega
    · rw [if_pos hc] at h; cases h
  · simp [Desc.fixedSize] at hw
  · simp only [Desc.fixedSize, Option.some.injEq] at hw
    subst hw
    unfold V010.decodeBytes at h
    dsimp only at h
    by_cases hc : data.size = (x + 7) / 8
    · right; right; right; omega
    · rw [if_pos hc] at h; cases h
  · simp [Desc.fixedSize] at hw
  · exact Or.inl ⟨e, x, rfl⟩
  · simp [Desc.fixedSize] at hw
  · exact Or.inr (Or.inl ⟨ns, fs, rfl⟩)
  · simp [Desc.fixedSize] at hw
  · simp [Desc.fixedSize] at hw
  · exact Or.inr (Or.inr (Or.inl ⟨a, ns, fs, rfl⟩))

theorem deser_of_decode (dd : Desc) (data : ByteArray) (val : Value) (h : V010.decodeBytes dd data = .ok val)
    (hc : ∀ w, dd.fixedSize = some w → (∃ e k, dd = .vector e k) ∨ (∃ ns fs, dd = .container ns fs) ∨
      (∃ a ns fs, dd = .progressiveContainer a ns fs) ∨ w = data.size) :
    ∃ p, V010.deser dd data 0 data.size = .ok (val, p) := by
  rw [db_eq dd data hc] at h
  unfold dbTail at h
  split at h
  · cases h
  · rename_i val' p hr
    split at h; · cases h
    cases h
    exact ⟨p, hr⟩

/-- The caller's value at `SSZ_FORM_TOP`: the nested image with its header not written. -/
theorem topImage_var_facts {D : Descriptor} {i : Nat} {n : TypeNode} {v : Value} {img0 img : Image}
    (hn : D.node? i = some n) (hs : n.sszSize = 0) (h0 : varImage D (valueFuel D) i v = some img0)
    (h : topImage D i v = some img) : img.bytes = img0.bytes ∧ ∀ k, 8 ≤ k → W img k = W img0 k := by
  simp [topImage, hn, hs, h0] at h
  subst h
  refine ⟨rfl, fun k hk => ?_⟩
  unfold W
  simp only [Array.set!, Array.getElem?_setIfInBounds, show ¬(0 = k) by omega, show ¬(1 = k) by omega,
    show ¬(2 = k) by omega, show ¬(3 = k) by omega, show ¬(4 = k) by omega, show ¬(5 = k) by omega,
    show ¬(6 = k) by omega, show ¬(7 = k) by omega, if_false]

/-- The written stores of the top image. -/
theorem top_stores (m : Memory) (d v start count : Nat) (hv : DescriptorValid m d) (val : Value) (size : Nat)
    (hdec : Reference.decode (descriptorAt m d) (bytesAt m start count) = .ok (val, size)) :
    ∃ st img, deTopWalk (descriptorAt m d) m v start count = .ok (st, size) ∧
      topImage (descriptorAt m d) (descriptorAt m d).root val = some img ∧ img.size = size ∧
      let z := if (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize = 0 then 8 else 0
      ∀ k, z ≤ k → k < size → ((lastStore st.writes (v + k)).getD 0) = img.bytes[k]! := by
  obtain ⟨_, hok⟩ := top_composes m d v start count hv
  obtain ⟨st, hst⟩ := hok val size hdec
  generalize hD : descriptorAt m d = D at hdec hst ⊢
  have hN : MerkleSeq.AllValid D := hD ▸ allValid_of m d hv
  have hE : D.NoEmptyVector := hD ▸ noEmpty_of m d hv
  have hr : D.root < D.nodesCount := hD ▸ hv.2.2.2.2.2.2.2.1
  obtain ⟨dd, hdd, hwd⟩ : ∃ dd, D.rootDesc = some dd ∧ dd.wellFormed = .ok () := hD ▸ hv.2.2.2.2.2.2.2.2.2.2.1
  have hn : D.node? D.root = some (nodeRec D D.root) := by unfold Descriptor.node?; rw [if_pos hr]; rfl
  -- the value is v0.1.0's stream decode of the whole input
  have hd2 : D.desc (D.nodesCount + 1) D.root = some dd := hdd
  rw [desc_succ D D.nodesCount D.root _ hn] at hd2
  have shape := dd_shape D D.nodesCount _ dd hd2
  have hshape : (∃ w, dd = .uint w) ∨ dd = .bool ∨ (∃ l, dd = .byteVector l) ∨ (∃ l, dd = .byteList l) ∨
      (∃ l, dd = .bitVector l) ∨ (∃ l, dd = .bitList l) ∨ (∃ e l, dd = .vector e l) ∨ (∃ e l, dd = .list e l) ∨
      (∃ ns fs, dd = .container ns fs) ∨ dd = .progressiveBitList none ∨
      (∃ e, dd = .progressiveList e none) ∨ (∃ a ns fs, dd = .progressiveContainer a ns fs) := by
    rcases shape with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, e, h⟩ | ⟨_, e, h⟩ | ⟨_, ns, fs, h⟩ |
      ⟨_, h⟩ | ⟨_, e, h⟩ | ⟨_, a, ns, fs, h⟩
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, h⟩))))))))))
  unfold Reference.decode at hdec
  rw [hdd] at hdec
  simp only at hdec
  cases hdb : V010.decodeBytes dd (bytesAt m start count) with
  | error c => rw [hdb] at hdec; cases hdec
  | ok val' =>
  rw [hdb] at hdec
  simp only at hdec
  cases hts : topImageSize D D.root val' with
  | none => rw [hts] at hdec; cases hdec
  | some sz =>
  rw [hts] at hdec
  simp only [Except.ok.injEq, Prod.mk.injEq] at hdec
  obtain ⟨rfl, rfl⟩ := hdec
  obtain ⟨img, himg, hisz⟩ : ∃ img, topImage D D.root val' = some img ∧ img.size = sz := by
    unfold topImageSize at hts
    cases h : topImage D D.root val' with
    | none => rw [h] at hts; cases hts
    | some img => rw [h] at hts; exact ⟨img, rfl, Option.some.inj hts⟩
  obtain ⟨p, hds⟩ := deser_of_decode dd _ val' hdb (db_cond dd _ val' hdb hshape)
  rw [bytesAt_size] at hds
  have hdat : dat m start (start + count) = bytesAt m start count := by
    show bytesAt m start (start + count - start) = _; rw [Nat.add_sub_cancel_left]
  have hWk := walkOk_all (m := m) (e := start + count) (pos0 := start) (by omega) hN hE (valueFuel D)
  have S := sOk_all (m := m) (e := start + count) (pos0 := start) (by omega) hN hE (valueFuel D)
  refine ⟨st, img, hst, himg, hisz, ?_⟩
  unfold deTopWalk at hst
  dsimp only at hst
  by_cases hs : (nodeRec D D.root).sszSize = 0
  · -- variable size: `SSZ_FORM_TOP`
    rw [if_neg (by simpa using hs)] at hst
    cases hw : decWalk D m (start + count) (valueFuel D) D.root ⟨v, v, formTop⟩ count ⟨start, 0, []⟩ with
    | error c => rw [hw] at hst; cases hst
    | ok st1 =>
    rw [hw] at hst
    have hst1 : st = st1 := by
      simp only at hst
      split at hst
      · cases hst; rfl
      · split at hst; · cases hst
        cases hst; rfl
    subst hst1
    have hneed : needW D D.root ⟨v, v, formTop⟩ ≤ valueFuel D := by
      unfold needW; dsimp only; rw [if_neg (by decide)]; exact valueFuel_ge D D.root 0 (by omega)
    have hres := hWk D.root ⟨v, v, formTop⟩ count 0 D.fuel ⟨start, 0, []⟩ dd hr hneed
      (Or.inr ⟨hs, Or.inr rfl⟩) hdd hwd (by simp) (by omega)
    rw [hdat, hds, hw] at hres
    obtain ⟨_, h1, _, _, haft⟩ := hres
    cases h1
    unfold After at haft
    rw [if_neg (show ¬formTop = formPlace by decide)] at haft
    obtain ⟨img0, himg0, _, _⟩ := haft
    obtain ⟨ws, hws, hsr⟩ := S D.root ⟨v, v, formTop⟩ count 0 D.fuel ⟨start, 0, []⟩ dd hr hneed
      (Or.inr ⟨hs, Or.inr rfl⟩) hdd hwd (by simp) (by omega) (fun h => ((show ¬formTop = formPlace by decide) h).elim) val' p st
      (by rw [hdat]; exact hds) hw
    unfold SRes at hsr
    simp only [show ¬formTop = formPlace by decide, ↓reduceIte] at hsr
    obtain ⟨hg, hR⟩ := hsr img0 himg0
    obtain ⟨hb, hwr⟩ := topImage_var_facts hn hs (himg0 _ (by split <;> exact valueFuel_ge D D.root _ (by omega)))
      himg
    simp only [hs, if_true]
    intro k hk8 hk
    rw [hws, List.nil_append, hR (v + k)]
    unfold imgT
    rw [if_pos (by omega), show v + k - v = k by omega, cell_keepHeader, if_neg (by omega), hb]
    unfold cell
    cases hwk : W img0 k
    · rw [hg.2 k hwk]; rfl
    · rfl
  · rw [if_pos (by simpa using hs)] at hst
    split at hst; · cases hst
    rename_i hearly
    cases hw : decWalk D m (start + count) (valueFuel D) D.root ⟨v, v, formPlace⟩ count
        ⟨start, v + (nodeRec D D.root).memSize, []⟩ with
    | error c => rw [hw] at hst; cases hst
    | ok st1 =>
    rw [hw] at hst
    have hst1 : st = st1 := by
      simp only at hst
      split at hst; · cases hst
      cases hst; rfl
    subst hst1
    have hneed : needW D D.root ⟨v, v, formPlace⟩ ≤ valueFuel D := by
      unfold needW; dsimp only; rw [if_pos rfl]; exact valueFuel_ge D D.root 1 (by omega)
    have hres := hWk D.root ⟨v, v, formPlace⟩ count 0 D.fuel ⟨start, v + (nodeRec D D.root).memSize, []⟩ dd hr
      hneed (Or.inl rfl) hdd hwd (by simp) (by omega)
    rw [hdat, hds, hw] at hres
    obtain ⟨_, h1, _, _, haft⟩ := hres
    cases h1
    unfold After at haft
    rw [if_pos rfl, if_pos hs] at haft
    obtain ⟨_, img0, himg0, _⟩ := haft
    obtain ⟨ws, hws, hsr⟩ := S D.root ⟨v, v, formPlace⟩ count 0 D.fuel ⟨start, v + (nodeRec D D.root).memSize, []⟩
      dd hr hneed (Or.inl rfl) hdd hwd (by simp) (by omega) (fun _ h => absurd h hs) val' p st
      (by rw [hdat]; exact hds) hw
    unfold SRes at hsr
    rw [if_pos rfl, if_pos hs] at hsr
    obtain ⟨hg, hR⟩ := hsr img0 himg0
    have himg' : img = img0 := by
      have h2 : topImage D D.root val' = some img0 := by
        simp [topImage, hn, hs, himg0 _ (valueFuel_ge D D.root 2 (by omega))]
      rw [h2] at himg; exact (Option.some.inj himg).symm
    subst himg'
    simp only [hs, if_false]
    intro k _ _
    rw [hws, List.nil_append]
    exact getD_of ws v img hR hg k

end Ssz.Proofs.Reference.DecodeStores
