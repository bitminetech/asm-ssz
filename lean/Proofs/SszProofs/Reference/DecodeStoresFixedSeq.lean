import SszProofs.Reference.DecodeStoresBits
import SszProofs.Reference.DecodeStoresImage

/-!
Stores of entries in place (`decFixedEntries`, labels 20 and 50 with a fixed-size
element): entry `k` at `a + k × stride` realizes its in-place image, so the loop
realizes the concatenation of the images at `a`.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

theorem fixed_stores (hW : WalkOk D m e pos0 F) (hS : SOk D m e pos0 F) (j : Nat) (hj : j < D.nodesCount)
    (hF : 2 * (D.nodesCount - j) + 1 ≤ F) (g : Nat) (ed : Desc) (hd : D.desc g j = some ed)
    (hw : ed.wellFormed = .ok ()) (hsz : (nodeRec D j).sszSize ≠ 0) (stride b : Nat)
    (hstride : (nodeRec D j).memSize = stride) :
    ∀ (count a rel : Nat) (st st' : DState) (vs : List Value) (q : Nat), st.pos = pos0 + rel → rel ≤ e - pos0 →
      V010.readElems ed (dat m pos0 e) rel (List.replicate count (nodeRec D j).sszSize) = .ok (vs, q) →
      decFixedEntries (decWalk D m e F) j count a stride b (nodeRec D j).sszSize st = .ok st' →
      ∃ ws, st'.writes = st.writes ++ ws ∧ st'.next = st.next ∧
        ∀ imgs, All2 (ImgF D j) vs imgs → Good (Image.concat imgs) ∧ Realizes ws (imgT a (Image.concat imgs))
  | 0, a, rel, st, st', vs, q, hpos, hrel, hr, hw' => by
    rw [List.replicate_zero, V010.readElems] at hr
    rw [fixedEntries_zero] at hw'
    cases hr; cases hw'
    refine ⟨[], by simp, rfl, fun imgs h => ?_⟩
    cases h
    exact ⟨good_zeros 0, realizes_congr realizes_nil (fun p => (imgT_zeros a 0 p).symm)⟩
  | count + 1, a, rel, st, st', vs, q, hpos, hrel, hr, hw' => by
    rw [List.replicate_succ, V010.readElems] at hr
    rw [fixedEntries_cons] at hw'
    have hc := hW j ⟨a, b, formPlace⟩ (nodeRec D j).sszSize rel g st ed hj
      (by unfold needW; simp only [if_true]; omega) (Or.inl rfl) hd hw hpos hrel
    cases hd1 : V010.deser ed (dat m pos0 e) rel (nodeRec D j).sszSize with
    | error c => rw [hd1] at hr; cases hr
    | ok vp =>
      obtain ⟨x, p⟩ := vp
      rw [hd1] at hr hc
      simp only at hr
      obtain ⟨st1, h1, hp1, hpl, haft⟩ := hc
      rw [h1] at hw'
      simp only at hw'
      unfold After at haft
      rw [if_pos rfl, if_pos hsz] at haft
      obtain ⟨hn1, img0, himg0, hsize0⟩ := haft
      obtain ⟨ws1, hws1, hsr1⟩ := hS j ⟨a, b, formPlace⟩ _ rel g st ed hj
        (by unfold needW; simp only [if_true]; omega) (Or.inl rfl) hd hw hpos hrel
        (fun _ h => absurd h hsz) x p st1 hd1 h1
      cases hr2 : V010.readElems ed (dat m pos0 e) p (List.replicate count (nodeRec D j).sszSize) with
      | error c => rw [hr2] at hr; cases hr
      | ok vq =>
        obtain ⟨vs', q'⟩ := vq
        rw [hr2] at hr
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨ws2, hws2, hnx2, hsr2⟩ :=
          fixed_stores hW hS j hj hF g ed hd hw hsz stride b hstride count (a + stride) p st1 st' vs' q' hp1 hpl hr2 hw'
        refine ⟨ws1 ++ ws2, by rw [hws2, hws1, List.append_assoc], by rw [hnx2, hn1], fun imgs h => ?_⟩
        cases h with
        | cons hx hrest =>
          rename_i img imgs'
          unfold SRes at hsr1
          rw [if_pos rfl, if_pos hsz] at hsr1
          obtain ⟨g1, r1⟩ := hsr1 img hx
          obtain ⟨g2, r2⟩ := hsr2 imgs' hrest
          have hsz1 : img.size = stride := by rw [← imgF_uniq himg0 hx, hsize0, hstride]
          rw [concat_cons]
          refine ⟨good_append _ _ g1 g2, realizes_congr (realizes_append r1 r2) (fun p => ?_)⟩
          rw [imgT_append _ _ g1.1, hsz1]

end Ssz.Proofs.Reference.DecodeStores
