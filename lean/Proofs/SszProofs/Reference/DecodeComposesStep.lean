import SszProofs.Reference.DecodeComposesStepConv

/-!
`DecodeComposes`: one call of `ssz_decode_value` (`decStep`), by kind and slot form,
from the statement one level of calls down (`WalkOk F → WalkOk (F + 1)`).
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

theorem form_place {D : Descriptor} {i : Nat} {s : SlotRef} (h : FormOk D i s) (hs : (nodeRec D i).sszSize ≠ 0) :
    s.form = formPlace := by
  rcases h with h | ⟨h0, _⟩
  · exact h
  · exact absurd h0 hs

set_option maxHeartbeats 1600000 in
theorem step_ok (hp : pos0 ≤ e) (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector)
    (hW : WalkOk D m e pos0 F) : WalkOk D m e pos0 (F + 1) := by
  intro i s scope rel g st d hi hF hform hd hw hpos hrel
  show Res D e pos0 i s st (V010.deser d (dat m pos0 e) rel scope) (decStep D m (decWalk D m e F) e i s scope st)
  have hn : D.node? i = some (nodeRec D i) := by unfold Descriptor.node?; rw [if_pos hi]; rfl
  have hF' : 2 * (D.nodesCount - i) ≤ F + 1 := by unfold needW at hF; split at hF <;> omega
  have hd0 := hd
  have hv := hN i hi
  unfold decStep
  generalize hnr : nodeRec D i = n at hn hform
  simp only [hnr]
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  rw [desc_succ D g i n hn] at hd
  split at hd
  · -- uint
    rename_i hk; cases hd
    obtain ⟨hsz, hmem, _, hl, _⟩ := node_uint hv hn hk
    have hs : n.sszSize ≠ 0 := by omega
    have hpl := form_place hform (by rw [hnr]; exact hs)
    rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide)]
    exact leaf_uint hp hn hk hsz hmem hl s hpl scope rel st hpos hrel
  split at hd
  · -- boolean
    rename_i _ hk; cases hd
    obtain ⟨hsz, hmem, _⟩ := node_bool hv hn hk
    have hs : n.sszSize ≠ 0 := by omega
    have hpl := form_place hform (by rw [hnr]; exact hs)
    rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide)]
    exact leaf_bool hp hn hk hsz hmem s hpl scope rel st hpos hrel
  split at hd
  · -- byte vector
    rename_i _ _ hk; cases hd
    obtain ⟨hsz, hmem, _⟩ := node_byteVector hv hn hk
    have hl := wf_byteVector hw
    have hs : n.sszSize ≠ 0 := by omega
    have hpl := form_place hform (by rw [hnr]; exact hs)
    rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide)]
    exact leaf_byteVector hp hn hk hsz hmem hl s hpl scope rel st hpos hrel
  split at hd
  · -- byte list
    rename_i _ _ _ hk; cases hd
    have hs := (node_byteList hv hn hk).1
    have hk' : n.kind ≠ kindContainer := by rw [hk]; decide
    by_cases hpl : s.form = formPlace
    · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs]
      exact res_of_pres_place (by rw [hnr]; exact hs) (by rw [hnr]; exact hk') hpl _ _
        (part_byteList hp hn hk hs _ s.p s.b scope rel st hpos hrel)
    · rw [if_pos hpl, if_neg hk']
      exact res_of_pres_nested hn hs hk' (var_vf24 hN i n hn hs (Or.inl hk)) hpl _ _
        (part_byteList hp hn hk hs _ (s.p + 8) s.p scope rel _ (by simp [hpos]) hrel)
  split at hd
  · -- bit vector
    rename_i _ _ _ _ hk; cases hd
    obtain ⟨hsz, _⟩ := node_bitVector hv hn hk
    have hmem := node_bitVector_mem hv hn hk
    have hl := wf_bitVector hw
    have hs : n.sszSize ≠ 0 := by omega
    have hpl := form_place hform (by rw [hnr]; exact hs)
    rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide)]
    exact leaf_bitVector hp hn hk hsz hmem hl s hpl scope rel st hpos hrel
  split at hd
  · -- bit list
    rename_i _ _ _ _ _ hk; cases hd
    rw [DecodeProgressive.deser_bIte _ _ (fun hsp => (spine_len hv hn hsp).2 hk)]
    have hs := (node_bitList hv hn hk).1
    have hk' : n.kind ≠ kindContainer := by rw [hk]; decide
    by_cases hpl : s.form = formPlace
    · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs]
      exact res_of_pres_place (by rw [hnr]; exact hs) (by rw [hnr]; exact hk') hpl _ _
        (part_bitList hp hn hk hs _ s.p s.b scope rel st hpos hrel)
    · rw [if_pos hpl, if_neg hk']
      exact res_of_pres_nested hn hs hk' (var_vf24 hN i n hn hs (Or.inr (Or.inl hk))) hpl _ _
        (part_bitList hp hn hk hs _ (s.p + 8) s.p scope rel _ (by simp [hpos]) hrel)
  split at hd
  · -- vector
    rename_i _ _ _ _ _ _ hk
    simp only [Option.map_eq_some_iff] at hd
    obtain ⟨ed, hed, rfl⟩ := hd
    obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts D hN i n hn hk
    have hre := EncodeComposes.nodeRec_of hen
    have hk' : n.kind ≠ kindContainer := by rw [hk]; decide
    by_cases hes : en.sszSize = 0
    · have hs : n.sszSize = 0 := by rw [hsz, if_neg (by simpa using hes)]
      have hes' : (nodeRec D n.element).sszSize = 0 := by rw [hre]; exact hes
      by_cases hpl : s.form = formPlace
      · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs, decPart_elems _ i n (Or.inl hk)]
        exact res_of_pres_place (by rw [hnr]; exact hs) (by rw [hnr]; exact hk') hpl _ _
          (vector_var hW hN hn hk hF' g ed hed hw hes' s.p s.b scope rel st hpos hrel)
      · rw [if_pos hpl, if_neg hk', decPart_elems _ i n (Or.inl hk)]
        exact res_of_pres_nested hn hs hk' (var_vf24 hN i n hn hs (Or.inr (Or.inr (Or.inl hk)))) hpl _ _
          (vector_var hW hN hn hk hF' g ed hed hw hes' (s.p + 8) s.p scope rel _ (by simp [hpos]) hrel)
    · have hl := (wf_vector hw).1
      have hs : n.sszSize ≠ 0 := by rw [hsz, if_pos hes]; exact Nat.mul_ne_zero hl hes
      have hpl := form_place hform (by rw [hnr]; exact hs)
      rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg hk', if_pos hk]
      exact place_fixedVector hW hN hn hk hs hF' g ed hed hw s hpl scope rel st hpos hrel
  split at hd
  · -- list
    rename_i _ _ _ _ _ _ _ hk
    simp only [Option.map_eq_some_iff] at hd
    obtain ⟨ed, hed, rfl⟩ := hd
    rw [DecodeProgressive.deser_lIte _ _ _ (fun hsp => (spine_len hv hn hsp).1 hk)]
    have hw := wf_lIte_list hw
    have hs := node_list hv hn hk
    have hk' : n.kind ≠ kindContainer := by rw [hk]; decide
    have hvf := var_vf24 hN i n hn hs (Or.inr (Or.inr (Or.inr hk)))
    by_cases hes : (nodeRec D n.element).sszSize = 0
    · by_cases hpl : s.form = formPlace
      · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs, decPart_elems _ i n (Or.inr hk)]
        exact res_of_pres_place (by rw [hnr]; exact hs) (by rw [hnr]; exact hk') hpl _ _
          (list_var hW hN hn hk hF' g ed hed hw hes s.p s.b scope rel st hpos hrel)
      · rw [if_pos hpl, if_neg hk', decPart_elems _ i n (Or.inr hk)]
        exact res_of_pres_nested hn hs hk' hvf hpl _ _
          (list_var hW hN hn hk hF' g ed hed hw hes (s.p + 8) s.p scope rel _ (by simp [hpos]) hrel)
    · by_cases hpl : s.form = formPlace
      · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs, decPart_elems _ i n (Or.inr hk)]
        exact res_of_pres_place (by rw [hnr]; exact hs) (by rw [hnr]; exact hk') hpl _ _
          (list_fixed hW hN hn hk hF' g ed hed hw hes s.p s.b scope rel st hpos hrel)
      · rw [if_pos hpl, if_neg hk', decPart_elems _ i n (Or.inr hk)]
        exact res_of_pres_nested hn hs hk' hvf hpl _ _
          (list_fixed hW hN hn hk hF' g ed hed hw hes (s.p + 8) s.p scope rel _ (by simp [hpos]) hrel)
  split at hd
  · -- container
    rename_i _ _ _ _ _ _ _ _ hk
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
    obtain ⟨fs, hfs, ds, hds, rfl⟩ := hd
    have hwc := wf_cIte_container hw
    rw [DecodeProgressive.deser_cIte]
    by_cases hs : n.sszSize = 0
    · by_cases hpl : s.form = formPlace
      · -- in place: the value is nested at `cursor.next`, then its `PartRef`
        rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs, decPart_container _ i n hk]
        have hc := hW i ⟨st.next, st.next, formNested⟩ scope rel (g + 1) st _ hi
          (by unfold needW at hF ⊢; dsimp only; rw [if_neg (show ¬formNested = formPlace by decide)]
              rw [if_pos hpl] at hF; omega)
          (Or.inr ⟨by rw [hnr]; exact hs, Or.inl rfl⟩) hd0 hw hpos hrel
        rw [DecodeProgressive.deser_cIte] at hc
        cases hr : V010.deser (.container (fieldNames n.length) ds) (dat m pos0 e) rel scope with
        | error c => rw [hr] at hc; simp only [Res] at hc; rw [hc]; rfl
        | ok vp =>
          obtain ⟨v, rel'⟩ := vp
          rw [hr] at hc
          obtain ⟨st1, h1, hp1, hl1, haft⟩ := hc
          unfold After at haft
          rw [if_neg (show ¬formNested = formPlace by decide)] at haft
          obtain ⟨img, himg, hnx, h8⟩ := haft
          rw [h1]
          refine ⟨_, rfl, by simp [DState.store, hp1], hl1, ?_⟩
          unfold After
          rw [hnr, if_pos hpl, if_neg (by simpa using hs)]
          refine ⟨(img, 1), ?_, ?_, fun _ => ⟨?_, rfl, h8⟩⟩
          · exact imgP_of_imgV i n hn hk hs v img himg
          · simp only [DState.store]; rw [hnx, roundUp8_of_mod _ h8]
          · exact himg
      · rw [if_pos hpl, if_pos hk]
        exact res_of_cres_nested hn hs hpl _ _
          (fields_case hN hE hW hn hk hF' g fs hfs _ ds hds hwc s.p scope rel _ (by simp [hpos]) hrel)
    · have hpl := form_place hform (by rw [hnr]; exact hs)
      rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_pos hk]
      exact res_of_cres_fixed hn hs hpl _ _
        (fields_case hN hE hW hn hk hF' g fs hfs _ ds hds hwc s.p scope rel st hpos hrel)
  · cases hd

/-- The statement at every walk fuel. -/
theorem walkOk_all (hp : pos0 ≤ e) (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) :
    ∀ F, WalkOk D m e pos0 F
  | 0 => walkOk_zero D m e pos0
  | F + 1 => step_ok hp hN hE (walkOk_all hp hN hE F)

end Ssz.Proofs.Reference.DecodeComposes
