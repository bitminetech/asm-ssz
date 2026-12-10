import SszProofs.Reference.DecodeStoresStepConv

/-!
The stores induction: one call of `ssz_decode_value` (`decStep`), by kind and slot
form, from the statement one level of calls down (`SOk F → SOk (F + 1)`), and the
statement at every fuel (`sOk_all`).
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

/-- A part in a nested or top value: the inner call's stores and v0.1.0's part. -/
theorem part_nested_case {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hs : n.sszSize = 0)
    (hk : n.kind ≠ kindContainer) (hvf : n.valueFixed = 24) {s : SlotRef} {st st' : DState} {v : Value}
    {rel' : Nat} (hform : s.form = formNested ∨ s.form = formTop) (w : Except Nat DState)
    (hstore : ∀ st1, w = .ok st1 → ∃ ws, st1.writes = st.writes ++ ws ∧ PStores D i (s.p + 8) s.p (s.p + 24) v ws)
    (hpres : PRes D e pos0 i { st with next := s.p + 24 } (.ok (v, rel')) w) (hfin : decFinish s w = .ok st') :
    ∃ ws', st'.writes = st.writes ++ ws' ∧ SRes D i s st.next v ws' := by
  obtain ⟨st1, hw1, _, _, pc, hpc, hnx⟩ := hpres
  subst hw1
  exact sres_part_nested hn hs hk hvf hform (hstore st1 rfl) hpc hnx hfin

theorem form_nt {D : Descriptor} {i : Nat} {s : SlotRef} (h : FormOk D i s) (hpl : ¬s.form = formPlace) :
    s.form = formNested ∨ s.form = formTop := by
  rcases h with h | ⟨_, h⟩
  · exact absurd h hpl
  · exact h

set_option maxHeartbeats 1600000 in
theorem sOk_step (hp : pos0 ≤ e) (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector)
    (hS : SOk D m e pos0 F) : SOk D m e pos0 (F + 1) := by
  intro i s scope rel g st d hi hF hform hd hw hpos hrel hpart v rel' st' hv hwk
  have hW := walkOk_all (m := m) hp hN hE F
  have hn : D.node? i = some (nodeRec D i) := by unfold Descriptor.node?; rw [if_pos hi]; rfl
  have hF' : 2 * (D.nodesCount - i) ≤ F + 1 := by unfold needW at hF; split at hF <;> omega
  have hd0 := hd
  have hvn := hN i hi
  change decStep D m (decWalk D m e F) e i s scope st = .ok st' at hwk
  unfold decStep at hwk
  generalize hnr : nodeRec D i = n at hn hform hpart
  simp only [hnr] at hwk
  have hpos0 : ({ st with next := s.p + n.valueFixed } : DState).pos = pos0 + rel := hpos
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  rw [desc_succ D g i n hn] at hd
  split at hd
  · -- uint
    rename_i hk; cases hd
    obtain ⟨hsz, hmem, _, hl, _⟩ := node_uint hvn hn hk
    have hs : n.sszSize ≠ 0 := by omega
    have hpl := form_place hform (by rw [hnr]; exact hs)
    rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide)] at hwk
    exact stores_uint hn hk hsz hl hpl hpos hv hwk
  split at hd
  · -- boolean
    rename_i _ hk; cases hd
    obtain ⟨hsz, hmem, _⟩ := node_bool hvn hn hk
    have hs : n.sszSize ≠ 0 := by omega
    have hpl := form_place hform (by rw [hnr]; exact hs)
    rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide)] at hwk
    exact stores_bool hn hk hsz hpl hpos hrel hv hwk
  split at hd
  · -- byte vector
    rename_i _ _ hk; cases hd
    obtain ⟨hsz, hmem, _⟩ := node_byteVector hvn hn hk
    have hl := wf_byteVector hw
    have hs : n.sszSize ≠ 0 := by omega
    have hpl := form_place hform (by rw [hnr]; exact hs)
    rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide)] at hwk
    exact stores_byteVector hn hk hsz hl hpl hpos hv hwk
  split at hd
  · -- byte list
    rename_i _ _ _ hk; cases hd
    have hs := (node_byteList hvn hn hk).1
    have hk' : n.kind ≠ kindContainer := by rw [hk]; decide
    by_cases hpl : s.form = formPlace
    · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs] at hwk
      exact sres_part_place (by rw [hnr]; exact hs) hpl (stores_byteList hn hk hs _ hpos hv hwk)
    · rw [if_pos hpl, if_neg hk'] at hwk
      have hvf := var_vf24 hN i n hn hs (Or.inl hk)
      rw [hvf] at hwk hpos0
      have hpr := part_byteList (m := m) hp hn hk hs (decWalk D m e F) (s.p + 8) s.p scope rel _ hpos0 hrel
      rw [hv] at hpr
      exact part_nested_case hn hs hk' hvf (form_nt hform hpl) _
        (fun st1 h1 => stores_byteList hn hk hs _ hpos0 hv h1) hpr hwk
  split at hd
  · -- bit vector
    rename_i _ _ _ _ hk; cases hd
    obtain ⟨hsz, _⟩ := node_bitVector hvn hn hk
    have hl := wf_bitVector hw
    have hs : n.sszSize ≠ 0 := by omega
    have hpl := form_place hform (by rw [hnr]; exact hs)
    rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide)] at hwk
    exact stores_bitVector hn hk hsz hl hpl hpos hv hwk
  split at hd
  · -- bit list
    rename_i _ _ _ _ _ hk; cases hd
    rw [DecodeProgressive.deser_bIte _ _ (fun hsp => (spine_len hvn hn hsp).2 hk)] at hv
    have hs := (node_bitList hvn hn hk).1
    have hk' : n.kind ≠ kindContainer := by rw [hk]; decide
    by_cases hpl : s.form = formPlace
    · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs] at hwk
      exact sres_part_place (by rw [hnr]; exact hs) hpl (stores_bitList hn hk hs _ hpos hv hwk)
    · rw [if_pos hpl, if_neg hk'] at hwk
      have hvf := var_vf24 hN i n hn hs (Or.inr (Or.inl hk))
      rw [hvf] at hwk hpos0
      have hpr := part_bitList (m := m) hp hn hk hs (decWalk D m e F) (s.p + 8) s.p scope rel _ hpos0 hrel
      rw [hv] at hpr
      exact part_nested_case hn hs hk' hvf (form_nt hform hpl) _
        (fun st1 h1 => stores_bitList hn hk hs _ hpos0 hv h1) hpr hwk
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
      · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs, decPart_elems _ i n (Or.inl hk)] at hwk
        exact sres_part_place (by rw [hnr]; exact hs) hpl
          (stores_vectorVar hW hS hN hn hk hF' g ed hed hw hes' hpos hv hwk)
      · rw [if_pos hpl, if_neg hk', decPart_elems _ i n (Or.inl hk)] at hwk
        have hvf := var_vf24 hN i n hn hs (Or.inr (Or.inr (Or.inl hk)))
        rw [hvf] at hwk hpos0
        have hpr := vector_var hW hN hn hk hF' g ed hed hw hes' (s.p + 8) s.p scope rel _ hpos0 hrel
        rw [hv] at hpr
        exact part_nested_case hn hs hk' hvf (form_nt hform hpl) _
          (fun st1 h1 => stores_vectorVar hW hS hN hn hk hF' g ed hed hw hes' hpos0 hv h1) hpr hwk
    · have hl := (wf_vector hw).1
      have hs : n.sszSize ≠ 0 := by rw [hsz, if_pos hes]; exact Nat.mul_ne_zero hl hes
      have hpl := form_place hform (by rw [hnr]; exact hs)
      rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_neg hk', if_pos hk] at hwk
      obtain ⟨ws, hws, hR⟩ := stores_fixedVector hW hS hN hn hk hs hF' g ed hed hw hpos hrel hv hwk
      refine ⟨ws, hws, ?_⟩
      unfold SRes
      rw [if_pos hpl, if_pos (by rw [hnr]; exact hs)]
      exact hR
  split at hd
  · -- list
    rename_i _ _ _ _ _ _ _ hk
    simp only [Option.map_eq_some_iff] at hd
    obtain ⟨ed, hed, rfl⟩ := hd
    rw [DecodeProgressive.deser_lIte _ _ _ (fun hsp => (spine_len hvn hn hsp).1 hk)] at hv
    have hw := wf_lIte_list hw
    have hs := node_list hvn hn hk
    have hk' : n.kind ≠ kindContainer := by rw [hk]; decide
    have hvf := var_vf24 hN i n hn hs (Or.inr (Or.inr (Or.inr hk)))
    by_cases hes : (nodeRec D n.element).sszSize = 0
    · by_cases hpl : s.form = formPlace
      · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs, decPart_elems _ i n (Or.inr hk)] at hwk
        exact sres_part_place (by rw [hnr]; exact hs) hpl
          (stores_listVar hW hS hN hn hk hF' g ed hed hw hes hpos hv hwk)
      · rw [if_pos hpl, if_neg hk', decPart_elems _ i n (Or.inr hk)] at hwk
        rw [hvf] at hwk hpos0
        have hpr := list_var hW hN hn hk hF' g ed hed hw hes (s.p + 8) s.p scope rel _ hpos0 hrel
        rw [hv] at hpr
        exact part_nested_case hn hs hk' hvf (form_nt hform hpl) _
          (fun st1 h1 => stores_listVar hW hS hN hn hk hF' g ed hed hw hes hpos0 hv h1) hpr hwk
    · by_cases hpl : s.form = formPlace
      · rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs, decPart_elems _ i n (Or.inr hk)] at hwk
        exact sres_part_place (by rw [hnr]; exact hs) hpl
          (stores_listFixed hW hS hN hn hk hF' g ed hed hw hes hpos hrel hv hwk)
      · rw [if_pos hpl, if_neg hk', decPart_elems _ i n (Or.inr hk)] at hwk
        rw [hvf] at hwk hpos0
        have hpr := list_fixed hW hN hn hk hF' g ed hed hw hes (s.p + 8) s.p scope rel _ hpos0 hrel
        rw [hv] at hpr
        exact part_nested_case hn hs hk' hvf (form_nt hform hpl) _
          (fun st1 h1 => stores_listFixed hW hS hN hn hk hF' g ed hed hw hes hpos0 hrel hv h1) hpr hwk
  split at hd
  · -- container
    rename_i _ _ _ _ _ _ _ _ hk
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
    obtain ⟨fs, hfs, ds, hds, rfl⟩ := hd
    have hwc := wf_cIte_container hw
    have hv' := hv
    rw [DecodeProgressive.deser_cIte] at hv'
    by_cases hs : n.sszSize = 0
    · by_cases hpl : s.form = formPlace
      · -- in place: the value nested at `cursor.next`, then its `PartRef`
        rw [finish_place s hpl, if_neg (fun h => h hpl), if_pos hs, decPart_container _ i n hk] at hwk
        have hneed : needW D i ⟨st.next, st.next, formNested⟩ ≤ F := by
          unfold needW at hF ⊢; dsimp only; rw [if_neg (show ¬formNested = formPlace by decide)]
          rw [if_pos hpl] at hF; omega
        have hc := hW i ⟨st.next, st.next, formNested⟩ scope rel (g + 1) st _ hi hneed
          (Or.inr ⟨by rw [hnr]; exact hs, Or.inl rfl⟩) hd0 hw hpos hrel
        rw [hv] at hc
        obtain ⟨st1, h1, _, _, haft⟩ := hc
        unfold After at haft
        rw [if_neg (show ¬formNested = formPlace by decide)] at haft
        obtain ⟨img0, himg0, _, _⟩ := haft
        rw [h1] at hwk
        simp only [Except.ok.injEq] at hwk
        subst hwk
        obtain ⟨ws1, hws1, hsr1⟩ := hS i ⟨st.next, st.next, formNested⟩ scope rel (g + 1) st _ hi hneed
          (Or.inr ⟨by rw [hnr]; exact hs, Or.inl rfl⟩) hd0 hw hpos hrel
          (fun h => ((show ¬formNested = formPlace by decide) h).elim) v rel' st1 hv h1
        exact sres_cont_place hn hk hs hpl (hpart hpl hs) img0 himg0 hws1 hsr1
      · rw [if_pos hpl, if_pos hk] at hwk
        cases hdf : decFields D m (decWalk D m e F) n s.p scope e { st with next := s.p + n.valueFixed } with
        | error c => rw [hdf, finish_error] at hwk; cases hwk
        | ok st1 =>
          rw [hdf] at hwk
          obtain ⟨ws, hws, _, hvar⟩ := stores_container hN hE hW hS hn hk hF' g fs hfs _ ds hds hwc hpos0 hrel
            (fun _ => rfl) hv' hdf
          obtain ⟨body, hg, h8, hsz, _, hvan, himg, hR⟩ := hvar hs
          exact wrap_nested ws body hg h8 hsz hvan hR himg (form_nt hform hpl) hwk hws
    · have hpl := form_place hform (by rw [hnr]; exact hs)
      rw [finish_place s hpl, if_neg (fun h => h hpl), if_neg hs, if_pos hk] at hwk
      obtain ⟨ws, hws, hfix, _⟩ := stores_container hN hE hW hS hn hk hF' g fs hfs _ ds hds hwc hpos hrel
        (fun h => absurd h hs) hv' hwk
      refine ⟨ws, hws, ?_⟩
      unfold SRes
      rw [if_pos hpl, if_pos (by rw [hnr]; exact hs)]
      exact hfix hs
  · cases hd

/-- The stores statement at every walk fuel. -/
theorem sOk_all (hp : pos0 ≤ e) (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) :
    ∀ F, SOk D m e pos0 F
  | 0 => sOk_zero D m e pos0
  | F + 1 => sOk_step hp hN hE (sOk_all hp hN hE F)

end Ssz.Proofs.Reference.DecodeStores
