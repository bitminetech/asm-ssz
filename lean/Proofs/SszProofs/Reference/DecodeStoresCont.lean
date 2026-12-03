import SszProofs.Reference.DecodeStoresContImgEq

/-!
Stores of label 40, a container at `v` (`decFields`): for a fixed-size container they
realize its in-place image; for a variable-size one they realize its body (the image
without its size header), and the body has nothing below the first field.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

/-- The stores of a container at `v`. -/
def CSt (D : Descriptor) (i : Nat) (n : TypeNode) (v : Nat) (val : Value) (st' : DState)
    (ws : List (Nat × ByteArray)) : Prop :=
  (n.sszSize ≠ 0 → ∀ img, ImgF D i val img → Good img ∧ Realizes ws (imgT v img)) ∧
  (n.sszSize = 0 → ∃ body, Good body ∧ 8 ≤ body.size ∧ body.size = st'.next - v ∧ v ≤ st'.next ∧ Vanish (imgT v body) v (v + 8) ∧
    (∀ img, ImgV D i val img → img = body.place 0 (u64Bytes body.size)) ∧ Realizes ws (imgT v body))

theorem stores_container (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hW : WalkOk D m e pos0 F)
    (hS : SOk D m e pos0 F) {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (names : List String) (ds : List Desc) (hds : fs.mapM (fun f => D.desc g f.node) = some ds)
    (hw : (Desc.container names ds).wellFormed = .ok ()) {v scope rel : Nat} {st st' : DState} {val : Value}
    {rel' : Nat} (hpos : st.pos = pos0 + rel) (hrel : rel ≤ e - pos0)
    (hnext : n.sszSize = 0 → st.next = v + n.valueFixed)
    (hv : V010.deser (.container names ds) (dat m pos0 e) rel scope = .ok (val, rel'))
    (hwk : decFields D m (decWalk D m e F) n v scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ CSt D i n v val st' ws := by
  obtain ⟨fs', hfs', hne, hrec, hfixed, hvar⟩ := EncodeComposes.container_facts D hN i n hn hk
  rw [hfs] at hfs'; cases hfs'
  have hfr : fieldRecs D n = fs := EncodeComposes.fieldRecs_eq D n fs hfs
  have hdw := wf_container hw
  obtain ⟨hl, hget⟩ := option_mapM_spec _ _ ds hds
  have hmem : ∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount ∧
      fieldVariable f = decide ((nodeRec D f.node).sszSize = 0) := by
    intro f hf
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨c, hc, hic, hvc, _⟩ := hrec k hk'
    exact ⟨hic, MerkleReaders.node_lt hc, by rw [EncodeComposes.nodeRec_of hc]; exact hvc⟩
  have hok := fieldOk_all (D := D) i g fs ds hds hdw hmem
  have hplace : ∀ f ∈ fs, FieldPlace D i (if n.sszSize ≠ 0 then n.memSize else n.valueFixed) f := by
    intro f hf
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨c, hc, hic, _, _⟩ := hrec k hk'
    obtain ⟨b1, b2, _⟩ := ChildBuild.container_field D hN i n hn hk fs hfs k hk' c hc
    refine ⟨c, hc, ?_, hic, fun h0 => ?_⟩
    · split
      · rename_i h; exact b1 h
      · rename_i h; exact b2 (by simpa using h)
    · have hd := hget k hk' (by omega)
      exact (ChildBuild.var_node D hN hE _ c hc h0
        (var_kinds hN g _ _ hd (hdw _ (List.getElem_mem (by omega))) c hc h0)).1
  obtain ⟨hlay1, hlay2⟩ := fields_layout D hN i n hn hk fs hfs
  have hG : ∀ f ∈ fs, 2 * (D.nodesCount - f.node) + 2 ≤ 2 * (D.nodesCount - i) := by
    intro f hf; have := hmem f hf; omega
  rw [V010.deser] at hv
  unfold decFields at hwk
  rw [hfr] at hwk
  dsimp only at hwk
  have hfpA := fixed_pass hN hW i g hF v fs ds hok rel st hpos hrel
  cases hrf : V010.readFields ds (dat m pos0 e) rel with
  | error c => rw [hrf] at hv; cases hv
  | ok r =>
    obtain ⟨slots, offsets, nr, q⟩ := r
    rw [hrf] at hv hfpA
    simp only at hv
    obtain ⟨st1, h1, hp1, hq, hn1, hqr, hnr, hoff, hsl⟩ := hfpA
    rw [h1] at hwk
    simp only at hwk
    obtain ⟨ws1, hws1, hslG, hreal1⟩ := fixpass_stores hN hW hS i g hF v fs ds hok rel st st1 slots offsets nr q
      hpos hrel hrf h1
    have hread : st1.pos - st.pos = nr := by omega
    rw [hread] at hwk
    have hoff' : offsets = (fs.filter fieldVariable).map (fun f => u32At m (st.pos + f.sszOffset)) := by
      rw [hoff, ← hpos]
      have := varOffs_eq (D := D) (m := m) st.pos fs 0 (fun k hk' => by
        obtain ⟨c, _, _, _, hso⟩ := hrec k hk'; rw [hso]; omega)
      simpa using this
    cases hfl : fs.filter fieldVariable with
    | nil =>
      rw [hfl] at hoff'
      simp only [hfl] at hwk
      subst hoff'
      have hall : ∀ f ∈ fs, fieldVariable f = false := by
        intro f hf
        cases hv' : fieldVariable f with
        | false => rfl
        | true =>
          have : f ∈ fs.filter fieldVariable := List.mem_filter.mpr ⟨hf, hv'⟩
          rw [hfl] at this; cases this
      have hall' : ∀ k (hk' : k < fs.length), (nodeRec D fs[k].node).sszSize ≠ 0 := by
        intro k hk'
        have := (hmem _ (List.getElem_mem hk')).2.2
        rw [hall _ (List.getElem_mem hk')] at this
        simpa using this.symm
      have hs : n.sszSize ≠ 0 := by
        rw [hfixed hall']
        exact sum_pos_of D fs hne (fun f hf => by
          obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf; exact hall' k hk')
      simp only [List.map_nil, List.isEmpty_nil, if_true] at hv
      by_cases hsc : scope ≠ nr
      · rw [if_pos hsc] at hv; cases hv
      rw [if_neg hsc] at hv hwk
      simp only [Except.ok.injEq, Prod.mk.injEq] at hv hwk
      obtain ⟨rfl, _⟩ := hv
      subst hwk
      refine ⟨ws1, hws1, fun _ img himg => ?_, fun h => absurd h hs⟩
      have hplace' : ∀ f ∈ fs, FieldPlace D i n.memSize f := fun f hf => by
        have := hplace f hf; rw [if_pos hs] at this; exact this
      obtain ⟨imgs, himgs, _⟩ := fixed_imgs i n.memSize fs slots hsl hall hplace'
      have hI := imgF_cont_eq i n hn hk hs fs hfs slots imgs himgs
      rw [← imgF_uniq hI himg]
      have hfold := fix_fold (D := D) v n.memSize (2 * (D.nodesCount - i)) fs slots imgs (Image.zeros n.memSize)
        noneM 0 hslG hall (fun f hf => by
          obtain ⟨c, hc, hoff2, _, _⟩ := hplace' f hf; rw [EncodeComposes.nodeRec_of hc]; exact hoff2)
        hG (seq_of fs 0 hlay1 (fun _ => Nat.zero_le _)) (himgs _ (Nat.le_refl _)) (good_zeros _)
        (DecodeComposes.zeros_size _) (fun p => imgT_zeros _ _ p) (fun p _ _ => rfl)
      refine ⟨hfold.1, realizes_congr (hreal1 noneM [] realizes_nil) (fun p => ?_)⟩
      rw [hfold.2 p]
    | cons f0 rest =>
      rw [hfl] at hoff'
      simp only [hfl] at hwk
      subst hoff'
      have hs : n.sszSize = 0 := by
        have hf0 : f0 ∈ fs.filter fieldVariable := by rw [hfl]; exact List.mem_cons_self ..
        obtain ⟨hf0m, hf0v⟩ := List.mem_filter.mp hf0
        obtain ⟨k, hk', hkeq⟩ := List.mem_iff_getElem.mp hf0m
        apply hvar
        refine ⟨k, hk', ?_⟩
        have := (hmem _ (List.getElem_mem hk')).2.2
        rw [hkeq, hf0v] at this
        rw [hkeq]; simpa using this.symm
      have hnx := hnext hs
      simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, if_false, List.headD_cons] at hv
      by_cases hfo : u32At m (st.pos + f0.sszOffset) ≠ nr
      · rw [if_pos hfo] at hv; cases hv
      rw [if_neg hfo] at hv hwk
      have hsp := spans_fields (m := m) st.pos scope (f0 :: rest)
      simp only [List.map_cons] at hsp
      rw [hsp] at hv
      cases hcs : checkSpans (varSpans m st.pos scope (f0 :: rest)) with
      | error c => rw [hcs] at hwk; cases hwk
      | ok u =>
        rw [hcs] at hv hwk
        simp only [Except.map] at hv hwk
        rw [readBodies_eq _ slots ds q _ (by rw [← all2_length hsl, ← all2_length hok])] at hv
        have hpk := pick_fieldOk (D := D) i g fs ds slots hok hsl
        rw [hfl] at hpk
        have hvall : ∀ f ∈ f0 :: rest, fieldVariable f = true := by
          intro f hf; rw [← hfl] at hf; exact (List.mem_filter.mp hf).2
        have hbl := bodies_loop hW i g hF v (varSpans m st.pos scope (f0 :: rest)) (pickVar slots ds)
          (all2_varSpans m st.pos scope i g _ _ hpk hvall) q st1 hp1 hq
        cases hrb : DecodeComposes.readVar (dat m pos0 e) (pickVar slots ds) q
            ((varSpans m st.pos scope (f0 :: rest)).map (fun x => x.2.2 - x.2.1)) with
        | error c => rw [hrb] at hv; cases hv
        | ok r =>
          obtain ⟨bodies, q'⟩ := r
          rw [hrb] at hv hbl
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, _⟩ := hv
          rw [hwk] at hbl
          obtain ⟨_, h2, _, _, _, _, hnxb, hallb⟩ := hbl
          cases h2
          have hplace' : ∀ f ∈ fs, FieldPlace D i n.valueFixed f := fun f hf => by
            have := hplace f hf; rw [if_neg (by simpa using hs)] at this; exact this
          have h16 : ∀ x ∈ varSpans m st.pos scope (f0 :: rest), x.1.memOffset + 16 ≤ n.valueFixed := by
            intro x hx
            have hx1 : x.1 ∈ fs.filter fieldVariable := by
              rw [hfl, ← varSpans_fst m st.pos scope (f0 :: rest)]; exact List.mem_map_of_mem hx
            obtain ⟨hxm, hxv⟩ := List.mem_filter.mp hx1
            obtain ⟨c, hc, hoff2, _, hc16⟩ := hplace' x.1 hxm
            have hc0 : c.sszSize = 0 := by
              have := (hmem _ hxm).2.2; rw [hxv, EncodeComposes.nodeRec_of hc] at this; simpa using this.symm
            rw [← hc16 hc0]; exact hoff2
          obtain ⟨ws2, hws2, hbG, hreal2⟩ := bodies_stores hW hS i g hF v n.valueFixed
            (varSpans m st.pos scope (f0 :: rest)) (pickVar slots ds)
            (all2_varSpans m st.pos scope i g _ _ hpk hvall) h16 q st1 st' bodies q' hp1 hq
            (by rw [hn1, hnx]; exact Nat.le_refl _) hrb hwk
          rw [varSpans_fst, ← hfl] at hbG hreal2
          obtain ⟨vf8, vfge⟩ := varContainer_vf hN i n hn hk hs
          -- the image fold
          have hb := all2_of_spans m st.pos scope (fun f b => ∃ pc, ImgP D f.node b pc) _ _ hallb
          rw [← hfl] at hb
          obtain ⟨body, hbody, hbsz⟩ := var_fold i n.valueFixed fs slots bodies (Image.zeros n.valueFixed)
            hplace' hsl hb (fun f hf => (hmem f hf).2.2) (by rw [DecodeComposes.zeros_size]; exact vf8)
            (by rw [DecodeComposes.zeros_size]; exact Nat.le_refl _)
          rw [DecodeComposes.zeros_size] at hbsz
          have hI := imgV_cont_eq i n hn hk hs fs hfs _ body hbody
          have h8 : ∀ k (hk1 : k < fs.length), 8 ≤ fs[k].memOffset := hlay2 hs
          have h8' : ∀ f ∈ fs, 8 ≤ f.memOffset := fun f hf => by
            obtain ⟨k, hk1, rfl⟩ := List.mem_iff_getElem.mp hf; exact h8 k hk1
          have hmap := var_fold_map (D := D) v n.valueFixed (2 * (D.nodesCount - i)) i fs slots bodies
            (Image.zeros n.valueFixed) body noneM noneM 8 hslG hbG hplace' (fun f hf => (hmem f hf).2.2) hG
            (seq_of fs 8 hlay1 (fun h => h8 0 h)) (good_zeros _) (by rw [DecodeComposes.zeros_size]; exact vf8)
            (by rw [DecodeComposes.zeros_size]; exact Nat.le_refl _)
            (fun p => by rw [imgT_zeros]; rfl) (fun p _ _ => rfl) (fun p _ _ => rfl) (hbody _ (Nat.le_refl _))
          rw [DecodeComposes.zeros_size] at hmap
          have hst'n : st'.next = v + n.valueFixed + bodiesNext D (fs.filter fieldVariable) bodies := by
            rw [hnxb, varSpans_fst, hn1, hnx, ← hfl]
          refine ⟨ws1 ++ ws2, by rw [hws2, hws1, List.append_assoc], fun h => absurd hs h, fun _ => ?_⟩
          refine ⟨body, hmap.1, by rw [hbsz]; omega, by rw [hbsz, hst'n]; omega, by rw [hst'n]; omega, ?_, fun img himg => ?_, ?_⟩
          · intro p hp1' hp2'
            rw [hmap.2 p]
            unfold orM
            rw [varMacc_before v _ bodies noneM _ p (fun f hf => h8' f (List.mem_filter.mp hf).1)
              (by omega) hp2', fixMacc_before v fs slots noneM p h8' hp2']
            rfl
          · exact (imgV_uniq hI himg).symm
          · have := hreal2 _ _ (hreal1 noneM [] realizes_nil)
            rw [List.nil_append, hn1, hnx, varMacc_shift] at this
            exact realizes_congr this (fun p => (hmap.2 p).symm)

end Ssz.Proofs.Reference.DecodeStores
