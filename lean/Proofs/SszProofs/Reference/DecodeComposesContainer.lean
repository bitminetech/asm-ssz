import SszProofs.Reference.DecodeComposesContFacts

/-!
`DecodeComposes`, label 40: a container (`decFields`) against v0.1.0 `container.py`
`deserialize`: the fixed part (pass 1), then SCOPE with no variable field, else
FIRST_OFFSET, the span checks (OFFSET_UNORDERED, OFFSET_PAST_SCOPE) and the bodies.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

/-- The walk's result of a container against the v0.1.0 result. -/
def CRes (D : Descriptor) (e pos0 i : Nat) (n : TypeNode) (st : DState) :
    Except Nat (Value × Nat) → Except Nat DState → Prop
  | .error c, w => w = .error c
  | .ok (val, rel'), w => ∃ st', w = .ok st' ∧ st'.pos = pos0 + rel' ∧ rel' ≤ e - pos0 ∧
      (n.sszSize ≠ 0 → st'.next = st.next ∧ ∃ img, ImgF D i val img ∧ img.size = n.memSize) ∧
      (n.sszSize = 0 → ∃ img, ImgV D i val img ∧ img.size % 8 = 0 ∧ st'.next + n.valueFixed = st.next + img.size)

theorem fields_case (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hW : WalkOk D m e pos0 F)
    {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (names : List String) (ds : List Desc) (hds : fs.mapM (fun f => D.desc g f.node) = some ds)
    (hw : (Desc.container names ds).wellFormed = .ok ()) (v scope rel : Nat) (st : DState)
    (hpos : st.pos = pos0 + rel) (hrel : rel ≤ e - pos0) :
    CRes D e pos0 i n st (V010.deser (.container names ds) (dat m pos0 e) rel scope)
      (decFields D m (decWalk D m e F) n v scope e st) := by
  obtain ⟨fs', hfs', hne, hrec, hfixed, hvar⟩ := EncodeComposes.container_facts D hN i n hn hk
  rw [hfs] at hfs'; cases hfs'
  have hfr : fieldRecs D n = fs := EncodeComposes.fieldRecs_eq D n fs hfs
  have hdw := wf_container hw
  obtain ⟨hl, hget⟩ := option_mapM_spec _ _ ds hds
  -- facts of each field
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
  rw [V010.deser]
  unfold decFields
  rw [hfr]
  dsimp only
  have hfp := fixed_pass hN hW i g hF v fs ds hok rel st hpos hrel
  cases hrf : V010.readFields ds (dat m pos0 e) rel with
  | error c => rw [hrf] at hfp; dsimp only at hfp ⊢; rw [hfp]; rfl
  | ok r =>
    obtain ⟨slots, offsets, nr, q⟩ := r
    rw [hrf] at hfp
    obtain ⟨st1, h1, hp1, hq, hn1, hqr, hnr, hoff, hsl⟩ := hfp
    dsimp only
    rw [h1]
    dsimp only
    have hread : st1.pos - st.pos = nr := by omega
    rw [hread]
    have hoff' : offsets = (fs.filter fieldVariable).map (fun f => u32At m (st.pos + f.sszOffset)) := by
      rw [hoff, ← hpos]
      have := varOffs_eq (D := D) (m := m) st.pos fs 0 (fun k hk' => by
        obtain ⟨c, _, _, _, hso⟩ := hrec k hk'; rw [hso]; omega)
      simpa using this
    cases hfl : fs.filter fieldVariable with
    | nil =>
      rw [hfl] at hoff'
      subst hoff'
      have hall : ∀ f ∈ fs, fieldVariable f = false := by
        intro f hf
        cases hv : fieldVariable f with
        | false => rfl
        | true =>
          have : f ∈ fs.filter fieldVariable := List.mem_filter.mpr ⟨hf, hv⟩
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
      simp only [List.map_nil, List.isEmpty_nil, if_true]
      by_cases hsc : scope ≠ nr
      · rw [if_pos hsc, if_pos hsc]; rfl
      · rw [if_neg hsc, if_neg hsc]
        refine ⟨st1, rfl, hp1, hq, fun _ => ⟨hn1, ?_⟩, fun h => absurd h hs⟩
        exact imgF_container i n hn hk hs fs hfs (fun f hf => by
          have := hplace f hf; rw [if_pos hs] at this; exact this) hall slots hsl
    | cons f0 rest =>
      rw [hfl] at hoff'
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
      simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, if_false, List.headD_cons]
      by_cases hfo : u32At m (st.pos + f0.sszOffset) ≠ nr
      · rw [if_pos hfo, if_pos hfo]; rfl
      rw [if_neg hfo, if_neg hfo]
      have hsp := spans_fields (m := m) st.pos scope (f0 :: rest)
      simp only [List.map_cons] at hsp
      rw [hsp]
      cases hcs : checkSpans (varSpans m st.pos scope (f0 :: rest)) with
      | error c => rfl
      | ok u =>
        simp only [Except.map]
        rw [readBodies_eq _ slots ds q _ (by rw [← all2_length hsl, ← all2_length hok])]
        have hpk := pick_fieldOk (D := D) i g fs ds slots hok hsl
        rw [hfl] at hpk
        have hvall : ∀ f ∈ f0 :: rest, fieldVariable f = true := by
          intro f hf; rw [← hfl] at hf; exact (List.mem_filter.mp hf).2
        have hbl := bodies_loop hW i g hF v (varSpans m st.pos scope (f0 :: rest)) (pickVar slots ds)
          (all2_varSpans m st.pos scope i g _ _ hpk hvall) q st1 hp1 hq
        cases hrb : readVar (dat m pos0 e) (pickVar slots ds) q
            ((varSpans m st.pos scope (f0 :: rest)).map (fun x => x.2.2 - x.2.1)) with
        | error c => rw [hrb] at hbl; simp only [LRes] at hbl; rw [hbl]; rfl
        | ok r =>
          obtain ⟨bodies, q'⟩ := r
          rw [hrb] at hbl
          obtain ⟨st2, h2, hp2, hq2, _, _, hnx, hall⟩ := hbl
          refine ⟨st2, h2, hp2, hq2, fun h => absurd hs h, fun _ => ?_⟩
          have hb := all2_of_spans m st.pos scope (fun f b => ∃ pc, ImgP D f.node b pc) _ _ hall
          rw [← hfl] at hb
          obtain ⟨img, himg, hsize, h8⟩ := imgV_container hN i n hn hk hs fs hfs
            (fun f hf => by have := hplace f hf; rw [if_neg (by simpa using hs)] at this; exact this)
            (fun f hf => (hmem f hf).2.2) slots bodies hsl hb
          refine ⟨img, himg, h8, ?_⟩
          rw [hnx, varSpans_fst, hsize, hn1, ← hfl]
          omega

end Ssz.Proofs.Reference.DecodeComposes
