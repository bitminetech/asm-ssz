import SszProofs.Reference.EncodeComposesPart
import SszProofs.Reference.ChildFields

/-!
`EncodeComposes` for values with a size header (a variable-size container: fixed
pass with holes, then the variable pass with offsets written in place), nested
values and their sequences, and the induction on reader fuel that joins every step.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleVar

theorem readPart_zero (D : Descriptor) (m : Memory) (i a cap cnt : Nat) : readPart D m 0 i a cap cnt = none := by
  simp [readPart]

theorem walk_top (D : Descriptor) (m : Memory) (f i v q form : Nat) (out : ByteArray) (hf : form ≠ formPlace) :
    encWalk D m (f + 1) i ⟨v, q, form⟩ out =
      if (nodeRec D i).kind = kindContainer then encFields D (encWalk D m f) (nodeRec D i) v out
      else encPart D m (encWalk D m f) (nodeRec D i) (v + 8) v out := by
  simp [encWalk, encStep, hf]

theorem walk_place_part (D : Descriptor) (m : Memory) (f i p b : Nat) (out : ByteArray)
    (hs : (nodeRec D i).sszSize = 0) :
    encWalk D m (f + 1) i ⟨p, b, formPlace⟩ out = encPart D m (encWalk D m f) (nodeRec D i) p b out := by
  simp [encWalk, encStep, hs]

theorem walkC_top (D : Descriptor) (m : Memory) (f i v q form : Nat) (out : ByteArray) (hf : form ≠ formPlace) :
    encWalkC D m (f + 1) i ⟨v, q, form⟩ out =
      if (nodeRec D i).kind = kindContainer then encFieldsC D (encWalkC D m f) (nodeRec D i) v out
      else encPartC D m (encWalkC D m f) (nodeRec D i) (v + 8) v out := by
  simp [encWalkC, encStepC, hf]

theorem walkC_place_part (D : Descriptor) (m : Memory) (f i p b : Nat) (out : ByteArray)
    (hs : (nodeRec D i).sszSize = 0) :
    encWalkC D m (f + 1) i ⟨p, b, formPlace⟩ out = encPartC D m (encWalkC D m f) (nodeRec D i) p b out := by
  simp [encWalkC, encStepC, hs]

theorem headOf_pos (s : Nat) : 1 ≤ headOf s := by unfold headOf; split <;> omega

theorem var_step (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector) (r : Nat)
    (ihF : FixedE D m r) (ihP : PartE D m r) : VarE D m (r + 1) := by
  intro i v s x g d hr hd
  cases hn : D.node? i with
  | none => rw [readVar, hn] at hr; cases hr
  | some n =>
  have hrec := nodeRec_of hn
  rw [readVar, hn] at hr
  simp only [Option.bind_some, bind, pure] at hr
  split at hr
  · cases hr
  rename_i hs
  simp only [ne_eq, Decidable.not_not] at hs
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  rw [desc_succ D g i n hn] at hd
  split at hr
  · -- container: two passes
    rename_i hco
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hr
    obtain ⟨fs, hfs, pl, hpl, caps, hcaps, vs, hvs, rfl⟩ := hr
    simp only [hco, show ¬kindContainer = kindUint by decide, show ¬kindContainer = kindBoolean by decide,
      show ¬kindContainer = kindByteVector by decide, show ¬kindContainer = kindByteList by decide,
      show ¬kindContainer = kindBitVector by decide, show ¬kindContainer = kindBitList by decide,
      show ¬kindContainer = kindVector by decide, show ¬kindContainer = kindList by decide,
      if_false, if_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
    obtain ⟨fs', hfs', ds, hds, rfl⟩ := hd
    rw [hfs] at hfs'; cases hfs'
    obtain ⟨fs', hfs', hfne, hrecs, hsum, _⟩ := container_facts D hN i n hn hco
    rw [hfs] at hfs'; cases hfs'
    obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
    obtain ⟨hdl, hdget⟩ := option_mapM_spec _ _ ds hds
    simp only [List.length_zip, List.length_range, Nat.min_self] at hvl
    -- each field: fixedness, bytes, verdict, size and walks
    have hfield : ∀ k (h₁ : k < fs.length) (h₂ : k < vs.length) (h₃ : k < ds.length),
        ds[k].isFixed = !decide ((nodeRec D fs[k].node).sszSize = 0) ∧
          ∃ (bytes : ByteArray) (ok : Bool), Enc ds[k] vs[k] ok bytes ∧
            ((nodeRec D fs[k].node).sszSize ≠ 0 → ok = true ∧ bytes.size = (nodeRec D fs[k].node).sszSize) ∧
            ((nodeRec D fs[k].node).sszSize = 0 → (nodeRec D fs[k].node).memSize = 16 ∧
              ∃ z ∈ caps, z.1 = k ∧ bytes.size ≤ z.2.2.2 + 1) ∧
            ∀ f, r ≤ f → ∀ o, encWalk D m f fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = o ++ bytes ∧
              encWalkC D m f fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = verdict ok (o ++ bytes) := by
      intro k h₁ h₂ h₃
      have hG := hvget k (by simp; omega) h₂
      simp only [List.getElem_zip, List.getElem_range] at hG
      cases hc : D.node? fs[k].node with
      | none => rw [hc] at hG; cases hG
      | some c =>
      rw [hc, Option.bind_some] at hG
      rw [nodeRec_of hc]
      by_cases hcs : c.sszSize ≠ 0
      · rw [if_pos hcs] at hG
        obtain ⟨hfx, bytes, hser, hsz, hw⟩ := ihF _ _ _ g _ hG (hdget k h₁ h₃)
        rw [nodeRec_of hc] at hsz
        exact ⟨by rw [hfx]; simp [hcs], bytes, true, hser, fun _ => ⟨rfl, hsz⟩, fun h => absurd h hcs,
          fun f hf o => hw f hf v o⟩
      · rw [if_neg hcs] at hG
        simp only [Option.bind_eq_some_iff] at hG
        obtain ⟨z, hz, hrp⟩ := hG
        have hzk : z.1 = k := by simpa using List.find?_some hz
        have hzm := List.mem_of_find?_eq_some hz
        obtain ⟨y, hy, hzy1, hzy2, hzy3⟩ := partCapacities_mem _ _ _ _ hcaps z hzm
        obtain ⟨xx, hx, hpx⟩ := filterMapM_mem _ _ _ hpl y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        simp only [List.getElem_zip, List.getElem_range] at hpx
        have hj' : j < fs.length := by simpa using hj
        cases hcj : D.node? (fs[j]'hj').node with
        | none => simp [hcj] at hpx
        | some cj =>
        simp only [hcj, Option.bind_some] at hpx
        split at hpx
        · simp only [Option.some.injEq] at hpx
          subst hpx
          simp only at hzy1 hzy2 hzy3
          have hjk : j = k := by omega
          subst hjk
          have hcs0 : c.sszSize = 0 := by simpa using hcs
          obtain ⟨hfx, bytes, ok, hser, hsz, hb⟩ := ihP _ _ _ _ _ g _ hrp (hdget j h₁ h₃)
          have hm16 := (ChildBuild.var_node D hN hne _ c hc hcs0 (ChildFields.part_kind D m r _ _ _ _ _ c hc hrp).2).1
          refine ⟨by rw [hfx]; simp [hcs0], bytes, ok, hser, fun h => absurd hcs0 h,
            fun _ => ⟨hm16, z, hzm, hzk, hsz⟩, ?_⟩
          intro f hf o
          cases r with
          | zero => rw [readPart_zero] at hrp; cases hrp
          | succ r =>
          obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          rw [walk_place_part D m f _ _ _ o (by rw [nodeRec_of hc]; exact hcs0),
            walkC_place_part D m f _ _ _ o (by rw [nodeRec_of hc]; exact hcs0)]
          exact hb f (by omega) _ v o (by rw [hzy2]) (by rw [hzy3])
        · cases hpx
    -- some field is variable-size
    have hsome : ∃ k, ∃ hk : k < fs.length, (nodeRec D fs[k].node).sszSize = 0 := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ k (hk : k < fs.length), (nodeRec D fs[k].node).sszSize ≠ 0 :=
        fun k hk h0 => hno ⟨k, hk, h0⟩
      have h1 := hsum hall
      rw [hs] at h1
      cases fs with
      | nil => exact hfne rfl
      | cons f0 fr =>
        simp only [List.map_cons, List.sum_cons] at h1
        have := headOf_pos (nodeRec D f0.node).sszSize
        unfold fw at h1; omega
    -- the bytes and the verdict of each field, as lists
    obtain ⟨bo, hbol, hbok⟩ := exists_list (fun k (b : ByteArray × Bool) => ∀ (h₁ : k < fs.length)
        (h₂ : k < vs.length) (h₃ : k < ds.length),
        Enc ds[k] vs[k] b.2 b.1 ∧
          ((nodeRec D fs[k].node).sszSize ≠ 0 → b.2 = true ∧ b.1.size = (nodeRec D fs[k].node).sszSize) ∧
          ((nodeRec D fs[k].node).sszSize = 0 → (nodeRec D fs[k].node).memSize = 16 ∧
            ∃ z ∈ caps, z.1 = k ∧ b.1.size ≤ z.2.2.2 + 1) ∧
          ∀ f, r ≤ f → ∀ o, encWalk D m f fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = o ++ b.1 ∧
            encWalkC D m f fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = verdict b.2 (o ++ b.1)) fs.length
      (fun k hk' => by
        obtain ⟨_, bytes, ok, h⟩ := hfield k hk' (by omega) (by omega)
        exact ⟨(bytes, ok), fun _ _ _ => h⟩)
    generalize hparts : bo.map (fun b => b.1) = parts at *
    generalize hoks : bo.map (fun b => b.2) = oks at *
    have hpl' : parts.length = fs.length := by rw [← hparts]; simp [hbol]
    have hol : oks.length = fs.length := by rw [← hoks]; simp [hbol]
    have hpk : ∀ k (h₁ : k < fs.length) (h₂ : k < vs.length) (h₃ : k < ds.length) (h₄ : k < parts.length)
        (h₅ : k < oks.length),
        Enc ds[k] vs[k] oks[k] parts[k] ∧
          ((nodeRec D fs[k].node).sszSize ≠ 0 → oks[k] = true ∧ parts[k].size = (nodeRec D fs[k].node).sszSize) ∧
          ((nodeRec D fs[k].node).sszSize = 0 → (nodeRec D fs[k].node).memSize = 16 ∧
            ∃ z ∈ caps, z.1 = k ∧ parts[k].size ≤ z.2.2.2 + 1) ∧
          ∀ f, r ≤ f → ∀ o, encWalk D m f fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = o ++ parts[k] ∧
            encWalkC D m f fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = verdict oks[k] (o ++ parts[k]) := by
      intro k h₁ h₂ h₃ h₄ h₅
      have := hbok k (by omega) h₁ h₂ h₃
      subst hparts hoks
      simpa using this
    generalize hsl : List.zipWith Prod.mk (ds.map Desc.isFixed) parts = sl
    have hsll : sl.length = fs.length := by rw [← hsl]; simp; omega
    have hslk : ∀ k (h₁ : k < sl.length), sl[k] = ((ds[k]'(by rw [← hsl] at h₁; simp at h₁; omega)).isFixed,
        parts[k]'(by rw [← hsl] at h₁; simp at h₁; omega)) := by
      intro k h₁; subst hsl; simp
    have hhw : ∀ k, k ≤ fs.length → headWidth (sl.take k) = ((fs.take k).map (fw D)).sum := by
      intro k hk1
      apply hw_sum
      · simp; omega
      · intro j h₁ h₂
        simp only [List.length_take] at h₁
        simp only [List.getElem_take, List.getElem_map]
        rw [hslk j (by omega)]
        obtain ⟨hfx, _⟩ := hfield j (by omega) (by omega) (by omega)
        simp only [fw, headOf]
        rw [hfx]
        by_cases h0 : (nodeRec D fs[j].node).sszSize = 0
        · simp [h0]
        · simp only [h0, decide_false, Bool.not_false, if_true, if_false]
          exact ((hpk j (by omega) (by omega) (by omega) (by omega) (by omega)).2.1 h0).2
    have hser := enc_container (fieldNames n.length) ds vs parts oks (by omega) (by omega) (by omega)
      (fun k h₀ h₁ h₂ h₃ => (hpk k (by omega) h₁ h₀ h₂ h₃).1)
    rw [hsl] at hser
    refine ⟨?_, _, _, enc_cIte _ _ _ _ _ _ _ hser, ?_, ?_⟩
    · rw [isFixed_cIte]
      apply isFixed_container_false
      obtain ⟨k, hk, h0⟩ := hsome
      refine ⟨ds[k]'(by omega), List.getElem_mem _, ?_⟩
      rw [(hfield k hk (by omega) (by omega)).1, h0]; rfl
    · -- the size
      have hcidx := caps_index _ _ _ _ hcaps
      have hris : Rising 0 (caps.map fun z => z.1) := by
        rw [hcidx]
        refine filterMapM_rising _ ?_ _ 0 pl ?_ hpl
        · intro xk y hy
          cases hcx : D.node? xk.2.node with
          | none => simp [hcx] at hy
          | some cx =>
            simp only [hcx, Option.bind_some] at hy
            split at hy
            · simp only [Option.some.injEq] at hy; rw [← hy]
            · simp at hy
        · rw [List.range_eq_range']; exact range_zip_rising fs 0 fs.length
      have hplne : pl ≠ [] := by
        intro h0
        obtain ⟨k, hk, hk0⟩ := hsome
        obtain ⟨_, z, hz, _⟩ := (hpk k hk (by omega) (by omega) (by omega) (by omega)).2.2.1 hk0
        have : caps.map (fun z => z.1) = [] := by rw [hcidx, h0]; rfl
        rw [List.map_eq_nil_iff] at this
        rw [this] at hz; simp at hz
      have hX := caps_total _ _ _ _ hcaps hplne
      have hvf := var_vf_low D hN i n hn hco fs hfs hsome
      have hsz := container_size fs.length
        (fun k => decide ((nodeRec D (fs.getD k default).node).sszSize = 0))
        (fun k => (nodeRec D (fs.getD k default).node).sszSize)
        (fun k => (nodeRec D (fs.getD k default).node).memSize)
        (fun k => (parts.getD k .empty).size) caps n.valueFixed s hris hX (by
          have e1 : (fs.map (wlN D)).sum = rsum fs.length (fun k =>
              if decide ((nodeRec D (fs.getD k default).node).sszSize = 0) = true then
                (nodeRec D (fs.getD k default).node).memSize else (nodeRec D (fs.getD k default).node).sszSize) := by
            rw [sum_eq_rsum, List.length_map]
            apply rsum_congr
            intro k hk
            simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some,
              List.getD_eq_getElem?_getD, wlN, decide_eq_true_eq]
          rw [← e1]; exact hvf) (by
          intro k hk
          have hg : fs.getD k default = fs[k] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
          have hp : parts.getD k .empty = parts[k]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < parts.length by omega)]
          obtain ⟨_, h2, h3, _⟩ := hpk k hk (by omega) (by omega) (by omega) (by omega)
          simp only [hg, hp, decide_eq_false_iff_not, decide_eq_true_eq]
          exact ⟨fun h => (h2 h).2, h3⟩)
      have ehw : headWidth sl = rsum fs.length (fun k =>
          if decide ((nodeRec D (fs.getD k default).node).sszSize = 0) = true then 4
          else (nodeRec D (fs.getD k default).node).sszSize) := by
        have := hhw fs.length (Nat.le_refl _)
        rw [← hsll, List.take_length, hsll, List.take_length] at this
        rw [this, sum_eq_rsum, List.length_map]
        apply rsum_congr
        intro k hk
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, fw, headOf, decide_eq_true_eq]
      have ebw : bodyWidth sl = rsum fs.length (fun k =>
          if decide ((nodeRec D (fs.getD k default).node).sszSize = 0) = true then (parts.getD k .empty).size
          else 0) := by
        rw [bw_sum, sum_eq_rsum, List.length_map, hsll]
        apply rsum_congr
        intro k hk
        have hks : k < sl.length := by omega
        simp only [List.getElem?_map, List.getElem?_eq_getElem hks, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem (show k < parts.length by omega)]
        rw [hslk k hks, (hfield k hk (by omega) (by omega)).1]
        by_cases h0 : (nodeRec D fs[k].node).sszSize = 0 <;> simp [h0]
      rw [ByteArray.size_append, headZ_size, bodies_size, ehw, ebw]
      exact hsz
    · intro f hf q form out hform
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hfr := fieldRecs_eq D n fs hfs
      rw [walk_top D m f i v q form out hform, walkC_top D m f i v q form out hform, hrec, if_pos hco,
        if_pos hco]
      refine ⟨?_, ?_⟩
      · rw [fields_eq D _ n v out fs hfr sl hsll]
        intro k h₁ h₂
        obtain ⟨c, hc, _, hvar, hoff⟩ := hrecs k h₁
        obtain ⟨hfx, _⟩ := hfield k h₁ (by omega) (by omega)
        rw [nodeRec_of hc] at hfx
        refine ⟨by rw [hvar, hslk k h₂]; simp [hfx], fun o => ?_, by rw [hoff, hhw k (by omega)]⟩
        rw [hslk k h₂]
        exact ((hpk k h₁ (by omega) (by omega) (by omega) (by omega)).2.2.2 f (by omega) o).1
      · rw [fieldsC_eq D (encWalk D m f) _ n v out fs hfr sl oks hsll hol]
        intro k h₁ h₂ h₃
        obtain ⟨c, hc, _, hvar, hoff⟩ := hrecs k h₁
        obtain ⟨hfx, _⟩ := hfield k h₁ (by omega) (by omega)
        obtain ⟨_, hp2, _, hp4⟩ := hpk k h₁ (by omega) (by omega) (by omega) h₃
        refine ⟨by rw [hvar, hslk k h₂, hfx, nodeRec_of hc]; simp, fun o => ?_, fun o => ?_, fun hin => ?_,
          by rw [hoff, hhw k (by omega)]⟩
        · rw [hslk k h₂]; exact (hp4 f (by omega) o).1
        · rw [hslk k h₂]; exact (hp4 f (by omega) o).2
        · rw [hslk k h₂, hfx] at hin
          exact (hp2 (by simpa using hin)).1
  · -- any other kind: its PartRef at `v + 8`
    rename_i hco
    split at hr
    · rename_i hoff
      obtain ⟨hfx, bytes, ok, hser, hsz, hb⟩ := ihP i _ _ _ x (g + 1) d hr (by rw [desc_succ D g i n hn]; exact hd)
      have h24 : n.valueFixed = 24 := by
        apply var_vf24 hN i n hn hs
        obtain ⟨_, hkk⟩ := ChildFields.part_kind D m r i _ _ _ x n hn hr
        rcases hkk with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact absurd h hco
      refine ⟨hfx, bytes, ok, hser, by omega, ?_⟩
      intro f hf q form out hform
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [walk_top D m f i v q form out hform, walkC_top D m f i v q form out hform, hrec, if_neg hco,
        if_neg hco, ← hrec]
      exact hb f (by omega) (v + 8) v out rfl rfl
    · cases hr

theorem nested_step (D : Descriptor) (m : Memory) (r : Nat) (ihV : VarE D m r) : NestedE D m (r + 1) := by
  intro i v cap x s hr
  cases hn : D.node? i with
  | none => rw [readNested, hn] at hr; cases hr
  | some n =>
  rw [readNested, hn] at hr
  simp only [Option.bind_some, bind, pure] at hr
  split at hr
  · rename_i hcond
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨x', hrv, rfl, rfl⟩ := hr
    refine ⟨rfl, hcond.2.2, fun g d hd => ?_⟩
    obtain ⟨hfx, bytes, ok, hser, hsz, hb⟩ := ihV i v _ x' g d hrv hd
    exact ⟨hfx, bytes, ok, hser, hsz, fun f hf out => hb f (by omega) v formNested out (by decide)⟩
  · cases hr

theorem seq_step (D : Descriptor) (m : Memory) (r : Nat) (ihN : NestedE D m r) (ihS : SeqE D m r) :
    SeqE D m (r + 1) := by
  intro e a cap cnt vs hr
  induction cnt generalizing a cap vs with
  | zero =>
    rw [readNestedSeq_zero] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact ⟨rfl, fun _ _ _ => ⟨[], [], rfl, rfl, by simp, fun k hk => absurd hk (by simp)⟩⟩
  | succ cnt ihC =>
    rw [readNestedSeq_succ] at hr
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hr
    obtain ⟨⟨v, s⟩, hv, rest, hrest, rfl⟩ := hr
    obtain ⟨hs, hsc, hroot⟩ := ihN e a cap v s hv
    obtain ⟨hlen, hroots⟩ := ihC (a + s) (cap - s) rest hrest
    refine ⟨by simp [hlen], ?_⟩
    intro g d hd
    obtain ⟨hfx, b0, ok0, hser0, hsz0, hb0⟩ := hroot g d hd
    obtain ⟨parts, oks, hpl, hol, hsum, hk⟩ := hroots g d hd
    refine ⟨b0 :: parts, ok0 :: oks, by simp [hpl], by simp [hol], ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    intro k h₁ h₂ h₃
    cases k with
    | zero =>
      refine ⟨hfx, hser0, fun f hf out => ?_⟩
      simpa [walkFrom] using hb0 f (by omega) out
    | succ k =>
      obtain ⟨hfx', hser', hb'⟩ := hk k (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
      refine ⟨hfx', by simpa using hser', fun f hf out => ?_⟩
      have := hb' f (by omega) out
      rw [hs] at this
      simpa [walkFrom] using this

/-- Every reader's statement at every fuel. -/
theorem all_ok (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector) :
    ∀ r, FixedE D m r ∧ PartE D m r ∧ VarE D m r ∧ NestedE D m r ∧ SeqE D m r
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i p v g d hr; simp [readFixed] at hr
    · intro i a cap cnt v g d hr; simp [readPart] at hr
    · intro i v s x g d hr; simp [readVar] at hr
    · intro i v cap x s hr; simp [readNested] at hr
    · intro e a cap cnt vs hr; simp [readNestedSeq] at hr
  | r + 1 => by
    obtain ⟨hF, hP, hV, hNe, hS⟩ := all_ok D m hN hne r
    exact ⟨fixed_step D m hN hne r hF, part_step D m hN hne r hF hNe hS, var_step D m hN hne r hF hP,
      nested_step D m r hV, seq_step D m r hNe hS⟩

end Ssz.Proofs.Reference.EncodeComposes
