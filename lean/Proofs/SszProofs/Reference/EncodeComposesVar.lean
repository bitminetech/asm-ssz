import SszProofs.Reference.EncodeComposesPart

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

theorem headOf_pos (s : Nat) : 1 ≤ headOf s := by unfold headOf; split <;> omega

theorem var_step (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat) (ihF : FixedE D m r)
    (ihP : PartE D m r) : VarE D m (r + 1) := by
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
    -- each field: fixedness, size and walk
    have hfield : ∀ k (h₁ : k < fs.length) (h₂ : k < vs.length) (h₃ : k < ds.length),
        ds[k].isFixed = !decide ((nodeRec D fs[k].node).sszSize = 0) ∧
          ∀ bytes, EthLib.Serialization.Ssz.serialize ds[k] vs[k] = .ok bytes →
            ((nodeRec D fs[k].node).sszSize ≠ 0 → bytes.size = (nodeRec D fs[k].node).sszSize) ∧
              ∀ f, r ≤ f → ∀ o, encWalk D m f fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = o ++ bytes := by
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
        obtain ⟨hfx, hb⟩ := ihF _ _ _ g _ hG (hdget k h₁ h₃)
        refine ⟨by rw [hfx]; simp [hcs], fun bytes hser => ?_⟩
        obtain ⟨hsz, hw⟩ := hb bytes hser
        rw [nodeRec_of hc] at hsz
        exact ⟨fun _ => hsz, fun f hf o => hw f hf v o⟩
      · rw [if_neg hcs] at hG
        simp only [Option.bind_eq_some_iff] at hG
        obtain ⟨z, hz, hrp⟩ := hG
        have hzk : z.1 = k := by simpa using List.find?_some hz
        obtain ⟨y, hy, hzy1, hzy2, hzy3⟩ := partCapacities_mem _ _ _ _ hcaps z (List.mem_of_find?_eq_some hz)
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
          obtain ⟨hfx, hb⟩ := ihP _ _ _ _ _ g _ hrp (hdget j h₁ h₃)
          refine ⟨by rw [hfx]; simp at hcs; simp [hcs], fun bytes hser => ⟨fun h => absurd h hcs, ?_⟩⟩
          intro f hf o
          cases r with
          | zero => rw [readPart_zero] at hrp; cases hrp
          | succ r =>
          obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          rw [walk_place_part D m f _ _ _ o (by rw [nodeRec_of hc]; simpa using hcs)]
          exact hb bytes hser f (by omega) _ v o (by rw [hzy2]) (by rw [hzy3])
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
    refine ⟨?_, fun bytes hb' => ?_⟩
    · apply isFixed_container_false
      obtain ⟨k, hk, h0⟩ := hsome
      refine ⟨ds[k]'(by omega), List.getElem_mem _, ?_⟩
      rw [(hfield k hk (by omega) (by omega)).1, h0]; rfl
    obtain ⟨parts, hpf, hpa⟩ := ser_container _ _ _ _ hb'
    obtain ⟨hpl', _, hpget⟩ := serializeFields_inv _ _ _ hpf
    have hbytes := assembleStruct_eq _ _ _ hpa
    subst hbytes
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
        obtain ⟨hfx, hb⟩ := hfield j (by omega) (by omega) (by omega)
        simp only [fw, headOf]
        rw [hfx]
        by_cases h0 : (nodeRec D fs[j].node).sszSize = 0
        · simp [h0]
        · simp only [h0, decide_false, Bool.not_false, if_true, if_false]
          exact (hb _ (hpget j (by omega) (by omega) (by omega))).1 h0
    intro f hf q form out hform
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [walk_top D m f i v q form out hform, hrec, if_pos hco,
      fields_eq D _ n v out fs (fieldRecs_eq D n fs hfs) sl hsll]
    intro k h₁ h₂
    obtain ⟨c, hc, _, hvar, hoff⟩ := hrecs k h₁
    obtain ⟨hfx, hb⟩ := hfield k h₁ (by omega) (by omega)
    rw [nodeRec_of hc] at hfx
    refine ⟨by rw [hvar, hslk k h₂]; simp [hfx], fun o => ?_, by rw [hoff, hhw k (by omega)]⟩
    rw [hslk k h₂]
    exact (hb _ (hpget k (by omega) (by omega) (by omega))).2 f (by omega) o
  · -- any other kind: its PartRef at `v + 8`
    rename_i hco
    split at hr
    · obtain ⟨hfx, hb⟩ := ihP i _ _ _ x (g + 1) d hr (by rw [desc_succ D g i n hn]; exact hd)
      refine ⟨hfx, fun bytes hser => ?_⟩
      intro f hf q form out hform
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [walk_top D m f i v q form out hform, hrec, if_neg hco, ← hrec]
      exact hb bytes hser f (by omega) (v + 8) v out rfl rfl
    · cases hr

theorem nested_step (D : Descriptor) (m : Memory) (r : Nat) (ihV : VarE D m r) : NestedE D m (r + 1) := by
  intro i v cap x s hr
  cases hn : D.node? i with
  | none => rw [readNested, hn] at hr; cases hr
  | some n =>
  rw [readNested, hn] at hr
  simp only [Option.bind_some, bind, pure] at hr
  split at hr
  · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨x', hrv, rfl, rfl⟩ := hr
    refine ⟨rfl, fun g d hd => ?_⟩
    obtain ⟨hfx, hb⟩ := ihV i v _ x' g d hrv hd
    exact ⟨hfx, fun bytes hser f hf out => hb bytes hser f (by omega) v formNested out (by decide)⟩
  · cases hr

theorem seq_step (D : Descriptor) (m : Memory) (r : Nat) (ihN : NestedE D m r) (ihS : SeqE D m r) :
    SeqE D m (r + 1) := by
  intro e a cap cnt vs hr
  cases cnt with
  | zero =>
    simp only [readNestedSeq, Option.some.injEq] at hr
    subst hr
    exact ⟨rfl, fun _ _ _ k hk => absurd hk (by simp)⟩
  | succ cnt =>
    rw [readNestedSeq] at hr
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hr
    obtain ⟨⟨v, s⟩, hv, rest, hrest, rfl⟩ := hr
    obtain ⟨hs, hroot⟩ := ihN e a cap v s hv
    obtain ⟨hlen, hroots⟩ := ihS e (a + s) (cap - s) cnt rest hrest
    refine ⟨by simp [hlen], ?_⟩
    intro g d hd k hk
    cases k with
    | zero =>
      obtain ⟨hfx, hb⟩ := hroot g d hd
      exact ⟨hfx, fun bytes hser f hf out => by simpa [walkFrom] using hb bytes hser f (by omega) out⟩
    | succ k =>
      obtain ⟨hfx, hb⟩ := hroots g d hd k (by simpa using hk)
      refine ⟨hfx, fun bytes hser f hf out => ?_⟩
      have := hb bytes (by simpa using hser) f (by omega) out
      rw [hs] at this
      exact this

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
    exact ⟨fixed_step D m hN hne r hF, part_step D m hN hne r hF hNe hS, var_step D m hN r hF hP,
      nested_step D m r hV, seq_step D m r hNe hS⟩

end Ssz.Proofs.Reference.EncodeComposes
