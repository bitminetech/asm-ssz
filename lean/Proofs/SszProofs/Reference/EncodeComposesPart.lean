import SszProofs.Reference.EncodeComposesFixed

/-!
`EncodeComposes` for parts of variable-size types: byte lists, bit lists (the
delimiter), vectors and lists of fixed-size or variable-size elements, and nested
containers.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerklePart

theorem part_unfold (D : Descriptor) (m : Memory) (child : EncChild) (n : TypeNode) (ref b : Nat) (out : ByteArray) :
    encPart D m child n ref b out =
      if n.kind = kindContainer then encFields D child n (b + partOffset m ref) out
      else if n.kind = kindByteList then out ++ bytesAt m (b + partOffset m ref) (partCount m ref)
      else if n.kind = kindBitList then
        markDelimiter (out ++ bytesAt m (b + partOffset m ref) ((partCount m ref + 7) / 8)) (partCount m ref)
      else encElems D m child n.element (partCount m ref) (b + partOffset m ref) out := rfl

theorem seqLayout_nil (b : Bool) : seqLayout b [] = .empty := by
  simp [seqLayout, headZ, bodiesOfFrom, append_empty]

/-- In-place elements of a fixed-size type from `a`. -/
theorem elems_fixed_ok (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat) (ih : FixedE D m r)
    (e : Nat) (en : TypeNode) (hen : D.node? e = some en) (hes : en.sszSize ≠ 0) (g : Nat) (ed : Desc)
    (hed : D.desc g e = some ed) (a cnt : Nat) (vs : List Value) (hvl : vs.length = cnt)
    (hread : ∀ k (h : k < vs.length), readFixed D m r e (a + k * en.memSize) = some vs[k])
    (parts : List ByteArray) (hpl : parts.length = vs.length)
    (hpget : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length),
      EthLib.Serialization.Ssz.serialize ed vs[k] = .ok parts[k]) :
    ∀ f, r ≤ f → ∀ out, encElems D m (encWalk D m f) e cnt a out = out ++ seqLayout true parts := by
  intro f hf out
  have hre : nodeRec D e = en := nodeRec_of hen
  have hie := fun k (h : k < vs.length) => ih e _ vs[k] g ed (hread k h) hed
  by_cases hbk : en.kind ≤ kindBoolean
  · have hb2 := basic_of_le D hN _ en hen hbk
    have hparts : parts = (List.range cnt).map fun k => bytesAt m (a + k * en.sszSize) en.sszSize := by
      apply List.ext_getElem
      · simp [hpl, hvl]
      · intro k h₁ h₂
        obtain ⟨hser, hms, _⟩ := basic_read D m hN r g e (a + k * en.memSize) en vs[k] ed hen hb2
          (hread k (by omega)) hed
        have := hpget k (by omega) h₁
        rw [hser] at this
        injection this with h'
        rw [← h', hms]; simp
    rw [hparts, seqLayout_true, concat_parts, empty_append,
      elems_basic D m _ _ _ _ _ (by rw [hre]; exact hes) (by rw [hre]; exact hbk), hre]
  · rw [elems_composite D m _ _ _ _ _ parts (by rw [hpl, hvl]) (by rw [hre]; exact hes) (by rw [hre]; exact hbk)]
    intro k hk1 o
    rw [hre]
    exact ((hie k (by omega)).2 _ (hpget k (by omega) (by omega))).2 f hf _ o

theorem part_step (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector) (r : Nat)
    (ihF : FixedE D m r) (ihN : NestedE D m r) (ihS : SeqE D m r) : PartE D m (r + 1) := by
  intro i a cap cnt v g d hr hd
  cases hn : D.node? i with
  | none => rw [readPart, hn] at hr; cases hr
  | some n =>
  have hrec := nodeRec_of hn
  rw [readPart_succ D m r i a cap cnt n hn] at hr
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  have hd0 := hd
  rw [desc_succ D g i n hn] at hd
  split at hr
  · cases hr
  rename_i hs
  simp only [ne_eq, Decidable.not_not] at hs
  have hu : n.kind ≠ kindUint := fun h => by
    obtain ⟨h1, _⟩ := node_uint (hN i (node_lt hn)) hn h; omega
  have hbo : n.kind ≠ kindBoolean := fun h => by
    obtain ⟨h1, _⟩ := node_bool (hN i (node_lt hn)) hn h; omega
  have hbv : n.kind ≠ kindByteVector := fun h => by
    rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide),
      if_neg (by rw [h]; decide)] at hr
    cases hr
  have hbt : n.kind ≠ kindBitVector := fun h => by
    rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide),
      if_neg (by rw [h]; decide)] at hr
    cases hr
  rw [if_neg hu, if_neg hbo, if_neg hbv] at hd
  split at hr
  · -- ByteList
    rename_i hk
    split at hr
    · cases hr
      rw [if_pos hk] at hd; cases hd
      refine ⟨rfl, fun bytes hb' => ?_⟩
      have := ser_byteList _ _ _ hb'; subst this
      intro f _ ref b out ha hc
      rw [part_unfold, hrec, if_neg (by rw [hk]; decide), if_pos hk, ← ha, ← hc]
    · cases hr
  split at hr
  · -- BitList
    rename_i hbl hk
    split at hr
    · rename_i hc0
      cases hr
      rw [if_neg hbl, if_neg hbt, if_pos hk] at hd; cases hd
      refine ⟨rfl, fun bytes hb' => ?_⟩
      have := ser_bitList _ _ _ hb'
      rw [bitsOf] at this
      subst this
      intro f _ ref b out ha hc
      rw [part_unfold, hrec, if_neg (by rw [hk]; decide), if_neg hbl, if_pos hk, ← ha, ← hc]
      exact markDelimiter_eq out _ cnt (bytesAt_size _ _ _) hc0.2.2
    · cases hr
  split at hr
  · -- List or Vector
    rename_i hbl hbt' hk
    have hco : n.kind ≠ kindContainer := by rcases hk with h | h <;> rw [h] <;> decide
    rw [if_neg hbl, if_neg hbt, if_neg hbt'] at hd
    have hdd : ∃ ed, D.desc g n.element = some ed ∧
        ((n.kind = kindList ∧ d = .list ed n.length) ∨ (n.kind = kindVector ∧ d = .vector ed n.length)) := by
      rcases hk with h | h
      · rw [if_neg (by rw [h]; decide), if_pos h, Option.map_eq_some_iff] at hd
        obtain ⟨ed, hed, rfl⟩ := hd
        exact ⟨ed, hed, Or.inl ⟨h, rfl⟩⟩
      · rw [if_pos h, Option.map_eq_some_iff] at hd
        obtain ⟨ed, hed, rfl⟩ := hd
        exact ⟨ed, hed, Or.inr ⟨h, rfl⟩⟩
    obtain ⟨ed, hed, hdk⟩ := hdd
    have hser : ∀ vs bytes, EthLib.Serialization.Ssz.serialize d (.seq vs) = .ok bytes →
        ∃ parts, serializeEach ed vs = .ok parts ∧ assembleSequence ed parts = .ok bytes := by
      intro vs bytes h
      rcases hdk with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ser_list _ _ _ _ h
      · exact ser_vector _ _ _ _ h
    have hfx : d.isFixed = if n.kind = kindVector then ed.isFixed else false := by
      rcases hdk with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rw [if_neg (by rw [h]; decide)]; rfl
      · rw [if_pos h, isFixed_vector]
    cases hen : D.node? n.element with
    | none => rw [hen] at hr; cases hr
    | some en =>
    rw [hen, Option.bind_some] at hr
    have hre : nodeRec D n.element = en := nodeRec_of hen
    have hwalk : ∀ f ref b out, a = b + partOffset m ref → cnt = partCount m ref →
        encPart D m (encWalk D m f) (nodeRec D i) ref b out = encElems D m (encWalk D m f) n.element cnt a out := by
      intro f ref b out ha hc
      rw [part_unfold, hrec, if_neg hco, if_neg hbl, if_neg hbt', ← ha, ← hc]
    split at hr
    · cases hr
    rename_i hlim
    split at hr
    · cases hr
    rename_i hvlen
    split at hr
    · -- fixed-size elements
      rename_i hes
      split at hr
      · rw [Option.map_eq_some_iff] at hr
        obtain ⟨vs, hvs, rfl⟩ := hr
        obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
        simp only [List.length_range] at hvl
        have hread : ∀ k (h : k < vs.length), readFixed D m r n.element (a + k * en.memSize) = some vs[k] := by
          intro k h
          have := hvget k (by simp; omega) h
          simp only [List.getElem_range] at this
          exact this
        have hkl : n.kind = kindList := by
          rcases hk with h | h
          · exact h
          · exfalso
            obtain ⟨en', hen', _, hvsz⟩ := vector_facts D hN i n hn h
            rw [hen] at hen'; cases hen'
            rw [if_pos hes] at hvsz
            have := hne i (node_lt hn) n hn h
            rw [hs] at hvsz
            exact (Nat.mul_ne_zero this hes) hvsz.symm
        refine ⟨by rw [hfx, if_neg (by rw [hkl]; decide)], fun bytes hb' => ?_⟩
        obtain ⟨parts, hpe, hpa⟩ := hser vs bytes hb'
        obtain ⟨hpl, hpget⟩ := serializeEach_inv _ _ _ hpe
        have hbytes := assembleSequence_eq _ _ _ hpa
        have hlay : seqLayout ed.isFixed parts = seqLayout true parts := by
          by_cases h0 : vs.length = 0
          · have : parts = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [this, seqLayout_nil, seqLayout_nil]
          · rw [(ihF n.element _ vs[0] g ed (hread 0 (by omega)) hed).1]
        rw [hlay] at hbytes
        subst hbytes
        intro f hf ref b out ha hc
        rw [hwalk f ref b out ha hc]
        exact elems_fixed_ok D m hN r ihF n.element en hen hes g ed hed a cnt vs hvl hread parts hpl hpget f
          (by omega) out
      · cases hr
    · -- variable-size elements
      rename_i hes
      simp only [ne_eq, Decidable.not_not] at hes
      rw [Option.map_eq_some_iff] at hr
      obtain ⟨vs, hvs, rfl⟩ := hr
      obtain ⟨hvl, hall⟩ := ihS n.element a cap cnt vs hvs
      have hel := hall g ed hed
      have hvar : 0 < vs.length → ed.isFixed = false := fun h => (hel 0 h).1
      refine ⟨?_, fun bytes hb' => ?_⟩
      · rw [hfx]
        split
        · rename_i h
          apply hvar
          have := hne i (node_lt hn) n hn h
          have hc : cnt = n.length := by
            exact Classical.byContradiction fun hc => hvlen ⟨h, hc⟩
          omega
        · rfl
      obtain ⟨parts, hpe, hpa⟩ := hser vs bytes hb'
      obtain ⟨hpl, hpget⟩ := serializeEach_inv _ _ _ hpe
      have hbytes := assembleSequence_eq _ _ _ hpa
      have hlay : seqLayout ed.isFixed parts = seqLayout false parts := by
        by_cases h0 : vs.length = 0
        · have : parts = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [this, seqLayout_nil, seqLayout_nil]
        · rw [hvar (by omega)]
      rw [hlay] at hbytes
      subst hbytes
      intro f hf ref b out ha hc
      rw [hwalk f ref b out ha hc]
      apply elems_var D m _ _ _ _ _ parts (by omega) (by rw [hre]; exact hes)
      intro k hk1 o
      exact (hel k (by omega)).2 _ (hpget k (by omega) (by omega)) f (by omega) o
  split at hr
  · -- Container
    rename_i hbl hbt' hlv hk
    split at hr
    · rw [Option.map_eq_some_iff] at hr
      obtain ⟨⟨x, s⟩, hx, rfl⟩ := hr
      obtain ⟨_, hnest⟩ := ihN i a cap x s hx
      obtain ⟨hfix, hbytes⟩ := hnest (g + 1) d hd0
      refine ⟨hfix, fun bytes hb' => ?_⟩
      intro f hf ref b out ha hc
      have := hbytes bytes hb' (f + 1) (by omega) out
      rw [part_unfold, hrec, if_pos hk, ← ha, ← this]
      simp [encWalk, encStep, hrec, hk, show formNested ≠ formPlace by decide]
    · cases hr
  · cases hr

end Ssz.Proofs.Reference.EncodeComposes
