import SszProofs.Reference.EncodeComposesSize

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

theorem partC_unfold (D : Descriptor) (m : Memory) (child : EncChildC) (n : TypeNode) (ref b : Nat)
    (out : ByteArray) :
    encPartC D m child n ref b out =
      if n.kind = kindContainer then encFieldsC D child n (b + partOffset m ref) out
      else if n.kind = kindByteList then .ok (out ++ bytesAt m (b + partOffset m ref) (partCount m ref))
      else if n.kind = kindBitList then
        .ok (markDelimiter (out ++ bytesAt m (b + partOffset m ref) ((partCount m ref + 7) / 8)) (partCount m ref))
      else encElemsC D m child n.element (partCount m ref) (b + partOffset m ref) out := rfl

theorem bw_false : ∀ (parts : List ByteArray),
    bodyWidth (parts.map fun p => (false, p)) = (parts.map fun p => p.size).sum
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, bw_cons, bw_false ps, List.sum_cons]; simp

theorem seqLayout_false_size (parts : List ByteArray) :
    (seqLayout false parts).size = 4 * parts.length + (parts.map fun p => p.size).sum := by
  unfold seqLayout
  simp only [ByteArray.size_append, headZ_size, bodies_size, hw_false, bw_false]

theorem sum_add7 : ∀ (parts : List ByteArray),
    4 * parts.length + (parts.map fun p => p.size).sum ≤ (parts.map fun p => p.size + 7).sum
  | [] => by simp
  | p :: ps => by
    have := sum_add7 ps
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem packBitsDelimited_size (bits : Array Bool) : (packBitsDelimited bits).size = (bits.size + 8) / 8 := by
  unfold packBitsDelimited; exact MerkleBits.packBits_size _ _

/-- In-place elements of a fixed-size type from `a`: the walk and the walk with refusals. -/
theorem elems_fixed_ok (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat)
    (e : Nat) (en : TypeNode) (hen : D.node? e = some en) (hes : en.sszSize ≠ 0) (g : Nat) (ed : Desc)
    (hed : D.desc g e = some ed) (a cnt : Nat) (vs : List Value) (hvl : vs.length = cnt)
    (hread : ∀ k (h : k < vs.length), readFixed D m r e (a + k * en.memSize) = some vs[k])
    (parts : List ByteArray) (hpl : parts.length = vs.length)
    (hpk : ∀ k (h₁ : k < parts.length) (h₂ : k < vs.length), Enc ed vs[k] true parts[k] ∧
      ∀ f, r ≤ f → ∀ q out, encWalk D m f e ⟨a + k * en.memSize, q, formPlace⟩ out = out ++ parts[k] ∧
        encWalkC D m f e ⟨a + k * en.memSize, q, formPlace⟩ out = .ok (out ++ parts[k])) :
    ∀ f, r ≤ f → ∀ out, encElems D m (encWalk D m f) e cnt a out = out ++ seqLayout true parts ∧
      encElemsC D m (encWalkC D m f) e cnt a out = .ok (out ++ seqLayout true parts) := by
  intro f hf out
  have hre : nodeRec D e = en := nodeRec_of hen
  by_cases hbk : en.kind ≤ kindBoolean
  · have hb2 := basic_of_le D hN _ en hen hbk
    have hparts : parts = (List.range cnt).map fun k => bytesAt m (a + k * en.sszSize) en.sszSize := by
      apply List.ext_getElem
      · simp [hpl, hvl]
      · intro k h₁ h₂
        obtain ⟨hser, hms, _, hbas, _⟩ := basic_read D m hN r g e (a + k * en.memSize) en vs[k] ed hen hb2
          (hread k (by omega)) hed
        have h1 := (hpk k h₁ (by omega)).1.1
        rw [vser_basic ed _ _ hbas hser, verdict_true] at h1
        injection h1 with h'
        rw [← h', hms]; simp
    rw [hparts, seqLayout_true, concat_parts, empty_append,
      elems_basic D m _ _ _ _ _ (by rw [hre]; exact hes) (by rw [hre]; exact hbk),
      elemsC_basic D m _ _ _ _ _ (by rw [hre]; exact hes) (by rw [hre]; exact hbk), hre]
    exact ⟨rfl, rfl⟩
  · have htot : encElems D m (encWalk D m f) e cnt a out = out ++ seqLayout true parts := by
      rw [elems_composite D m _ _ _ _ _ parts (by rw [hpl, hvl]) (by rw [hre]; exact hes) (by rw [hre]; exact hbk)]
      intro k hk1 o
      rw [hre]
      exact ((hpk k (by omega) (by omega)).2 f hf _ o).1
    rw [elemsC_composite D m (encWalk D m f) _ _ _ _ _ (by rw [hre]; exact hes) (by rw [hre]; exact hbk) (by
      intro k hk1 o
      rw [hre]
      obtain ⟨h1, h2⟩ := (hpk k (by omega) (by omega)).2 f hf (a + k * en.memSize) o
      rw [h1, h2]), htot]
    exact ⟨rfl, rfl⟩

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
    · rename_i hc0
      cases hr
      rw [if_pos hk] at hd; cases hd
      refine ⟨rfl, bytesAt m a cnt, true, ?_, by rw [bytesAt_size]; omega, ?_⟩
      · exact enc_byteList _ _ (by rw [bytesAt_size]; exact hc0.1)
      intro f _ ref b out ha hc
      rw [part_unfold, partC_unfold, hrec, if_neg (by rw [hk]; decide), if_pos hk, if_neg (by rw [hk]; decide),
        if_pos hk, ← ha, ← hc]
      exact ⟨rfl, rfl⟩
    · cases hr
  split at hr
  · -- BitList
    rename_i hbl hk
    split at hr
    · rename_i hc0
      cases hr
      rw [if_neg hbl, if_neg hbt, if_pos hk] at hd; cases hd
      refine ⟨isFixed_bIte _ _, packBitsDelimited (bitsOf (bytesAt m a ((cnt + 7) / 8)) cnt), true, ?_, ?_, ?_⟩
      · exact enc_bIte _ _ _ (by rw [bitsOf, unpack_size]; exact hc0.1)
      · rw [packBitsDelimited_size, bitsOf, unpack_size]; have := hc0.2.1; omega
      intro f _ ref b out ha hc
      have hmd := markDelimiter_eq out _ cnt (bytesAt_size m a ((cnt + 7) / 8)) hc0.2.2
      rw [part_unfold, partC_unfold, hrec, if_neg (by rw [hk]; decide), if_neg hbl, if_pos hk,
        if_neg (by rw [hk]; decide), if_neg hbl, if_pos hk, ← ha, ← hc, hmd]
      exact ⟨rfl, rfl⟩
    · cases hr
  split at hr
  · -- List or Vector
    rename_i hbl hbt' hk
    have hco : n.kind ≠ kindContainer := by rcases hk with h | h <;> rw [h] <;> decide
    rw [if_neg hbl, if_neg hbt, if_neg hbt'] at hd
    have hdd : ∃ ed, D.desc g n.element = some ed ∧
        ((n.kind = kindList ∧ d = (if n.chunks = chunksSpine then .progressiveList ed none else .list ed n.length)) ∨ (n.kind = kindVector ∧ d = .vector ed n.length)) := by
      rcases hk with h | h
      · rw [if_neg (by rw [h]; decide), if_pos h, Option.map_eq_some_iff] at hd
        obtain ⟨ed, hed, rfl⟩ := hd
        exact ⟨ed, hed, Or.inl ⟨h, rfl⟩⟩
      · rw [if_pos h, Option.map_eq_some_iff] at hd
        obtain ⟨ed, hed, rfl⟩ := hd
        exact ⟨ed, hed, Or.inr ⟨h, rfl⟩⟩
    obtain ⟨ed, hed, hdk⟩ := hdd
    have hfx : d.isFixed = if n.kind = kindVector then ed.isFixed else false := by
      rcases hdk with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rw [if_neg (show ¬ n.kind = kindVector by rw [h]; decide)]; exact isFixed_lIte _ _ _
      · rw [if_pos h, isFixed_vector]
    cases hen : D.node? n.element with
    | none => rw [hen] at hr; cases hr
    | some en =>
    rw [hen, Option.bind_some] at hr
    have hre : nodeRec D n.element = en := nodeRec_of hen
    have hwalk : ∀ f ref b out, a = b + partOffset m ref → cnt = partCount m ref →
        encPart D m (encWalk D m f) (nodeRec D i) ref b out = encElems D m (encWalk D m f) n.element cnt a out ∧
        encPartC D m (encWalkC D m f) (nodeRec D i) ref b out =
          encElemsC D m (encWalkC D m f) n.element cnt a out := by
      intro f ref b out ha hc
      rw [part_unfold, partC_unfold, hrec, if_neg hco, if_neg hbl, if_neg hbt', if_neg hco, if_neg hbl,
        if_neg hbt', ← ha, ← hc]
      exact ⟨rfl, rfl⟩
    split at hr
    · cases hr
    rename_i hlim
    split at hr
    · cases hr
    rename_i hvlen
    -- the verdict of the sequence from its elements' verdicts
    have hser : ∀ (vs : List Value) (parts : List ByteArray) (oks : List Bool), vs.length = cnt →
        parts.length = vs.length → oks.length = vs.length →
        (∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
          Enc ed vs[k] oks[k] parts[k]) →
        Enc d (.seq vs)
          (offsetsOk (headWidth (parts.map fun p => (ed.isFixed, p))) (parts.map fun p => (ed.isFixed, p)) &&
            oks.all id) (seqLayout ed.isFixed parts) := by
      intro vs parts oks hvl hpl hol hk'
      rcases hdk with ⟨hkl, rfl⟩ | ⟨hkv, rfl⟩
      · exact enc_lIte _ ed n.length vs _ _ (by
          have : cnt ≤ n.length := Classical.byContradiction fun hc => hlim ⟨hkl, hc⟩
          omega) (enc_list ed n.length vs parts oks (by
          have : cnt ≤ n.length := Classical.byContradiction fun hc => hlim ⟨hkl, hc⟩
          omega) hpl hol hk')
      · exact enc_vector ed n.length vs parts oks (by
          have : cnt = n.length := Classical.byContradiction fun hc => hvlen ⟨hkv, hc⟩
          omega) hpl hol hk'
    split at hr
    · -- fixed-size elements
      rename_i hes
      split at hr
      · rename_i hcap
        rw [Option.map_eq_some_iff] at hr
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
        obtain ⟨parts, hpl, hpk⟩ := exists_list (fun k (b : ByteArray) => ∀ h : k < vs.length,
            Enc ed vs[k] true b ∧ b.size = en.sszSize ∧
              ∀ f, r ≤ f → ∀ q out, encWalk D m f n.element ⟨a + k * en.memSize, q, formPlace⟩ out = out ++ b ∧
                encWalkC D m f n.element ⟨a + k * en.memSize, q, formPlace⟩ out = .ok (out ++ b)) vs.length
          (fun k hk' => by
            obtain ⟨_, b, h1, h2, h3⟩ := ihF n.element _ vs[k] g ed (hread k hk') hed
            exact ⟨b, fun _ => ⟨h1, by rw [h2, hre], h3⟩⟩)
        have hlay : seqLayout ed.isFixed parts = seqLayout true parts ∧
            offsetsOk (headWidth (parts.map fun p => (ed.isFixed, p))) (parts.map fun p => (ed.isFixed, p)) = true := by
          by_cases h0 : vs.length = 0
          · have : parts = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [this, seqLayout_nil, seqLayout_nil]; exact ⟨rfl, rfl⟩
          · rw [(ihF n.element _ vs[0] g ed (hread 0 (by omega)) hed).1]
            exact ⟨rfl, offsetsOk_inline _ _ (by
              intro x hx; simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl)⟩
        have hsizes : ∀ x ∈ parts, x.size = en.sszSize := by
          intro x hx
          obtain ⟨k, hk1, rfl⟩ := List.mem_iff_getElem.mp hx
          exact (hpk k hk1 (by omega)).2.1
        refine ⟨by rw [hfx, if_neg (by rw [hkl]; decide)], seqLayout true parts, true, ?_, ?_, ?_⟩
        · have := hser vs parts (List.replicate vs.length true) hvl hpl (by simp) (fun k h₁ h₂ h₃ => by
            rw [List.getElem_replicate]; exact (hpk k h₂ h₁).1)
          rw [hlay.1, hlay.2, all_replicate_true] at this
          exact this
        · rw [seqLayout_true, foldl_concat_size en.sszSize parts _ hsizes]
          have hle := node_ssz_le D hN _ en hen hes
          have : parts.length * en.sszSize ≤ cnt * en.memSize := by
            rw [hpl, hvl]; exact Nat.mul_le_mul_left _ hle
          simp only [ByteArray.size_empty, Nat.zero_add]
          omega
        intro f hf ref b out ha hc
        obtain ⟨hw1, hw2⟩ := hwalk f ref b out ha hc
        rw [hw1, hw2, verdict_true]
        exact elems_fixed_ok D m hN r n.element en hen hes g ed hed a cnt vs hvl hread parts hpl
          (fun k h₁ h₂ => ⟨(hpk k h₁ h₂).1, (hpk k h₁ h₂).2.2⟩) f (by omega) out
      · cases hr
    · -- variable-size elements
      rename_i hes
      simp only [ne_eq, Decidable.not_not] at hes
      rw [Option.map_eq_some_iff] at hr
      obtain ⟨vs, hvs, rfl⟩ := hr
      obtain ⟨hvl, hall⟩ := ihS n.element a cap cnt vs hvs
      obtain ⟨parts, oks, hpl, hol, hsum, hel⟩ := hall g ed hed
      have hvar : 0 < vs.length → ed.isFixed = false := fun h => (hel 0 h (by omega) (by omega)).1
      have hlay : seqLayout ed.isFixed parts = seqLayout false parts ∧
          offsetsOk (headWidth (parts.map fun p => (ed.isFixed, p))) (parts.map fun p => (ed.isFixed, p)) =
            offsetsOk (4 * cnt) (parts.map fun p => (false, p)) := by
        by_cases h0 : vs.length = 0
        · have : parts = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [this, seqLayout_nil, seqLayout_nil]; exact ⟨rfl, rfl⟩
        · rw [hvar (by omega), hw_false, hpl]; exact ⟨rfl, rfl⟩
      refine ⟨?_, seqLayout false parts,
        offsetsOk (4 * cnt) (parts.map fun p => (false, p)) && oks.all id, ?_, ?_, ?_⟩
      · rw [hfx]
        split
        · rename_i h
          apply hvar
          have := hne i (node_lt hn) n hn h
          have hc : cnt = n.length := by
            exact Classical.byContradiction fun hc => hvlen ⟨h, hc⟩
          omega
        · rfl
      · have := hser vs parts oks hvl (by omega) (by omega) (fun k h₁ h₂ h₃ => (hel k h₁ h₂ h₃).2.1)
        rw [hlay.1, hlay.2] at this
        exact this
      · rw [seqLayout_false_size]
        have := sum_add7 parts
        omega
      intro f hf ref b out ha hc
      obtain ⟨hw1, hw2⟩ := hwalk f ref b out ha hc
      rw [hw1, hw2]
      refine ⟨?_, ?_⟩
      · apply elems_var D m _ _ _ _ _ parts (by omega) (by rw [hre]; exact hes)
        intro k hk1 o
        exact ((hel k (by omega) (by omega) (by omega)).2.2 f (by omega) o).1
      · apply elemsC_var D m _ _ _ _ _ parts oks (by omega) (by omega) (by rw [hre]; exact hes)
        intro k hk1 o
        exact ((hel k (by omega) (by omega) (by omega)).2.2 f (by omega) o).2
  split at hr
  · -- Container
    rename_i hbl hbt' hlv hk
    split at hr
    · rw [Option.map_eq_some_iff] at hr
      obtain ⟨⟨x, s⟩, hx, rfl⟩ := hr
      obtain ⟨_, hsc, hnest⟩ := ihN i a cap x s hx
      obtain ⟨hfix, bytes, ok, hser, hsz, hbytes⟩ := hnest (g + 1) d hd0
      refine ⟨hfix, bytes, ok, hser, by omega, ?_⟩
      intro f hf ref b out ha hc
      obtain ⟨h1, h2⟩ := hbytes (f + 1) (by omega) out
      have e1 : encWalk D m (f + 1) i ⟨a, a, formNested⟩ out = encFields D (encWalk D m f) n a out := by
        simp [encWalk, encStep, hrec, hk, show formNested ≠ formPlace by decide]
      have e2 : encWalkC D m (f + 1) i ⟨a, a, formNested⟩ out = encFieldsC D (encWalkC D m f) n a out := by
        simp [encWalkC, encStepC, hrec, hk, show formNested ≠ formPlace by decide]
      rw [part_unfold, partC_unfold, hrec, if_pos hk, if_pos hk, ← ha, ← e1, ← e2]
      exact ⟨h1, h2⟩
    · cases hr
  · cases hr

end Ssz.Proofs.Reference.EncodeComposes
