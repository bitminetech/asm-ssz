import SszProofs.Reference.MerkleFixed

/-!
`MerkleComposes` for parts of variable-size types: one step of the induction
on reader fuel.
-/
namespace Ssz.Proofs.Reference.MerklePart

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleLevels
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerklePacked

/-- A sequence of nested values: roots of variable-size values, stepped by size headers. -/
theorem corr_seq_var (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat) (ihS : SeqOk D m r)
    (e : Nat) (en : TypeNode) (hen : D.node? e = some en) (g : Nat) (ed : Desc) (hed : D.desc g e = some ed)
    (d : Desc) (vs : List Value) (N depth a cap cnt mixin length : Nat) (mix : Option ByteArray)
    (hl : merkleLayout d (.seq vs) = sequenceLayout ed vs (some N) mix) (room : vs.length ≤ N)
    (hseq : readNestedSeq D m r e a cap cnt = some vs) (hs0 : en.sszSize = 0)
    (hmix : MixOk (packedLevel 0 0 0 mixin length) mix) (hdepth : depth = depthFor N)
    (hcap : N ≤ 2 ^ 63) (hnest : ed.nesting + 1 ≤ d.nesting) :
    Corr D m (elementsLevel D depth e a vs.length mixin length) d (.seq vs) := by
  have hbk : Descriptor.isBasicKind en.kind = false := by
    cases h : Descriptor.isBasicKind en.kind
    · rfl
    · exact absurd hs0 (basic_desc D hN g e en ed hen h hed).2.2.2
  have hbe : ed.isBasic = false := by rw [desc_isBasic D g e en ed hen hed, hbk]
  have hl' := hl.trans (sequenceLayout_nested ed vs N mix hbe)
  obtain ⟨_, hroots⟩ := ihS e a cap cnt vs hseq
  unfold elementsLevel
  simp only [hen, Option.getD_some, hs0, ne_eq, not_true_eq_false, false_and, if_false]
  apply Corr.nested _ d (.seq vs) (vs.map fun v => (ed, v)) N mix hl'
    (by exact (by decide : modeVariable ≠ modePacked)) (by exact (by decide : modeVariable ≠ modePositions))
    (by simp) (by simp [hdepth]) hcap (by simpa using room)
    (by exact hmix) (fun k hk => by simpa using hnest)
  intro k hk
  have hk' : k < vs.length := by simpa using hk
  rw [childLevel_variable D m _ e k rfl rfl (fun _ => rfl)]
  simp only [List.getElem_map]
  exact hroots g ed hed k hk'

/-- A progressive sequence of nested values: roots of variable-size values, on the spine. -/
theorem corr_seq_var_spine (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat) (ihS : SeqOk D m r)
    (e : Nat) (en : TypeNode) (hen : D.node? e = some en) (g : Nat) (ed : Desc) (hed : D.desc g e = some ed)
    (d : Desc) (vs : List Value) (depth a cap cnt mixin length : Nat) (mix : Option ByteArray)
    (hl : merkleLayout d (.seq vs) = sequenceLayout ed vs none mix)
    (hseq : readNestedSeq D m r e a cap cnt = some vs) (hs0 : en.sszSize = 0)
    (hmix : MixOk (packedLevel 0 0 0 mixin length) mix) (hdepth : depth = depthSpine)
    (hnest : ed.nesting + 1 ≤ d.nesting) :
    Corr D m (elementsLevel D depth e a vs.length mixin length) d (.seq vs) := by
  have hbk : Descriptor.isBasicKind en.kind = false := by
    cases h : Descriptor.isBasicKind en.kind
    · rfl
    · exact absurd hs0 (basic_desc D hN g e en ed hen h hed).2.2.2
  have hbe : ed.isBasic = false := by rw [desc_isBasic D g e en ed hen hed, hbk]
  have hl' := hl.trans (sequenceLayout_nested_none ed vs mix hbe)
  obtain ⟨_, hroots⟩ := ihS e a cap cnt vs hseq
  unfold elementsLevel
  simp only [hen, Option.getD_some, hs0, ne_eq, not_true_eq_false, false_and, if_false]
  apply Corr.nestedSpine _ d (.seq vs) (vs.map fun v => (ed, v)) mix hl'
    (by exact (by decide : modeVariable ≠ modePacked)) (by exact (by decide : modeVariable ≠ modePositions))
    (by simp) (by simp [hdepth]) (by exact hmix) (fun k hk => by simpa using hnest)
  intro k hk
  have hk' : k < vs.length := by simpa using hk
  rw [childLevel_variable D m _ e k rfl rfl (fun _ => rfl)]
  simp only [List.getElem_map]
  exact hroots g ed hed k hk'

theorem partLevel_eq (D : Descriptor) (depth i part count : Nat) (n : TypeNode) (hn : D.node? i = some n) :
    partLevel D depth i part count =
      if n.kind = kindContainer then fieldsLevel D depth i part
      else if n.kind = kindByteList then packedLevel depth part count 1 count
      else if n.kind = kindBitList then packedLevel depth part ((count + 7) / 8) 1 count
      else if n.kind = kindList then elementsLevel D depth n.element part count 1 count
      else elementsLevel D depth n.element part count 0 0 := by
  simp [partLevel, hn]

theorem basic_ssz_ne (D : Descriptor) (hN : AllValid D) (e : Nat) (en : TypeNode) (hen : D.node? e = some en)
    (hb : Descriptor.isBasicKind en.kind = true) : en.sszSize ≠ 0 := by
  have hv := hN e (node_lt hen)
  by_cases hu : en.kind = kindUint
  · have := node_uint hv hen hu; omega
  · have hk : en.kind = kindBoolean := by
      simp [Descriptor.isBasicKind] at hb; rcases hb with hb | hb
      · exact absurd hb hu
      · exact hb
    have := node_bool hv hen hk; omega

theorem readPart_succ (D : Descriptor) (m : Memory) (r i a cap cnt : Nat) (n : TypeNode)
    (hn : D.node? i = some n) :
    readPart D m (r + 1) i a cap cnt =
      if n.sszSize ≠ 0 then none
      else if n.kind = kindByteList then
        (if cnt ≤ n.length ∧ cnt ≤ cap then some (.bytes (bytesAt m a cnt)) else none)
      else if n.kind = kindBitList then
        (if cnt ≤ n.length ∧ (cnt + 7) / 8 ≤ cap ∧ paddingClear (bytesAt m a ((cnt + 7) / 8)) cnt = true then
          some (.bits (bitsOf (bytesAt m a ((cnt + 7) / 8)) cnt)) else none)
      else if n.kind = kindList ∨ n.kind = kindVector then
        (D.node? n.element).bind fun e =>
          if n.kind = kindList ∧ ¬cnt ≤ n.length then none
          else if n.kind = kindVector ∧ cnt ≠ n.length then none
          else if e.sszSize ≠ 0 then
            (if cnt * e.memSize ≤ cap then
              ((List.range cnt).mapM fun k => readFixed D m r n.element (a + k * e.memSize)).map .seq
            else none)
          else (readNestedSeq D m r n.element a cap cnt).map .seq
      else if n.kind = kindContainer then
        (if cnt = 1 then (readNested D m r i a cap).map Prod.fst else none)
      else none := by
  rw [readPart, hn]
  simp only [Option.bind_some, bind, pure]
  split; · rfl
  split; · split <;> rfl
  split; · split <;> rfl
  split
  · cases D.node? n.element with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      split; · rfl
      split; · rfl
      split
      · split
        · cases (List.range cnt).mapM (fun k => readFixed D m r n.element (a + k * e.memSize)) <;> rfl
        · rfl
      · cases readNestedSeq D m r n.element a cap cnt <;> rfl
  split
  · split
    · cases readNested D m r i a cap with
      | none => rfl
      | some x => rfl
    · rfl
  · rfl

theorem part_step (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat) (ihF : FixedOk D m r)
    (ihS : SeqOk D m r) (ihN : NestedOk D m r) : PartOk D m (r + 1) := by
  intro i a cap cnt v g d hr hd
  cases hn : D.node? i with
  | none => rw [readPart, hn] at hr; cases hr
  | some n =>
  have hv := hN i (node_lt hn)
  rw [readPart_succ D m r i a cap cnt n hn] at hr
  have hs : n.sszSize = 0 := by
    by_cases h0 : n.sszSize ≠ 0
    · rw [if_pos h0] at hr; cases hr
    · omega
  rw [if_neg (by omega)] at hr
  unfold depthOf
  rw [partLevel_eq D _ i a cnt n hn, hn, Option.getD_some]
  have hdg := hd
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  rw [desc_succ D g i n hn] at hd
  have hnu : n.kind ≠ kindUint := fun h => by have := (node_uint hv hn h).1; have := (node_uint hv hn h).2.2.2.1; omega
  have hnb : n.kind ≠ kindBoolean := fun h => by have := (node_bool hv hn h).1; omega
  have hnbv : n.kind ≠ kindByteVector := fun h => by
    have := (node_byteVector hv hn h).1
    have hd' := hd; rw [if_neg hnu, if_neg hnb, if_pos h] at hd'; cases hd'
    -- a valid byte vector type has length at least one only through EthLib; sizes agree here
    rw [hs] at this
    rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide),
      if_neg (by rw [h]; decide)] at hr
    cases hr
  have hnbt : n.kind ≠ kindBitVector := fun h => by
    rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide),
      if_neg (by rw [h]; decide)] at hr
    cases hr
  rw [if_neg hnu, if_neg hnb, if_neg hnbv] at hd
  by_cases hbl : n.kind = kindByteList
  · rw [if_pos hbl] at hr hd; cases hd
    rw [if_neg (by rw [hbl]; decide), if_pos hbl]
    split at hr
    · rename_i hc; cases hr
      have hle := chunks_le_of_kind hv hn (by rw [hbl]; decide) (by rw [hbl]; decide) (by rw [hbl]; decide)
      have hch := (node_byteList hv hn hbl).2
      rw [hch] at hle ⊢
      refine Corr.packed _ _ _ a cnt 1 cnt ((n.length + 31) / 32) (some (lengthWord cnt)) ?_
        (by rw [packBytes_bytesAt_size]; omega) rfl hle ⟨rfl, rfl⟩
      simp [merkleLayout, bytesAt_size, Nat.not_lt.mpr hc.1, bind, Except.bind, pure, Except.pure,
        MerkleLayout.packing, chunksForBytes]
    · cases hr
  rw [if_neg hbl] at hr hd
  rw [if_neg hnbt] at hd
  by_cases hbtl : n.kind = kindBitList
  · rw [if_pos hbtl] at hr hd; cases hd
    rw [if_neg (by rw [hbtl]; decide), if_neg (by rw [hbtl]; decide), if_pos hbtl]
    split at hr
    · rename_i hc; cases hr
      have hdata : (bytesAt m a ((cnt + 7) / 8)).size = (cnt + 7) / 8 := bytesAt_size _ _ _
      have hsize : (bitsOf (bytesAt m a ((cnt + 7) / 8)) cnt).size = cnt := by simp [bitsOf, unpackBits]
      have hpk : packedBits (bitsOf (bytesAt m a ((cnt + 7) / 8)) cnt) = packBytes (bytesAt m a ((cnt + 7) / 8)) := by
        unfold packedBits
        rw [hsize]
        exact congrArg packBytes (MerkleBits.packBits_unpack _ _ hdata hc.2.2)
      by_cases hsp : n.chunks = chunksSpine
      · rw [if_pos hsp]
        have hD : depthFor n.chunks = depthSpine := by rw [hsp]; exact depthFor_chunksSpine
        rw [hD]
        refine Corr.packedSpine _ _ _ a ((cnt + 7) / 8) 1 cnt (some (lengthWord cnt)) ?_ rfl ⟨rfl, rfl⟩
        simp only [merkleLayout, boundCheck, hsize, bind, Except.bind, pure, Except.pure,
          MerkleLayout.packing, hpk]
      · rw [if_neg hsp]
        have hch := (node_bitList hv hn hbtl).2 hsp
        have hle := valid_bounded hv hn hsp
        rw [hch] at hle ⊢
        refine Corr.packed _ _ _ a ((cnt + 7) / 8) 1 cnt ((n.length + 255) / 256) (some (lengthWord cnt)) ?_
          (by rw [packBytes_bytesAt_size]; omega) rfl hle ⟨rfl, rfl⟩
        simp only [merkleLayout, hsize, Nat.not_lt.mpr hc.1, if_false, bind, Except.bind, pure, Except.pure,
          MerkleLayout.packing, hpk, chunksForBits, bytesPerChunk]
        rfl
    · cases hr
  rw [if_neg hbtl] at hr hd
  by_cases hlv : n.kind = kindList ∨ n.kind = kindVector
  · rw [if_pos hlv] at hr
    simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨en, hen, hr⟩ := hr
    obtain ⟨en', ei, hen', hei, hc⟩ := node_seq hv hn hlv.symm
    rw [hen] at hen'; cases hen'
    split at hr; · cases hr
    rename_i hlist
    split at hr; · cases hr
    rename_i hvec
    have hcont : n.kind ≠ kindContainer := by rcases hlv with h | h <;> rw [h] <;> decide
    rw [if_neg hcont, if_neg hbl, if_neg hbtl]
    have hdesc : ∃ ed, D.desc g n.element = some ed ∧
        (n.kind = kindList → d = if n.chunks = chunksSpine then .progressiveList ed none else .list ed n.length) ∧
        (n.kind = kindVector → d = .vector ed n.length) := by
      by_cases hl : n.kind = kindList
      · rw [if_neg (by rw [hl]; decide), if_pos hl] at hd
        simp only [Option.map_eq_some_iff] at hd
        obtain ⟨ed, hed, rfl⟩ := hd
        exact ⟨ed, hed, fun _ => rfl, fun h => absurd (h.symm.trans hl) (by decide)⟩
      · have hv' : n.kind = kindVector := by omega
        rw [if_pos hv'] at hd
        simp only [Option.map_eq_some_iff] at hd
        obtain ⟨ed, hed, rfl⟩ := hd
        exact ⟨ed, hed, fun h => absurd h hl, fun _ => rfl⟩
    obtain ⟨ed, hed, hdl, hdv⟩ := hdesc
    by_cases hsp : n.chunks = chunksSpine
    · have hlk : n.kind = kindList := by
        rcases hlv with h | h
        · exact h
        · exact absurd hsp (ne_spine_of_kind hv hn (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide))
      have hdl' : d = .progressiveList ed none := by rw [hdl hlk, if_pos hsp]
      have hD : depthFor n.chunks = depthSpine := by rw [hsp]; exact depthFor_chunksSpine
      have hnest : ed.nesting + 1 = d.nesting := by rw [hdl']; rfl
      have hlayout : ∀ vs : List Value, merkleLayout d (.seq vs) =
          sequenceLayout ed vs none (some (lengthWord vs.length)) := by
        intro vs; rw [hdl']; exact layout_progressiveList ed vs
      rw [if_pos hlk]
      split at hr
      · rename_i hes
        split at hr
        · simp only [Option.map_eq_some_iff] at hr
          obtain ⟨vs, hvs, rfl⟩ := hr
          obtain ⟨hl, hget⟩ := option_mapM_spec _ _ vs hvs
          have hvlen : vs.length = cnt := by simpa using hl
          have hreads : ∀ k (h : k < vs.length), readFixed D m r n.element (a + k * en.memSize) = some vs[k] := by
            intro k hk
            have := hget k (by simpa [hvlen] using hk) hk
            simpa using this
          subst hvlen
          exact corr_seq_fixed_spine D m hN r ihF n.element en hen g ed hed d vs _ a 1 vs.length _
            (hlayout vs) hreads ⟨rfl, rfl⟩ hD (by omega)
        · cases hr
      · rename_i hes
        simp only [Option.map_eq_some_iff] at hr
        obtain ⟨vs, hseq, rfl⟩ := hr
        have hvlen : vs.length = cnt := (ihS _ _ _ _ _ hseq).1
        subst hvlen
        exact corr_seq_var_spine D m hN r ihS n.element en hen g ed hed d vs _ a cap vs.length 1 vs.length _
          (hlayout vs) hseq (by omega) ⟨rfl, rfl⟩ hD (by omega)
    have hdl' : n.kind = kindList → d = .list ed n.length := fun h => by rw [hdl h, if_neg hsp]
    have hlayout : ∀ vs : List Value, vs.length = cnt →
        (n.kind = kindList → merkleLayout d (.seq vs) =
          sequenceLayout ed vs (some n.length) (some (lengthWord vs.length))) ∧
        (n.kind = kindVector → merkleLayout d (.seq vs) = sequenceLayout ed vs (some n.length)) := by
      intro vs hvl
      constructor
      · intro hl; rw [hdl' hl]; exact layout_list ed n.length vs (by omega)
      · intro hv'; rw [hdv hv']; exact layout_vector ed n.length vs (by omega)
    have hnest : ed.nesting + 1 = d.nesting := by
      by_cases hl : n.kind = kindList
      · rw [hdl' hl]; rfl
      · rw [hdv (by omega)]; rfl
    split at hr
    · rename_i hes
      split at hr
      · simp only [Option.map_eq_some_iff] at hr
        obtain ⟨vs, hvs, rfl⟩ := hr
        obtain ⟨hl, hget⟩ := option_mapM_spec _ _ vs hvs
        have hvlen : vs.length = cnt := by simpa using hl
        have hform : n.chunks = (if Descriptor.isBasicKind en.kind then
            (n.length * en.sszSize + 31) / 32 else n.length) := by
          rw [hc hsp]
          by_cases hbk : Descriptor.isBasicKind en.kind = true
          · rw [if_pos hbk, if_pos hbk]
            obtain ⟨c, hcount⟩ : ∃ c, D.nodesCount = c + 1 := ⟨D.nodesCount - 1, by have := node_lt hen; omega⟩
            rw [hcount] at hei
            rw [basic_ssz (hN _ (node_lt hen)) hen hbk c ei hei]
          · rw [if_neg hbk, if_neg hbk]
        have hdepth : depthFor n.chunks = depthFor (if Descriptor.isBasicKind en.kind then
            (n.length * en.sszSize + 31) / 32 else n.length) := by rw [hform]
        have hcap : (if Descriptor.isBasicKind en.kind then
            (n.length * en.sszSize + 31) / 32 else n.length) ≤ 2 ^ 63 := by
          rw [← hform]; exact valid_bounded hv hn hsp
        have hreads : ∀ k (h : k < vs.length), readFixed D m r n.element (a + k * en.memSize) = some vs[k] := by
          intro k hk
          have := hget k (by simpa [hvlen] using hk) hk
          simpa using this
        subst hvlen
        by_cases hl : n.kind = kindList
        · rw [if_pos hl]
          exact corr_seq_fixed D m hN r ihF n.element en hen g ed hed d vs n.length _ a 1 vs.length _
            ((hlayout vs rfl).1 hl) (by omega) hreads ⟨rfl, rfl⟩ hdepth hcap (by omega)
        · rw [if_neg hl]
          exact corr_seq_fixed D m hN r ihF n.element en hen g ed hed d vs n.length _ a 0 0 none
            ((hlayout vs rfl).2 (by omega)) (by omega) hreads rfl
            hdepth hcap (by omega)
      · cases hr
    · rename_i hes
      simp only [Option.map_eq_some_iff] at hr
      obtain ⟨vs, hseq, rfl⟩ := hr
      have hvlen : vs.length = cnt := (ihS _ _ _ _ _ hseq).1
      have hbk : Descriptor.isBasicKind en.kind = false := by
        cases h : Descriptor.isBasicKind en.kind
        · rfl
        · exact absurd (basic_ssz_ne D hN _ en hen h) hes
      have hform : n.chunks = n.length := by rw [hc hsp, hbk]; rfl
      have hdepth : depthFor n.chunks = depthFor n.length := by rw [hform]
      have hcap : n.length ≤ 2 ^ 63 := by rw [← hform]; exact valid_bounded hv hn hsp
      subst hvlen
      by_cases hl : n.kind = kindList
      · rw [if_pos hl]
        exact corr_seq_var D m hN r ihS n.element en hen g ed hed d vs n.length _ a cap vs.length 1 vs.length _
          ((hlayout vs rfl).1 hl) (by omega) hseq (by omega) ⟨rfl, rfl⟩ hdepth hcap (by omega)
      · rw [if_neg hl]
        exact corr_seq_var D m hN r ihS n.element en hen g ed hed d vs n.length _ a cap vs.length 0 0 none
          ((hlayout vs rfl).2 (by omega)) (by omega) hseq (by omega) rfl
          hdepth hcap (by omega)
  rw [if_neg hlv] at hr
  by_cases hco : n.kind = kindContainer
  · rw [if_pos hco] at hr
    rw [if_pos hco]
    split at hr
    · simp only [Option.map_eq_some_iff] at hr
      obtain ⟨⟨v', s⟩, hrn, rfl⟩ := hr
      have := (ihN i a cap v' s hrn).2 (g + 1) d a hdg
      have hvl : valueLevel D m i ⟨a, a, formNested⟩ = fieldsLevel D (depthFor n.chunks) i a := by
        simp [valueLevel, hn, formNested, formPlace, hco]
      rwa [hvl] at this
    · cases hr
  · rw [if_neg hco] at hr; cases hr

end Ssz.Proofs.Reference.MerklePart
