import SszProofs.Reference.MerkleProgressiveContainer

/-!
`MerkleComposes` for in-place values of fixed-size types: one step of the
induction on reader fuel.
-/
namespace Ssz.Proofs.Reference.MerkleFixed

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleLevels
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerklePacked
  Ssz.Proofs.Reference.MerkleProgressiveContainer

theorem layout_container (names : List String) (ds : List Desc) (vs : List Value) (h : ds.length = vs.length) :
    merkleLayout (.container names ds) (.seq vs) = .ok ⟨.nested ((ds.zip vs).map some), some ds.length, none⟩ := by
  simp [merkleLayout, h, bind, Except.bind, pure, Except.pure, MerkleLayout.nesting]

theorem fieldsOf_get (D : Descriptor) (n : TypeNode) (fs : List TypeField) (h : D.fieldsOf n = some fs)
    (k : Nat) (hk : k < fs.length) : (D.field? (n.element + k)).getD default = fs[k] := by
  obtain ⟨hl, hget⟩ := option_mapM_spec _ _ fs h
  have := hget k (by rw [← hl]; exact hk) hk
  simp only [List.getElem_range] at this
  rw [this]; rfl

theorem fieldsLevel_count (D : Descriptor) (depth i start : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hsp : n.chunks ≠ chunksSpine) :
    fieldsLevel D depth i start = ⟨modeFields, n.length, D.nodeAddr i, start, 0, depth, 0, 0, 0, 0⟩ := by
  simp [fieldsLevel, hn, hsp]

/-- A container's level against EthLib's container layout, given each field's level. -/
theorem corr_container (D : Descriptor) (m : Memory) (i start : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hsp : n.chunks ≠ chunksSpine) (hcap : n.length ≤ 2 ^ 63)
    (fs : List TypeField) (hfs : D.fieldsOf n = some fs) (ds : List Desc) (vs : List Value)
    (hds : ds.length = fs.length) (hvs : vs.length = fs.length) (depth : Nat) (hdepth : depth = depthFor n.length)
    (hfield : ∀ k (h₁ : k < ds.length) (h₂ : k < vs.length) (h₃ : k < fs.length),
      Corr D m (valueLevel D m fs[k].node ⟨start + fs[k].memOffset, start, formPlace⟩) ds[k] vs[k]) :
    Corr D m (fieldsLevel D depth i start) (.container (fieldNames n.length) ds) (.seq vs) := by
  have hlen := fieldsOf_length D n fs hfs
  rw [fieldsLevel_count D depth i start n hn hsp]
  apply Corr.nested _ _ _ (ds.zip vs) ds.length none (layout_container _ ds vs (by omega))
    (by exact (by decide : modeFields ≠ modePacked)) (by exact (by decide : modeFields ≠ modePositions))
    (by simp; omega)
    (by show depth = depthFor ds.length; rw [hdepth, hds, hlen])
    (by rw [hds, hlen]; exact hcap)
    (by simp only [List.length_zip]; exact Nat.min_le_left _ _) (by exact rfl)
  · intro k hk
    have hk₁ : k < ds.length := by simp at hk; omega
    simp only [List.getElem_zip, Desc.nesting]
    have := MerkleSeq.deepest_le ds k hk₁
    omega
  · intro k hk
    have hk₁ : k < ds.length := by simp at hk; omega
    have hk₂ : k < vs.length := by simp at hk; omega
    have hk₃ : k < fs.length := by omega
    rw [childLevel_fields D m _ k rfl]
    simp only [nodeIndex_nodeAddr, hn, Option.getD_some]
    rw [fieldsOf_get D n fs hfs k hk₃]
    simp only [List.getElem_zip]
    exact hfield k hk₁ hk₂ hk₃

theorem valueLevel_place (D : Descriptor) (m : Memory) (i p q : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hs : n.sszSize ≠ 0) :
    valueLevel D m i ⟨p, q, formPlace⟩ =
      if n.kind = kindContainer then fieldsLevel D (depthFor n.chunks) i p
      else if n.kind = kindVector then elementsLevel D (depthFor n.chunks) n.element p n.length 0 0
      else packedLevel (depthFor n.chunks) p n.sszSize 0 0 := by
  simp [valueLevel, hn, hs]

theorem fixed_step (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat) (ihF : FixedOk D m r) :
    FixedOk D m (r + 1) := by
  intro i p v g d q hr hd
  cases hn : D.node? i with
  | none => rw [readFixed, hn] at hr; cases hr
  | some n =>
  have hv := hN i (node_lt hn)
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  rw [readFixed_succ D m r i p n hn] at hr
  rw [desc_succ D g i n hn] at hd
  have hs : n.sszSize ≠ 0 := by intro h0; rw [if_pos h0] at hr; cases hr
  rw [if_neg hs] at hr
  rw [valueLevel_place D m i p q n hn hs]
  by_cases hu : n.kind = kindUint
  · obtain ⟨hsz, _, hc, h1, h32⟩ := node_uint hv hn hu
    rw [if_pos hu] at hr hd; cases hr; cases hd
    rw [if_neg (by rw [hu]; decide), if_neg (by rw [hu]; decide), hsz, hc]
    refine Corr.packed _ _ _ p n.length 0 0 1 none ?_ (by rw [packBytes_bytesAt_size] <;> omega) rfl
      Nat.one_le_two_pow rfl
    simp only [merkleLayout, fixedLeaf, serialize_uint m p n.length, bind, Except.bind, pure, Except.pure,
      MerkleLayout.packing]
    rw [packBytes_bytesAt_size, show (n.length + 31) / 32 = 1 by omega]
  rw [if_neg hu] at hr hd
  by_cases hbo : n.kind = kindBoolean
  · obtain ⟨hsz, _, hc⟩ := node_bool hv hn hbo
    rw [if_pos hbo] at hr hd; cases hd
    rw [if_neg (by rw [hbo]; decide), if_neg (by rw [hbo]; decide), hsz, hc]
    have hser : ∃ bv, v = .bool bv ∧ byteAt m p = if bv then 1 else 0 := by
      by_cases h0 : byteAt m p = 0
      · rw [if_pos h0] at hr; cases hr; exact ⟨false, rfl, by simp [h0]⟩
      · rw [if_neg h0] at hr
        by_cases h1 : byteAt m p = 1
        · rw [if_pos h1] at hr; cases hr; exact ⟨true, rfl, by simp [h1]⟩
        · rw [if_neg h1] at hr; cases hr
    obtain ⟨bv, rfl, hbv⟩ := hser
    refine Corr.packed _ _ _ p 1 0 0 1 none ?_ (by rw [packBytes_bytesAt_size] <;> omega) rfl
      Nat.one_le_two_pow rfl
    simp only [merkleLayout, fixedLeaf, serialize_bool m p bv hbv, bind, Except.bind, pure, Except.pure,
      MerkleLayout.packing]
    rw [packBytes_bytesAt_size]
  rw [if_neg hbo] at hr hd
  by_cases hbv : n.kind = kindByteVector
  · obtain ⟨hsz, _, hc⟩ := node_byteVector hv hn hbv
    rw [if_pos hbv] at hr hd; cases hr; cases hd
    rw [if_neg (by rw [hbv]; decide), if_neg (by rw [hbv]; decide), hsz, hc]
    have hle := chunks_le_of_kind hv hn (by rw [hbv]; decide) (by rw [hbv]; decide) (by rw [hbv]; decide)
    rw [hc] at hle
    refine Corr.packed _ _ _ p n.length 0 0 ((n.length + 31) / 32) none ?_
      (by rw [packBytes_bytesAt_size] <;> exact Nat.le_refl _) rfl hle rfl
    simp [merkleLayout, bytesAt_size, bind, Except.bind, pure, Except.pure, MerkleLayout.packing,
      packBytes_bytesAt_size]
  rw [if_neg hbv] at hr hd
  have hbl : n.kind ≠ kindByteList := fun h => hs (node_byteList hv hn h).1
  have hbtl : n.kind ≠ kindBitList := fun h => hs (node_bitList hv hn h).1
  have hli : n.kind ≠ kindList := fun h => hs (node_list hv hn h)
  rw [if_neg hbl] at hd
  by_cases hbt : n.kind = kindBitVector
  · obtain ⟨hsz, hc⟩ := node_bitVector hv hn hbt
    rw [if_pos hbt] at hd; cases hd
    rw [if_pos hbt] at hr
    split at hr
    · rename_i hpad
      cases hr
      rw [if_neg (by rw [hbt]; decide), if_neg (by rw [hbt]; decide), hsz, hc]
      have hdata : (bytesAt m p ((n.length + 7) / 8)).size = (n.length + 7) / 8 := bytesAt_size _ _ _
      have hpk : packedBits (bitsOf (bytesAt m p ((n.length + 7) / 8)) n.length) =
          packBytes (bytesAt m p ((n.length + 7) / 8)) := by
        unfold packedBits bitsOf
        have : (unpackBits (bytesAt m p ((n.length + 7) / 8)) n.length).size = n.length := by
          simp [unpackBits]
        rw [this, MerkleBits.packBits_unpack _ _ hdata hpad]
      have hle := chunks_le_of_kind hv hn (by rw [hbt]; decide) (by rw [hbt]; decide) (by rw [hbt]; decide)
      rw [hc] at hle
      refine Corr.packed _ _ _ p ((n.length + 7) / 8) 0 0 ((n.length + 255) / 256) none ?_
        (by rw [packBytes_bytesAt_size]; omega) rfl hle rfl
      have hsize : (bitsOf (bytesAt m p ((n.length + 7) / 8)) n.length).size = n.length := by
        simp [bitsOf, unpackBits]
      simp only [merkleLayout, hsize, bne_self_eq_false, Bool.false_eq_true, if_false, bind, Except.bind,
        pure, Except.pure, MerkleLayout.packing, hpk, chunksForBits, bytesPerChunk]
      rfl
    · cases hr
  rw [if_neg hbt] at hr
  rw [if_neg hbt, if_neg hbtl] at hd
  by_cases hvec : n.kind = kindVector
  · rw [if_pos hvec] at hr hd
    rw [if_neg (by rw [hvec]; decide), if_pos hvec]
    simp only [Option.map_eq_some_iff] at hd
    obtain ⟨ed, hed, rfl⟩ := hd
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
    obtain ⟨en, hen, vs, hvs, rfl⟩ := hr
    obtain ⟨hl, hget⟩ := option_mapM_spec _ _ vs hvs
    have hlen : vs.length = n.length := by simpa using hl
    obtain ⟨en', ei, hen', hei, hc⟩ := node_seq hv hn (Or.inl hvec)
    rw [hen] at hen'; cases hen'
    have hle := chunks_le_of_kind hv hn (by rw [hvec]; decide) (by rw [hvec]; decide) (by rw [hvec]; decide)
    have hnsp : n.chunks ≠ chunksSpine :=
      ne_spine_of_kind hv hn (by rw [hvec]; decide) (by rw [hvec]; decide) (by rw [hvec]; decide)
    have hform : n.chunks = (if Descriptor.isBasicKind en.kind then
        (n.length * en.sszSize + 31) / 32 else n.length) := by
      rw [hc hnsp]
      by_cases hbk : Descriptor.isBasicKind en.kind = true
      · rw [if_pos hbk, if_pos hbk]
        obtain ⟨c, hcount⟩ : ∃ c, D.nodesCount = c + 1 := ⟨D.nodesCount - 1, by have := node_lt hen; omega⟩
        rw [hcount] at hei
        rw [basic_ssz (hN _ (node_lt hen)) hen hbk c ei hei]
      · rw [if_neg hbk, if_neg hbk]
    have hdepth : depthFor n.chunks = depthFor (if Descriptor.isBasicKind en.kind then
        (n.length * en.sszSize + 31) / 32 else n.length) := by rw [hform]
    have hcap : (if Descriptor.isBasicKind en.kind then
        (n.length * en.sszSize + 31) / 32 else n.length) ≤ 2 ^ 63 := by rw [← hform]; exact hle
    have := corr_seq_fixed D m hN r ihF n.element en hen g ed hed (.vector ed n.length) vs n.length
      (depthFor n.chunks) p 0 0 none (layout_vector ed n.length vs hlen) (by omega)
      (fun k hk => by
        have := hget k (by simpa [hlen] using hk) hk
        simpa using this)
      rfl hdepth hcap (by simp [Desc.nesting])
    rw [hlen] at this
    exact this
  rw [if_neg hvec] at hr hd
  rw [if_neg hli] at hd
  by_cases hco : n.kind = kindContainer
  · rw [if_pos hco] at hr hd
    rw [if_pos hco]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd hr
    obtain ⟨fs, hfs, ds, hds, rfl⟩ := hd
    obtain ⟨fs', hfs', vs, hvs, rfl⟩ := hr
    rw [hfs] at hfs'; cases hfs'
    obtain ⟨hdl, hdget⟩ := option_mapM_spec _ _ ds hds
    obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
    by_cases hsp : n.chunks = chunksSpine
    · rw [if_pos hsp]
      apply corr_pcontainer D m i p n hn hsp fs hfs (hv.positions hn hco hsp hfs)
        (hv.container_fields hn hco).1 ds vs hdl hvl (depthFor n.chunks)
        (by rw [hsp]; exact depthFor_chunksSpine)
      intro k h₁ h₂ h₃
      exact ihF _ _ _ g _ _ (hvget k h₃ h₂) (hdget k h₃ h₁)
    · rw [if_neg hsp]
      have hc := node_container hv hn hco hsp
      apply corr_container D m i p n hn hsp (by rw [← hc]; exact valid_bounded hv hn hsp) fs hfs ds vs
        hdl hvl (depthFor n.chunks) (by rw [hc])
      intro k h₁ h₂ h₃
      exact ihF _ _ _ g _ _ (hvget k h₃ h₂) (hdget k h₃ h₁)
  · rw [if_neg hco] at hr; cases hr

end Ssz.Proofs.Reference.MerkleFixed
