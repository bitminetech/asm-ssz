import SszProofs.Reference.MerkleBase

/-!
What a valid `TypeNode` holds for each kind, read off the builder's numbers
(`Builder.info`), and the EthLib type of each kind (`Descriptor.desc`).
-/
namespace Ssz.Proofs.Reference.MerkleNodes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

variable {D : Descriptor} {i : Nat} {n : TypeNode}

theorem info_succ (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n) :
    Builder.info D (g + 1) i =
      if n.kind = kindBoolean then pure (Builder.finish 1 1 1 1 none [] [] [])
      else if n.kind = kindUint then
        if n.length ∈ [1, 4, 8, 32] then pure (Builder.finish n.length n.length (min n.length 8) 1 none [] [] [])
        else none
      else if n.kind = kindByteVector then
        pure (Builder.finish n.length n.length 1 (Builder.ceilDiv n.length 32) none [] [] [])
      else if n.kind = kindByteList then
        pure (Builder.finish 0 16 8 (Builder.ceilDiv n.length 32) none [] [] [])
      else if n.kind = kindBitVector then
        pure (Builder.finish (Builder.ceilDiv n.length 8) (Builder.ceilDiv n.length 8) 1
          (Builder.ceilDiv n.length 256) none [] [] [])
      else if n.kind = kindBitList then
        pure (Builder.finish 0 16 8 (if n.chunks = chunksSpine then chunksSpine else Builder.ceilDiv n.length 256)
          none [] [] [])
      else if n.kind = kindVector ∨ n.kind = kindList then do
        let en ← D.node? n.element
        let e ← Builder.info D g n.element
        let basic := Descriptor.isBasicKind en.kind
        let chunks :=
          if n.kind = kindList ∧ n.chunks = chunksSpine then chunksSpine
          else if basic then Builder.ceilDiv (n.length * e.ssz) 32 else n.length
        let works := if basic then [] else [e.work]
        if n.kind = kindVector ∧ e.ssz ≠ 0 then
          pure (Builder.finish (n.length * e.ssz) (n.length * e.mem) e.align chunks none works [e.levels] [])
        else pure (Builder.finish 0 16 8 chunks none works [e.levels] [])
      else if n.kind = kindContainer then do
        let fs ← D.fieldsOf n
        if fs.isEmpty then none else
        let infos ← fs.mapM fun f => Builder.info D g f.node
        let isVariable := infos.any fun f => f.ssz = 0
        let (records, at_, sszAt, largest) := Builder.containerFields isVariable infos
        let works := infos.map (·.work)
        let levels := infos.map (·.levels)
        let chunks := if n.chunks = chunksSpine then chunksSpine else fs.length
        let records := if n.chunks = chunksSpine then Builder.placeFlags records (fs.map TypeField.position)
          else records
        if isVariable then
          pure (Builder.finish 0 16 8 chunks (some (Builder.roundUp at_ 8)) works levels records)
        else pure (Builder.finish sszAt (Builder.roundUp at_ largest) largest chunks none works levels records)
      else none := by
  rw [Builder.info, hn]
  rfl

/-- The builder's numbers of a valid node. -/
theorem valid_info (hv : D.NodeValid i) (hn : D.node? i = some n) :
    ∃ info, Builder.info D (D.nodesCount + 1) i = some info ∧
      n.sszSize = info.ssz ∧ n.memSize = info.mem ∧ n.valueFixed = info.valueFixed ∧
      n.chunks = info.chunks := by
  obtain ⟨n', info, hn', hi, hs, hm, _, hvf, hc, _⟩ := hv
  rw [hn] at hn'
  cases hn'
  exact ⟨info, hi, hs, hm, hvf, hc⟩

theorem node_bool (hv : D.NodeValid i) (hn : D.node? i = some n) (hk : n.kind = kindBoolean) :
    n.sszSize = 1 ∧ n.memSize = 1 ∧ n.chunks = 1 := by
  obtain ⟨info, hi, hs, hm, _, hc⟩ := valid_info hv hn
  rw [info_succ D _ i n hn, if_pos hk] at hi
  cases hi
  exact ⟨hs, hm, hc⟩

theorem node_uint (hv : D.NodeValid i) (hn : D.node? i = some n) (hk : n.kind = kindUint) :
    n.sszSize = n.length ∧ n.memSize = n.length ∧ n.chunks = 1 ∧ 1 ≤ n.length ∧ n.length ≤ 32 := by
  obtain ⟨info, hi, hs, hm, _, hc⟩ := valid_info hv hn
  rw [info_succ D _ i n hn, if_neg (by rw [hk]; decide), if_pos hk] at hi
  split at hi
  · rename_i hl
    cases hi
    simp at hl
    refine ⟨hs, hm, hc, ?_, ?_⟩ <;> omega
  · cases hi

theorem kinds_ne : kindUint ≠ kindBoolean ∧ kindByteVector ≠ kindBoolean ∧ kindByteVector ≠ kindUint := by decide

theorem node_byteVector (hv : D.NodeValid i) (hn : D.node? i = some n) (hk : n.kind = kindByteVector) :
    n.sszSize = n.length ∧ n.memSize = n.length ∧ n.chunks = (n.length + 31) / 32 := by
  obtain ⟨info, hi, hs, hm, _, hc⟩ := valid_info hv hn
  rw [info_succ D _ i n hn, if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi
  cases hi
  exact ⟨hs, hm, hc⟩

theorem node_byteList (hv : D.NodeValid i) (hn : D.node? i = some n) (hk : n.kind = kindByteList) :
    n.sszSize = 0 ∧ n.chunks = (n.length + 31) / 32 := by
  obtain ⟨info, hi, hs, _, _, hc⟩ := valid_info hv hn
  rw [info_succ D _ i n hn, if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
    if_neg (by rw [hk]; decide), if_pos hk] at hi
  cases hi
  exact ⟨hs, hc⟩

theorem node_bitVector (hv : D.NodeValid i) (hn : D.node? i = some n) (hk : n.kind = kindBitVector) :
    n.sszSize = (n.length + 7) / 8 ∧ n.chunks = (n.length + 255) / 256 := by
  obtain ⟨info, hi, hs, _, _, hc⟩ := valid_info hv hn
  rw [info_succ D _ i n hn, if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
    if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi
  cases hi
  exact ⟨hs, hc⟩

theorem node_bitList (hv : D.NodeValid i) (hn : D.node? i = some n) (hk : n.kind = kindBitList) :
    n.sszSize = 0 ∧ (n.chunks ≠ chunksSpine → n.chunks = (n.length + 255) / 256) := by
  obtain ⟨info, hi, hs, _, _, hc⟩ := valid_info hv hn
  rw [info_succ D _ i n hn, if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
    if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
    if_pos hk] at hi
  cases hi
  refine ⟨hs, fun hsp => ?_⟩
  have h2 : n.chunks = (if n.chunks = chunksSpine then chunksSpine else Builder.ceilDiv n.length 256) := hc
  rw [if_neg hsp] at h2
  exact h2

theorem node_seq (hv : D.NodeValid i) (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList) :
    ∃ en e, D.node? n.element = some en ∧ Builder.info D D.nodesCount n.element = some e ∧
      (n.chunks ≠ chunksSpine →
        n.chunks = (if Descriptor.isBasicKind en.kind then (n.length * e.ssz + 31) / 32 else n.length)) := by
  obtain ⟨info, hi, _, _, _, hc⟩ := valid_info hv hn
  have h1 : n.kind ≠ kindBoolean := by rcases hk with hk | hk <;> rw [hk] <;> decide
  have h2 : n.kind ≠ kindUint := by rcases hk with hk | hk <;> rw [hk] <;> decide
  have h3 : n.kind ≠ kindByteVector := by rcases hk with hk | hk <;> rw [hk] <;> decide
  have h4 : n.kind ≠ kindByteList := by rcases hk with hk | hk <;> rw [hk] <;> decide
  have h5 : n.kind ≠ kindBitVector := by rcases hk with hk | hk <;> rw [hk] <;> decide
  have h6 : n.kind ≠ kindBitList := by rcases hk with hk | hk <;> rw [hk] <;> decide
  rw [info_succ D _ i n hn, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
    if_pos hk] at hi
  cases hen : D.node? n.element with
  | none => simp [hen, bind] at hi
  | some en =>
    cases he : Builder.info D D.nodesCount n.element with
    | none => simp [hen, he, bind] at hi
    | some e =>
      refine ⟨en, e, rfl, rfl, fun hsp => ?_⟩
      simp only [hen, he, bind, Option.bind_some] at hi
      have h7 : n.chunks = (if n.kind = kindList ∧ n.chunks = chunksSpine then chunksSpine
          else if Descriptor.isBasicKind en.kind then Builder.ceilDiv (n.length * e.ssz) 32 else n.length) := by
        split at hi <;> (cases hi; exact hc)
      rw [if_neg (fun h => hsp h.2)] at h7
      exact h7

/-- The builder's size of a basic node is its `ssz_size`. -/
theorem basic_ssz (hv : D.NodeValid i) (hn : D.node? i = some n) (hb : Descriptor.isBasicKind n.kind = true)
    (g : Nat) (e : Builder.Info) (he : Builder.info D (g + 1) i = some e) : e.ssz = n.sszSize := by
  rw [info_succ D _ i n hn] at he
  by_cases hk : n.kind = kindBoolean
  · rw [if_pos hk] at he; cases he; rw [(node_bool hv hn hk).1]; rfl
  · have hu : n.kind = kindUint := by
      simp [Descriptor.isBasicKind] at hb; rcases hb with hb | hb
      · exact hb
      · exact absurd hb hk
    rw [if_neg hk, if_pos hu] at he
    split at he
    · cases he; rw [(node_uint hv hn hu).1]; rfl
    · cases he

theorem fieldsOf_length (D : Descriptor) (n : TypeNode) (fs : List TypeField) (h : D.fieldsOf n = some fs) :
    fs.length = n.length := by
  have := (MerkleBase.option_mapM_spec _ _ fs h).1
  simpa using this

theorem node_container (hv : D.NodeValid i) (hn : D.node? i = some n) (hk : n.kind = kindContainer) :
    n.chunks ≠ chunksSpine → n.chunks = n.length := by
  intro hsp
  obtain ⟨info, hi, _, _, _, hc⟩ := valid_info hv hn
  rw [info_succ D _ i n hn] at hi
  simp only [hk, show ¬kindContainer = kindBoolean by decide, show ¬kindContainer = kindUint by decide,
    show ¬kindContainer = kindByteVector by decide, show ¬kindContainer = kindByteList by decide,
    show ¬kindContainer = kindBitVector by decide, show ¬kindContainer = kindBitList by decide,
    show ¬(kindContainer = kindVector ∨ kindContainer = kindList) by decide, if_false, if_true] at hi
  cases hfs : D.fieldsOf n with
  | none => simp [hfs, bind] at hi
  | some fs =>
    simp only [hfs, bind, Option.bind_some] at hi
    rw [hc]
    split at hi
    · cases hi
    · cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
      | none => simp [hinf] at hi
      | some infos =>
        simp only [hinf, Option.bind_some] at hi
        rw [← fieldsOf_length D n fs hfs]
        split at hi <;> (cases hi; first | rfl | exact if_neg hsp)

/-- The node facts that `NodeValid` states for the progressive shape and the bounded one. -/
theorem valid_spine_kind (hv : D.NodeValid i) (hn : D.node? i = some n) (hs : n.chunks = chunksSpine) :
    (n.kind = kindList ∧ n.length = 2 ^ 64 - 1) ∨ (n.kind = kindBitList ∧ n.length = 2 ^ 64 - 8) ∨
      n.kind = kindContainer := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, _, hsp, _⟩ := hv
  rw [hn] at hn'; cases hn'
  exact hsp hs

theorem ne_spine_of_kind (hv : D.NodeValid i) (hn : D.node? i = some n) (h1 : n.kind ≠ kindList)
    (h2 : n.kind ≠ kindBitList) (h3 : n.kind ≠ kindContainer) : n.chunks ≠ chunksSpine := by
  intro hs
  rcases valid_spine_kind hv hn hs with h | h | h
  · exact h1 h.1
  · exact h2 h.1
  · exact h3 h

theorem valid_bounded (hv : D.NodeValid i) (hn : D.node? i = some n) (hs : n.chunks ≠ chunksSpine) :
    n.chunks ≤ 2 ^ 63 := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, _, _, hb, _⟩ := hv
  rw [hn] at hn'; cases hn'
  exact hb hs

theorem chunks_le_of_kind (hv : D.NodeValid i) (hn : D.node? i = some n) (h1 : n.kind ≠ kindList)
    (h2 : n.kind ≠ kindBitList) (h3 : n.kind ≠ kindContainer) : n.chunks ≤ 2 ^ 63 :=
  valid_bounded hv hn (ne_spine_of_kind hv hn h1 h2 h3)

theorem node_list (hv : D.NodeValid i) (hn : D.node? i = some n) (hk : n.kind = kindList) : n.sszSize = 0 := by
  obtain ⟨info, hi, hs, _, _, _⟩ := valid_info hv hn
  rw [info_succ D _ i n hn] at hi
  simp only [hk, show ¬kindList = kindBoolean by decide, show ¬kindList = kindUint by decide,
    show ¬kindList = kindByteVector by decide, show ¬kindList = kindByteList by decide,
    show ¬kindList = kindBitVector by decide, show ¬kindList = kindBitList by decide,
    show (kindList = kindVector ∨ kindList = kindList) by decide, show ¬kindList = kindVector by decide,
    false_and, if_false, if_true] at hi
  cases hen : D.node? n.element with
  | none => simp [hen, bind] at hi
  | some en =>
    cases he : Builder.info D D.nodesCount n.element with
    | none => simp [hen, he, bind] at hi
    | some e =>
      simp only [hen, he, bind, Option.bind_some] at hi
      cases hi; rw [hs]; rfl

/-! ## The EthLib type of each kind -/

theorem desc_succ (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n) :
    D.desc (g + 1) i =
      if n.kind = kindUint then some (.uint n.length)
      else if n.kind = kindBoolean then some .bool
      else if n.kind = kindByteVector then some (.byteVector n.length)
      else if n.kind = kindByteList then some (.byteList n.length)
      else if n.kind = kindBitVector then some (.bitVector n.length)
      else if n.kind = kindBitList then
        some (if n.chunks = chunksSpine then .progressiveBitList none else .bitList n.length)
      else if n.kind = kindVector then (D.desc g n.element).map (fun e => .vector e n.length)
      else if n.kind = kindList then
        (D.desc g n.element).map (fun e => if n.chunks = chunksSpine then .progressiveList e none else .list e n.length)
      else if n.kind = kindContainer then
        (D.fieldsOf n).bind fun fs => (fs.mapM fun f => D.desc g f.node).map
          (fun ds => if n.chunks = chunksSpine then
            .progressiveContainer (Ssz.Reference.activeBits (fs.map TypeField.position)) (fieldNames n.length) ds
            else .container (fieldNames n.length) ds)
      else none := by
  rw [Descriptor.desc, hn]
  simp only [Option.bind_some, bind, pure]
  by_cases k1 : n.kind = kindUint
  · rw [if_pos k1, if_pos k1]; try rfl
  rw [if_neg k1, if_neg k1]
  by_cases k2 : n.kind = kindBoolean
  · rw [if_pos k2, if_pos k2]; try rfl
  rw [if_neg k2, if_neg k2]
  by_cases k3 : n.kind = kindByteVector
  · rw [if_pos k3, if_pos k3]; try rfl
  rw [if_neg k3, if_neg k3]
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4, if_pos k4]; try rfl
  rw [if_neg k4, if_neg k4]
  by_cases k5 : n.kind = kindBitVector
  · rw [if_pos k5, if_pos k5]; try rfl
  rw [if_neg k5, if_neg k5]
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6, if_pos k6]
    by_cases hc : n.chunks = chunksSpine
    · rw [if_pos hc, if_pos hc]; try rfl
    · rw [if_neg hc, if_neg hc]; try rfl
  rw [if_neg k6, if_neg k6]
  by_cases k7 : n.kind = kindVector
  · rw [if_pos k7, if_pos k7]
    cases D.desc g n.element <;> rfl
  rw [if_neg k7, if_neg k7]
  by_cases k8 : n.kind = kindList
  · rw [if_pos k8, if_pos k8]
    cases hd : D.desc g n.element with
    | none => rfl
    | some e =>
      by_cases hc : n.chunks = chunksSpine
      · simp only [hc, if_true, Option.bind_some, Option.map_some]; try rfl
      · simp only [hc, if_false, Option.bind_some, Option.map_some]; try rfl
  rw [if_neg k8, if_neg k8]
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9, if_pos k9]
    cases D.fieldsOf n with
    | none => rfl
    | some fs =>
      simp only [Option.bind_some]
      cases hm : fs.mapM (fun f => D.desc g f.node) with
      | none => rfl
      | some ds =>
        by_cases hc : n.chunks = chunksSpine
        · simp only [hc, if_true, Option.bind_some, Option.map_some]; try rfl
        · simp only [hc, if_false, Option.bind_some, Option.map_some]; try rfl
  · rw [if_neg k9, if_neg k9]

theorem desc_isBasic (D : Descriptor) (g j : Nat) (en : TypeNode) (ed : Desc) (hn : D.node? j = some en)
    (hd : D.desc g j = some ed) : ed.isBasic = Descriptor.isBasicKind en.kind := by
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
    rw [desc_succ D g j en hn] at hd
    unfold Descriptor.isBasicKind
    by_cases h1 : en.kind = kindUint
    · rw [if_pos h1] at hd; cases hd; simp [h1, Desc.isBasic]
    rw [if_neg h1] at hd
    by_cases h2 : en.kind = kindBoolean
    · rw [if_pos h2] at hd; cases hd; simp [h2, Desc.isBasic]
    rw [if_neg h2] at hd
    have hb : (en.kind == kindUint || en.kind == kindBoolean) = false := by simp [h1, h2]
    rw [hb]
    split at hd; · cases hd; rfl
    split at hd; · cases hd; rfl
    split at hd; · cases hd; rfl
    split at hd; · cases hd; split <;> rfl
    split at hd
    · simp only [Option.map_eq_some_iff] at hd; obtain ⟨_, _, rfl⟩ := hd; rfl
    split at hd
    · simp only [Option.map_eq_some_iff] at hd; obtain ⟨_, _, rfl⟩ := hd; split <;> rfl
    split at hd
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
      obtain ⟨_, _, _, _, rfl⟩ := hd; split <;> rfl
    · cases hd

end Ssz.Proofs.Reference.MerkleNodes
