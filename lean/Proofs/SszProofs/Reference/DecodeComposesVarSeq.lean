import SszProofs.Reference.DecodeComposesOffsets

/-!
`DecodeComposes`, labels 60 to 67: a vector or list of variable-size elements in a
part. The table checks (SCOPE_TOO_SMALL, TRUNCATED, FIRST_OFFSET for a vector;
SCOPE_TOO_SMALL, TRUNCATED, OFFSET_BELOW_TABLE, OFFSET_UNALIGNED, OFFSET_PAST_SCOPE,
LIMIT, TRUNCATED for a list), then `offset_table_spans`, then the bodies.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

theorem readOffsets_eq (m : Memory) (pos0 e rel count : Nat) :
    V010.readOffsets (dat m pos0 e) rel count =
      if rel + 4 * count ≤ e - pos0 then .ok (offs m (pos0 + rel) count) else .error Status.TRUNCATED := by
  unfold V010.readOffsets
  rw [read_eq]
  by_cases h : rel + 4 * count ≤ e - pos0
  · rw [if_pos h, if_pos h]
    dsimp only
    congr 1
    unfold offs
    apply List.map_congr_left
    intro k hk
    have hk' : k < count := List.mem_range.mp hk
    rw [readUint_bytesAt m _ _ 4 (4 * k) (by omega)]
    rfl
  · rw [if_neg h, if_neg h]

theorem roundUp8_of_mod (x : Nat) (h : x % 8 = 0) : roundUp8 x = x := by
  unfold roundUp8; omega

/-- The common tail of a variable-size vector or list: the spans and the bodies. -/
theorem var_tail (hW : WalkOk D m e pos0 F) (hN : MerkleSeq.AllValid D) {i : Nat} {n : TypeNode}
    (hn : D.node? i = some n) (hkind : n.kind = kindVector ∨ n.kind = kindList)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hew : ed.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (r b scope rel count : Nat) (st : DState) (hpos : st.pos = pos0 + rel) (hfit : rel + 4 * count ≤ e - pos0) :
    PRes D e pos0 i st
      (match V010.spans (offs m st.pos count) scope with
        | .error f => .error f
        | .ok ss => (V010.readElems ed (dat m pos0 e) (rel + 4 * count) ss).map fun (vs, p) => (Value.seq vs, p))
      (match checkOffsets m st.pos scope count with
        | .error c => .error c
        | .ok () => decNestedEntries m (decWalk D m e F) n.element st.pos scope count
            ({ st with pos := st.pos + 4 * count }.store (partRefWrite r st.next b count))) := by
  have hv := hN i (MerkleReaders.node_lt hn)
  obtain ⟨en, _, hen, _, _⟩ := node_seq hv hn hkind
  have hij : i < n.element := by
    obtain ⟨n', x, hn', _, _, _, _, _, _, _, hseq, _⟩ := hv
    rw [hn] at hn'; cases hn'
    exact (hseq hkind).1
  have hs0 : n.sszSize = 0 := by
    rcases hkind with hk | hk
    · obtain ⟨en', hen', _, hsz⟩ := EncodeComposes.vector_facts D hN i n hn hk
      rw [hen] at hen'; cases hen'
      rw [hsz, if_neg (by rw [← EncodeComposes.nodeRec_of hen]; simpa using hes)]
    · exact node_list hv hn hk
  have hj := MerkleReaders.node_lt hen
  rw [spans_eq]
  cases hc : checkOffsets m st.pos scope count with
  | error c => rfl
  | ok u =>
    simp only [Except.map]
    have hl := nested_loop hW n.element hj (by omega) g ed hd hew hes scope count st.pos (rel + 4 * count)
      ({ st with pos := st.pos + 4 * count }.store (partRefWrite r st.next b count))
      (by simp [DState.store, hpos]; omega) hfit
    cases hr2 : V010.readElems ed (dat m pos0 e) (rel + 4 * count) (spanList m st.pos scope count) with
    | error c => rw [hr2] at hl; simp only [LRes] at hl; rw [hl]; rfl
    | ok vq =>
      obtain ⟨vs, q⟩ := vq
      rw [hr2] at hl
      simp only
      obtain ⟨st2, h2, hp2, hql, hlen, hall, hnx⟩ := hl
      obtain ⟨imgs, himgs, hsum, h8⟩ := mapM_varImgs n.element vs hall
      refine ⟨st2, h2, hp2, hql, (Image.concat imgs, vs.length), fun G hG => ?_, ?_⟩
      · have hG' : 2 * (D.nodesCount - i) + 1 ≤ G := by
          have : (nodeRec D i).kind ≠ kindContainer := by
            rw [EncodeComposes.nodeRec_of hn]; rcases hkind with hk | hk <;> rw [hk] <;> decide
          rw [if_neg this] at hG; exact hG
        obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
        have hes' : en.sszSize = 0 := by rw [← EncodeComposes.nodeRec_of hen]; exact hes
        have hk2 : n.kind = kindList ∨ n.kind = kindVector := hkind.symm
        have kb : ¬n.kind = kindByteList := by rcases hkind with hk | hk <;> rw [hk] <;> decide
        have kl : ¬n.kind = kindBitList := by rcases hkind with hk | hk <;> rw [hk] <;> decide
        simp [partImage, hn, hs0, hk2, kb, kl, hen, hes', himgs G' (by omega)]
      · rw [hnx]
        simp only [DState.store]
        rw [concat_size, hsum, roundUp8_of_mod _ (by rw [← hsum]; exact h8)]

theorem vector_var (hW : WalkOk D m e pos0 F) (hN : MerkleSeq.AllValid D) {i : Nat} {n : TypeNode}
    (hn : D.node? i = some n) (hk : n.kind = kindVector)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hw : (Desc.vector ed n.length).wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (r b scope rel : Nat) (st : DState) (hpos : st.pos = pos0 + rel) (hrel : rel ≤ e - pos0) :
    PRes D e pos0 i st (V010.deser (.vector ed n.length) (dat m pos0 e) rel scope)
      (decElems D m (decWalk D m e F) n r b scope e st) := by
  obtain ⟨hl0, hew⟩ := wf_vector hw
  have hfix := desc_fixed D hN g n.element ed hd hew
  rw [hes] at hfix
  rw [V010.deser]
  simp only [hfix, szOf, if_true]
  unfold decElems
  rw [if_neg (show ¬(nodeRec D n.element).sszSize ≠ 0 from fun h => h hes),
    if_neg (show ¬(n.kind ≠ kindVector ∧ scope = 0) from fun h => h.1 hk)]
  unfold decVarEntries
  dsimp only
  rw [if_pos hk]
  by_cases h1 : scope < 4 * n.length
  · rw [if_pos (by omega : scope < n.length * 4), if_pos h1]; rfl
  rw [if_neg (by omega : ¬scope < n.length * 4), if_neg h1, readOffsets_eq]
  by_cases h2 : rel + 4 * n.length ≤ e - pos0
  · rw [if_pos h2, if_neg (by omega)]
    dsimp only
    obtain ⟨c, hc⟩ : ∃ c, n.length = c + 1 := ⟨n.length - 1, by omega⟩
    have hhead : (offs m (pos0 + rel) n.length).headD 0 = u32At m st.pos := by
      rw [hc, offs_succ, hpos]; rfl
    rw [hhead]
    by_cases h3 : u32At m st.pos = 4 * n.length
    · rw [if_neg (by omega), if_neg (by omega)]
      dsimp only
      rw [← hpos]
      exact var_tail hW hN hn (Or.inl hk) hF g ed hd hew hes r b scope rel n.length st hpos h2
    · rw [if_pos (by omega), if_pos h3]; rfl
  · rw [if_neg h2, if_pos (by omega)]; rfl

theorem list_var (hW : WalkOk D m e pos0 F) (hN : MerkleSeq.AllValid D) {i : Nat} {n : TypeNode}
    (hn : D.node? i = some n) (hk : n.kind = kindList)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hw : (Desc.list ed n.length).wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (r b scope rel : Nat) (st : DState) (hpos : st.pos = pos0 + rel) (hrel : rel ≤ e - pos0) :
    PRes D e pos0 i st (V010.deser (.list ed n.length) (dat m pos0 e) rel scope)
      (decElems D m (decWalk D m e F) n r b scope e st) := by
  have hew := wf_list hw
  have hfix := desc_fixed D hN g n.element ed hd hew
  rw [hes] at hfix
  have hv := hN i (MerkleReaders.node_lt hn)
  have hs0 := node_list hv hn hk
  obtain ⟨en, _, hen, _, _⟩ := node_seq hv hn (Or.inr hk)
  have hes' : en.sszSize = 0 := by rw [← EncodeComposes.nodeRec_of hen]; exact hes
  rw [V010.deser]
  unfold decElems
  rw [if_neg (show ¬(nodeRec D n.element).sszSize ≠ 0 from fun h => h hes)]
  by_cases h0 : scope = 0
  · rw [if_pos h0, if_pos ⟨by rw [hk]; decide, h0⟩]
    refine ⟨_, rfl, hpos, hrel, (Image.concat [], 0), fun G hG => ?_, by simp [DState.store, concat_size]; rfl⟩
    obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by split at hG <;> omega⟩
    simp [partImage, hn, hs0, hk, hen, hes', show ¬kindList = kindByteList by decide,
      show ¬kindList = kindBitList by decide]
  rw [if_neg h0, if_neg (show ¬(n.kind ≠ kindVector ∧ scope = 0) from fun h => h0 h.2)]
  simp only [hfix, szOf, if_true]
  unfold decVarEntries
  dsimp only
  rw [if_neg (show ¬n.kind = kindVector by rw [hk]; decide)]
  by_cases h1 : scope < 4
  · rw [if_pos h1, if_pos h1]; rfl
  rw [if_neg h1, if_neg h1, readOffsets_eq]
  by_cases h2 : rel + 4 * 1 ≤ e - pos0
  · rw [if_pos h2, if_neg (by omega)]
    dsimp only
    have hhead : (offs m (pos0 + rel) 1).headD 0 = u32At m st.pos := by
      rw [offs_succ, hpos]; rfl
    rw [hhead]
    by_cases h3 : u32At m st.pos < 4
    · rw [if_pos h3, if_pos h3]; rfl
    rw [if_neg h3, if_neg h3]
    by_cases h4 : u32At m st.pos % 4 ≠ 0
    · rw [if_pos h4, if_pos h4]; rfl
    rw [if_neg h4, if_neg h4]
    by_cases h5 : scope < u32At m st.pos
    · rw [if_pos h5, if_pos h5]; rfl
    rw [if_neg h5, if_neg h5]
    by_cases h6 : n.length < u32At m st.pos / 4
    · rw [if_pos h6, if_pos h6]; rfl
    rw [if_neg h6, if_neg h6, readOffsets_eq]
    by_cases h7 : rel + 4 + 4 * (u32At m st.pos / 4 - 1) ≤ e - pos0
    · rw [if_pos h7, if_neg (by omega)]
      dsimp only
      obtain ⟨c, hc⟩ : ∃ c, u32At m st.pos / 4 = c + 1 := ⟨u32At m st.pos / 4 - 1, by omega⟩
      have hof : u32At m st.pos :: offs m (pos0 + (rel + 4)) (u32At m st.pos / 4 - 1) =
          offs m st.pos (u32At m st.pos / 4) := by
        rw [hc, offs_succ, hpos, show c + 1 - 1 = c by omega, Nat.add_assoc]
      rw [hof, show rel + u32At m st.pos = rel + 4 * (u32At m st.pos / 4) by omega]
      exact var_tail hW hN hn (Or.inr hk) hF g ed hd hew hes r b scope rel _ st hpos (by omega)
    · rw [if_neg h7, if_pos (by omega)]; rfl
  · rw [if_neg h2, if_pos (by omega)]; rfl

end Ssz.Proofs.Reference.DecodeComposes
