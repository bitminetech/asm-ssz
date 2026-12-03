import SszProofs.Reference.DecodeStoresSeqFixed

/-!
Stores of a vector or list of variable-size elements in a part (labels 60 to 67): the
`PartRef`, then the nested entries from `cursor.next`, which realize the concatenated
nested images.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

/-- The common tail: the spans checked, the bodies read. -/
theorem stores_varTail (hW : WalkOk D m e pos0 F) (hS : SOk D m e pos0 F) (hN : MerkleSeq.AllValid D)
    {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hkind : n.kind = kindVector ∨ n.kind = kindList)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hew : ed.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    {r b scope rel count : Nat} {st st' : DState} {vs : List Value} {q : Nat}
    (hpos : st.pos = pos0 + rel) (hfit : rel + 4 * count ≤ e - pos0)
    (hv : V010.readElems ed (dat m pos0 e) (rel + 4 * count) (spanList m st.pos scope count) = .ok (vs, q))
    (hwk : decNestedEntries m (decWalk D m e F) n.element st.pos scope count
      ({ st with pos := st.pos + 4 * count }.store (partRefWrite r st.next b count)) = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ PStores D i r b st.next (.seq vs) ws := by
  have hv0 := hN i (MerkleReaders.node_lt hn)
  obtain ⟨en, _, hen, _, _⟩ := node_seq hv0 hn hkind
  have hij : i < n.element := by
    obtain ⟨n', x, hn', _, _, _, _, _, _, _, hseq, _⟩ := hv0
    rw [hn] at hn'; cases hn'
    exact (hseq hkind).1
  have hs0 : n.sszSize = 0 := by
    rcases hkind with hk | hk
    · obtain ⟨en', hen', _, hsz⟩ := EncodeComposes.vector_facts D hN i n hn hk
      rw [hen] at hen'; cases hen'
      rw [hsz, if_neg (by rw [← EncodeComposes.nodeRec_of hen]; simpa using hes)]
    · exact node_list hv0 hn hk
  have hj := MerkleReaders.node_lt hen
  have hes' : en.sszSize = 0 := by rw [← EncodeComposes.nodeRec_of hen]; exact hes
  have hp1 : ({ st with pos := st.pos + 4 * count }.store (partRefWrite r st.next b count)).pos =
      pos0 + (rel + 4 * count) := by simp [DState.store, hpos]; omega
  have hl := nested_loop hW n.element hj (by omega) g ed hd hew hes scope count st.pos (rel + 4 * count) _ hp1 hfit
  rw [hv, hwk] at hl
  obtain ⟨_, _, _, _, hlen, hall, _⟩ := hl
  obtain ⟨imgs, himgs, _, _⟩ := mapM_varImgs n.element vs hall
  have hall2 := mapM_all2 (fun G x => varImage D G n.element x) _ vs imgs himgs
  obtain ⟨ws, hws, hsr⟩ := nested_stores hW hS n.element hj (by omega) g ed hd hew hes scope count st.pos
    (rel + 4 * count) _ st' vs q hp1 hfit hv hwk
  refine ⟨[partRefWrite r st.next b count] ++ ws, by rw [hws]; simp [DState.store], fun pc hpc => ?_⟩
  rw [imgP_seq_split hn hkind.symm hs0 hen hij hj vs imgs
    (fun G hG => by rw [if_neg (by simpa using hes')]; exact himgs G hG) pc hpc]
  obtain ⟨g1, r1⟩ := hsr imgs hall2
  refine ⟨g1, realizes_congr (realizes_append (realizes_single r _) r1) (fun p => ?_)⟩
  unfold partAt
  rw [hlen]
  rfl

theorem stores_vectorVar (hW : WalkOk D m e pos0 F) (hS : SOk D m e pos0 F) (hN : MerkleSeq.AllValid D)
    {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindVector)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hw : (Desc.vector ed n.length).wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    {r b scope rel : Nat} {st st' : DState} {v : Value} {rel' : Nat} (hpos : st.pos = pos0 + rel)
    (hv : V010.deser (.vector ed n.length) (dat m pos0 e) rel scope = .ok (v, rel'))
    (hwk : decElems D m (decWalk D m e F) n r b scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ PStores D i r b st.next v ws := by
  obtain ⟨hl0, hew⟩ := wf_vector hw
  have hfix := desc_fixed D hN g n.element ed hd hew
  rw [hes] at hfix
  rw [V010.deser] at hv
  simp only [hfix, szOf, if_true] at hv
  unfold decElems at hwk
  rw [if_neg (show ¬(nodeRec D n.element).sszSize ≠ 0 from fun h => h hes),
    if_neg (show ¬(n.kind ≠ kindVector ∧ scope = 0) from fun h => h.1 hk)] at hwk
  unfold decVarEntries at hwk
  dsimp only at hwk
  rw [if_pos hk] at hwk
  by_cases h1 : scope < 4 * n.length
  · rw [if_pos (by omega : scope < n.length * 4)] at hv; cases hv
  rw [if_neg (by omega : ¬scope < n.length * 4), readOffsets_eq] at hv
  rw [if_neg h1] at hwk
  by_cases h2 : rel + 4 * n.length ≤ e - pos0
  · rw [if_pos h2] at hv
    rw [if_neg (by omega)] at hwk
    simp only at hv
    obtain ⟨c, hc⟩ : ∃ c, n.length = c + 1 := ⟨n.length - 1, by omega⟩
    have hhead : (offs m (pos0 + rel) n.length).headD 0 = u32At m st.pos := by
      rw [hc, offs_succ, hpos]; rfl
    rw [hhead] at hv
    by_cases h3 : u32At m st.pos = 4 * n.length
    · rw [if_neg (by omega)] at hv
      rw [if_neg (by omega)] at hwk
      simp only at hv hwk
      rw [← hpos, spans_eq] at hv
      cases hck : checkOffsets m st.pos scope n.length with
      | error c => rw [hck] at hwk; cases hwk
      | ok u =>
        rw [hck] at hv hwk
        simp only [Except.map] at hv hwk
        cases hr2 : V010.readElems ed (dat m pos0 e) (rel + 4 * n.length) (spanList m st.pos scope n.length) with
        | error c => rw [hr2] at hv; cases hv
        | ok vq =>
          obtain ⟨vs, q⟩ := vq
          rw [hr2] at hv
          simp only [Except.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          exact stores_varTail hW hS hN hn (Or.inl hk) hF g ed hd hew hes hpos h2 hr2 hwk
    · rw [if_pos (by omega)] at hv; cases hv
  · rw [if_neg h2] at hv; cases hv

theorem stores_listVar (hW : WalkOk D m e pos0 F) (hS : SOk D m e pos0 F) (hN : MerkleSeq.AllValid D)
    {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindList)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (g : Nat) (ed : Desc) (hd : D.desc g n.element = some ed)
    (hw : (Desc.list ed n.length).wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    {r b scope rel : Nat} {st st' : DState} {v : Value} {rel' : Nat} (hpos : st.pos = pos0 + rel)
    (hv : V010.deser (.list ed n.length) (dat m pos0 e) rel scope = .ok (v, rel'))
    (hwk : decElems D m (decWalk D m e F) n r b scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ PStores D i r b st.next v ws := by
  have hew := wf_list hw
  have hfix := desc_fixed D hN g n.element ed hd hew
  rw [hes] at hfix
  have hv0 := hN i (MerkleReaders.node_lt hn)
  have hs0 := node_list hv0 hn hk
  obtain ⟨en, _, hen, _, _⟩ := node_seq hv0 hn (Or.inr hk)
  have hij : i < n.element := by
    obtain ⟨n', x, hn', _, _, _, _, _, _, _, hseq, _⟩ := hv0
    rw [hn] at hn'; cases hn'
    exact (hseq (Or.inr hk)).1
  have hj := MerkleReaders.node_lt hen
  have hes' : en.sszSize = 0 := by rw [← EncodeComposes.nodeRec_of hen]; exact hes
  rw [V010.deser] at hv
  unfold decElems at hwk
  rw [if_neg (show ¬(nodeRec D n.element).sszSize ≠ 0 from fun h => h hes)] at hwk
  by_cases h0 : scope = 0
  · rw [if_pos h0] at hv
    rw [if_pos ⟨by rw [hk]; decide, h0⟩] at hwk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hv hwk
    obtain ⟨rfl, _⟩ := hv
    subst hwk
    refine ⟨[partRefWrite r st.next b 0], rfl, fun pc hpc => ?_⟩
    rw [imgP_seq_split hn (Or.inl hk) hs0 hen hij hj [] [] (fun G _ => by rw [if_neg (by simpa using hes')]; rfl)
      pc hpc]
    refine ⟨good_concat [] (by simp), realizes_congr (realizes_single r _) (fun p => ?_)⟩
    unfold partAt
    rw [concat_nil, imgT_zeros]
    rfl
  rw [if_neg h0] at hv
  rw [if_neg (show ¬(n.kind ≠ kindVector ∧ scope = 0) from fun h => h0 h.2)] at hwk
  simp only [hfix, szOf, if_true] at hv
  unfold decVarEntries at hwk
  dsimp only at hwk
  rw [if_neg (show ¬n.kind = kindVector by rw [hk]; decide)] at hwk
  by_cases h1 : scope < 4
  · rw [if_pos h1] at hv; cases hv
  rw [if_neg h1] at hv hwk
  rw [readOffsets_eq] at hv
  by_cases h2 : rel + 4 * 1 ≤ e - pos0
  · rw [if_pos h2] at hv
    rw [if_neg (by omega)] at hwk
    simp only at hv
    have hhead : (offs m (pos0 + rel) 1).headD 0 = u32At m st.pos := by
      rw [offs_succ, hpos]; rfl
    rw [hhead] at hv
    by_cases h3 : u32At m st.pos < 4
    · rw [if_pos h3] at hv; cases hv
    rw [if_neg h3] at hv hwk
    by_cases h4 : u32At m st.pos % 4 ≠ 0
    · rw [if_pos h4] at hv; cases hv
    rw [if_neg h4] at hv hwk
    by_cases h5 : scope < u32At m st.pos
    · rw [if_pos h5] at hv; cases hv
    rw [if_neg h5] at hv hwk
    by_cases h6 : n.length < u32At m st.pos / 4
    · rw [if_pos h6] at hv; cases hv
    rw [if_neg h6] at hv hwk
    rw [readOffsets_eq] at hv
    by_cases h7 : rel + 4 + 4 * (u32At m st.pos / 4 - 1) ≤ e - pos0
    · rw [if_pos h7] at hv
      rw [if_neg (by omega)] at hwk
      simp only at hv hwk
      obtain ⟨c, hc⟩ : ∃ c, u32At m st.pos / 4 = c + 1 := ⟨u32At m st.pos / 4 - 1, by omega⟩
      have hof : u32At m st.pos :: offs m (pos0 + (rel + 4)) (u32At m st.pos / 4 - 1) =
          offs m st.pos (u32At m st.pos / 4) := by
        rw [hc, offs_succ, hpos, show c + 1 - 1 = c by omega, Nat.add_assoc]
      rw [hof, show rel + u32At m st.pos = rel + 4 * (u32At m st.pos / 4) by omega, spans_eq] at hv
      cases hck : checkOffsets m st.pos scope (u32At m st.pos / 4) with
      | error c => rw [hck] at hwk; cases hwk
      | ok u =>
        rw [hck] at hv hwk
        simp only [Except.map] at hv hwk
        cases hr2 : V010.readElems ed (dat m pos0 e) (rel + 4 * (u32At m st.pos / 4))
            (spanList m st.pos scope (u32At m st.pos / 4)) with
        | error c => rw [hr2] at hv; cases hv
        | ok vq =>
          obtain ⟨vs, q⟩ := vq
          rw [hr2] at hv
          simp only [Except.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          exact stores_varTail hW hS hN hn (Or.inr hk) hF g ed hd hew hes hpos (by omega) hr2 hwk
    · rw [if_neg h7] at hv; cases hv
  · rw [if_neg h2] at hv; cases hv

end Ssz.Proofs.Reference.DecodeStores
