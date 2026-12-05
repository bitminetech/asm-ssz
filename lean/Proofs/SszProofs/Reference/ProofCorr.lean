import SszProofs.Reference.ProofEth

/-!
EthLib's `nodeRoot` of one generalized index of a value is the node that
`nodeLevel` reaches on a level that corresponds to the value (`Corr`), refusals
included.
-/
namespace Ssz.Proofs.Reference.ProofCorr

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.ProofNode Ssz.Proofs.Reference.ProofEth

theorem nodeRootAt_unfold (B : Nat) (d : Desc) (v : Value) (j t : Nat) (leaves : Leaves) (cap : Nat)
    (mix : Option ByteArray) (hl : merkleLayout d v = .ok ⟨leaves, some cap, mix⟩) (hj : 2 ≤ j)
    (ht : Nat.log2 j = t) :
    nodeRootAt (B + 1) d v j =
      match mix with
      | some w =>
        if gindexBit j (t - 1) then (if t - 1 ≠ 0 then .error .pathIntoMixin else .ok w)
        else boundedNode B ⟨leaves, some cap, mix⟩ j (t - 1) 0 cap
      | none => boundedNode B ⟨leaves, some cap, mix⟩ j t 0 cap := by
  rw [nodeRootAt]
  have h1 : ¬ j < 1 := by omega
  have h2 : (j == 1) = false := by simp; omega
  have hlen : gindexLength j = .ok t := by
    unfold gindexLength gindexDepth
    have : Nat.log2 j ≠ 0 := by
      intro h0; rw [Nat.log2_eq_iff (by omega)] at h0; omega
    simp [h1, ht, bind, Except.bind]
    omega
  simp only [h1, h2, if_false, hl, hlen, bind, Except.bind, Option.isSome, pure, Except.pure]
  cases mix with
  | none => simp
  | some w =>
    simp only [if_true, Bool.false_eq_true, if_false]
    by_cases hb : gindexBit j (t - 1) = true
    · simp only [hb, if_true]
      by_cases h0 : t - 1 = 0
      · simp [h0]
      · simp [h0, throw, throwThe, MonadExceptOf.throw]
    · simp only [hb, if_false, Bool.false_eq_true]

theorem boundedNode_inside (B : Nat) (layout : MerkleLayout) (j dep cap : Nat) (full : Array ByteArray)
    (hrange : ∀ start stop, layoutChunksAt B layout start (some stop) = .ok (full.extract start stop))
    (hdep : dep ≤ depthFor cap) :
    boundedNode B layout j dep 0 cap =
      .ok (subtreeAt full (depthFor cap - dep) ((j % 2 ^ dep) * 2 ^ (depthFor cap - dep))) := by
  rw [boundedNode]
  have hspan : nextPow2 cap >>> dep = 2 ^ (depthFor cap - dep) := by
    rw [nextPow2, Nat.shiftRight_eq_div_pow, Nat.pow_div hdep (by decide)]
  simp only [nextPow2, Nat.log2_two_pow, hdep, if_true, gindexBelow, Nat.zero_add]
  rw [show 2 ^ depthFor cap >>> dep = 2 ^ (depthFor cap - dep) from hspan]
  simp only [bind, Except.bind]
  rw [hrange]
  simp only [merkleizeBoundedUnchecked, merkleizeBoundedUncheckedM, ExceptT.run]
  have hsize : ∀ S W : Nat, (full.extract S (S + W)).size ≤ W := by
    intro S W; rw [Array.size_extract, Nat.min_def]; split <;> omega
  rw [if_neg (Nat.not_lt.mpr (hsize _ _)), depthFor_two_pow]
  have hx := subtreeAt_extract full (j % 2 ^ dep * 2 ^ (depthFor cap - dep)) (2 ^ (depthFor cap - dep))
    (depthFor cap - dep) 0 (by simp)
  rw [Nat.add_zero] at hx
  rw [← hx]
  rfl

theorem boundedNode_below (B : Nat) (leaves : Leaves) (lim : Option Nat) (mix : Option ByteArray)
    (j dep cap : Nat) (hdep : depthFor cap < dep) :
    boundedNode B ⟨leaves, lim, mix⟩ j dep 0 cap =
      match leaves with
      | .packed _ => .error .pathIntoPacked
      | .nested values =>
        match values[(j >>> (dep - depthFor cap)) % 2 ^ depthFor cap]? with
        | some (some (s, v)) => nodeRootAt B s v (gindexRebase j (dep - depthFor cap))
        | _ => .error .pathIntoGap := by
  rw [boundedNode]
  simp only [nextPow2, Nat.log2_two_pow, Nat.not_le.mpr hdep, if_false, gindexBelow, Nat.zero_add]
  cases leaves with
  | packed c => rfl
  | nested values => rfl

/-- One level: EthLib's bounded node and the L0 node walk agree, given the chunks of
the level and the agreement below its leaves. -/
theorem tree_step (D : Descriptor) (m : Memory) (L : Level) (leaves : Leaves) (cap : Nat)
    (mix : Option ByteArray) (full : Array ByteArray) (B f : Nat)
    (hdepth : L.depth = depthFor cap) (hcount : L.count = full.size)
    (hleaf : ∀ k (h : k < full.size), leafRoot D m (valueFuel D) L k = full[k])
    (hrange : ∀ start stop, layoutChunksAt B ⟨leaves, some cap, mix⟩ start (some stop) = .ok (full.extract start stop))
    (hbelow : ∀ j below, 1 ≤ below → ∀ lo, lo < 2 ^ depthFor cap →
      withCodes (match leaves with
        | .packed _ => (.error .pathIntoPacked : Except Err ByteArray)
        | .nested values =>
          match values[lo]? with
          | some (some (s, v)) => nodeRootAt B s v (gindexRebase j below)
          | _ => .error .pathIntoGap) = nodeTree D m f L j below lo 0)
    (j dep : Nat) :
    withCodes (boundedNode B ⟨leaves, some cap, mix⟩ j dep 0 cap) = nodeTree D m f L j dep 0 L.depth := by
  rw [hdepth]
  by_cases hd : dep ≤ depthFor cap
  · rw [boundedNode_inside B _ j dep cap full hrange hd, nodeTree_inside D m f L j dep 0 _ hd, Nat.zero_add]
    have := subtreeRoot_eq_subtreeAt D m (valueFuel D) L full hcount
      (fun k hk => by rw [hleaf k hk]; simp [padded, hk]) (depthFor cap - dep) (j % 2 ^ dep * 2 ^ (depthFor cap - dep))
    rw [this]; rfl
  · rw [boundedNode_below B leaves (some cap) mix j dep cap (by omega),
      nodeTree_below D m f L j (depthFor cap) 0 dep (by omega), Nat.zero_add]
    exact hbelow j _ (by omega) _ (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem codeOf_mixin : codeOf .pathIntoMixin = Status.PATH_INTO_MIXIN := rfl
theorem codeOf_packed : codeOf .pathIntoPacked = Status.PATH_INTO_PACKED := rfl
theorem codeOf_gap : codeOf .pathIntoGap = Status.PATH_INTO_GAP := rfl

/-- One level with its mixed-in word: EthLib's `nodeRootAt` and `nodeLevel` agree. -/
theorem level_step (D : Descriptor) (m : Memory) (L : Level) (d : Desc) (v : Value) (leaves : Leaves)
    (cap : Nat) (mix : Option ByteArray) (full : Array ByteArray) (B f : Nat)
    (hl : merkleLayout d v = .ok ⟨leaves, some cap, mix⟩) (hmix : MixOk L mix)
    (hdepth : L.depth = depthFor cap) (hcount : L.count = full.size)
    (hleaf : ∀ k (h : k < full.size), leafRoot D m (valueFuel D) L k = full[k])
    (hrange : ∀ start stop, layoutChunksAt B ⟨leaves, some cap, mix⟩ start (some stop) = .ok (full.extract start stop))
    (hbelow : ∀ j below, 1 ≤ below → ∀ lo, lo < 2 ^ depthFor cap →
      withCodes (match leaves with
        | .packed _ => (.error .pathIntoPacked : Except Err ByteArray)
        | .nested values =>
          match values[lo]? with
          | some (some (s, v)) => nodeRootAt B s v (gindexRebase j below)
          | _ => .error .pathIntoGap) = nodeTree D m f L j below lo 0)
    (j t : Nat) (hj : 2 ≤ j) (ht : Nat.log2 j = t) :
    withCodes (nodeRootAt (B + 1) d v j) = nodeLevel D m f L j t := by
  have hts := tree_step D m L leaves cap mix full B f hdepth hcount hleaf hrange hbelow j
  rw [nodeRootAt_unfold B d v j t leaves cap mix hl hj ht, nodeLevel]
  cases mix with
  | none =>
    rw [if_neg hmix]
    exact hts t
  | some w =>
    obtain ⟨h1, rfl⟩ := hmix
    rw [if_pos h1]
    simp only
    have hb : gindexBit j (t - 1) = turnRight j (t - 1) := rfl
    rw [hb]
    split
    · split
      · rfl
      · rfl
    · exact hts (t - 1)

theorem rebase_log2 (j b : Nat) : Nat.log2 (gindexRebase j b) = b := by
  unfold gindexRebase gindexBelow
  rw [Nat.log2_eq_iff (by have := Nat.two_pow_pos b; omega)]
  have := Nat.mod_lt j (Nat.two_pow_pos b)
  rw [Nat.pow_succ]
  omega

theorem rebase_ge (j s : Nat) : 2 ≤ gindexRebase j (s + 1) := by
  unfold gindexRebase
  have := Nat.two_pow_pos s
  rw [Nat.pow_succ]
  omega

theorem rebase_agree (j b : Nat) : Agree (gindexRebase j b) j b := by
  intro i hi
  unfold gindexRebase gindexBelow
  rw [Nat.testBit_two_pow_add_gt hi, Nat.testBit_mod_two_pow]
  simp [hi]

/-- EthLib's `nodeRoot` at any index with turns, on a level that corresponds to the
value, is the node `nodeLevel` reaches, refusals as codes. -/
theorem node_corr (D : Descriptor) (m : Memory) :
    ∀ (L : Level) (d : Desc) (v : Value), Corr D m L d v →
      ∀ f B j t, 2 ≤ j → Nat.log2 j = t → d.nesting ≤ f → d.nesting ≤ B → d.nesting ≤ valueFuel D →
        withCodes (nodeRootAt B d v j) = nodeLevel D m f L j t := by
  intro L d v h
  induction h with
  | packed d v depth a len mixin length cap mix hl room hdepth hmix =>
    intro f B j t hj ht hf hB hvf
    have hp := MerkleSeq.nesting_pos d
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    apply level_step D m _ d v _ cap mix (packBytes (bytesAt m a len)) B' f hl hmix hdepth
      (by simp [packedLevel, MerklePacked.packBytes_bytesAt_size])
      (fun k hk => by
        rw [leafRoot_eq, if_pos (show (packedLevel depth a len mixin length).mode = modePacked from rfl)]
        exact packedChunk_eq m (packedLevel depth a len mixin length) k hk)
      (fun start stop => layoutChunksAt_packed_range _ _ _ _ _ _) _ j t hj ht
    intro j' below hb lo _
    obtain ⟨s, rfl⟩ : ∃ s, below = s + 1 := ⟨below - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [nodeTree, if_pos (show (packedLevel depth a len mixin length).mode = modePacked from rfl)]
    rfl
  | nested L d v pairs cap mix hl hmode hcount hdepth room hmix hnest hchild ih =>
    intro f B j t hj ht hf hB hvf
    have hp := MerkleSeq.nesting_pos d
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    let roots := (List.range pairs.length).map fun k => levelRoot D m (valueFuel D) (childLevel D m L k).1
    have hlen : roots.length = pairs.length := by simp [roots]
    have hroot : ∀ k (h₁ : k < pairs.length) (h₂ : k < roots.length),
        hashTreeRootAt B' pairs[k].1 pairs[k].2 = .ok roots[k] := by
      intro k h₁ h₂
      have hn := hnest k h₁
      have hpk := MerkleSeq.nesting_pos pairs[k].1
      obtain ⟨b'', hb''⟩ : ∃ b'', B' = b'' + 1 := ⟨B' - 1, by omega⟩
      obtain ⟨g, hg⟩ : ∃ g, valueFuel D = g + 1 := ⟨valueFuel D - 1, by unfold valueFuel; omega⟩
      rw [hb'']
      simp only [roots, List.getElem_map, List.getElem_range]
      rw [hg]
      exact MerkleLevels.corr_root D m _ _ _ (hchild k h₁) g b'' (by omega) (by omega)
    apply level_step D m L d v _ cap mix roots.toArray B' f hl hmix hdepth (by simp [hlen, hcount])
      (fun k hk => by
        rw [leafRoot_eq, if_neg hmode]
        simp [roots])
      (fun start stop => layoutChunksAt_nested_range _ _ _ _ roots hlen hroot start stop) _ j t hj ht
    intro j' below hb lo _
    obtain ⟨s, rfl⟩ : ∃ s, below = s + 1 := ⟨below - 1, by omega⟩
    by_cases hlo : lo < pairs.length
    · have hn := hnest lo hlo
      have hpk := MerkleSeq.nesting_pos pairs[lo].1
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [nodeTree, if_neg hmode, if_neg (by omega)]
      have hget : (pairs.map some)[lo]? = some (some pairs[lo]) := by simp [hlo]
      simp only [hget, List.get_eq_getElem]
      rw [ih lo hlo f' B' (gindexRebase j' (s + 1)) (s + 1) (rebase_ge j' s)
        (rebase_log2 j' (s + 1)) (by omega) (by omega) (by omega)]
      exact node_bits D m f' _ _ _ (s + 1) (by omega) (rebase_agree j' (s + 1))
    · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by
        cases pairs with
        | nil => simp at hcount; omega
        | cons x xs =>
          have childBound := hnest 0 (by simp)
          simp only [List.getElem_cons_zero] at childBound
          have childPositive := MerkleSeq.nesting_pos x.1
          omega⟩
      rw [nodeTree, if_neg hmode, if_pos (by omega)]
      have hget : (pairs.map some)[lo]? = none := by simp; omega
      simp only [hget]
      rfl

end Ssz.Proofs.Reference.ProofCorr
