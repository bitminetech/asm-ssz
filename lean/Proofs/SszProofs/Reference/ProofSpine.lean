import SszProofs.Reference.ProofEth
import SszProofs.Progressive.Spine

/-!
EthLib's bounded node from a first leaf `lo` (the node a proof reaches below one level of a
progressive spine) is the node `nodeTree` reaches from `lo`. These are `boundedNode_inside`,
`boundedNode_below` and `tree_step` of `ProofCorr` with the first leaf `lo` in place of 0.
-/
namespace Ssz.Proofs.Reference.ProofSpine

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.ProofNode Ssz.Proofs.Reference.ProofEth

theorem boundedNode_inside_at (B : Nat) (layout : MerkleLayout) (j dep lo cap : Nat) (full : Array ByteArray)
    (hrange : ∀ start stop, layoutChunksAt B layout start (some stop) = .ok (full.extract start stop))
    (hdep : dep ≤ depthFor cap) :
    boundedNode B layout j dep lo cap =
      .ok (subtreeAt full (depthFor cap - dep) (lo + (j % 2 ^ dep) * 2 ^ (depthFor cap - dep))) := by
  rw [boundedNode]
  have hspan : nextPow2 cap >>> dep = 2 ^ (depthFor cap - dep) := by
    rw [nextPow2, Nat.shiftRight_eq_div_pow, Nat.pow_div hdep (by decide)]
  simp only [nextPow2, Nat.log2_two_pow, hdep, if_true, gindexBelow]
  rw [show 2 ^ depthFor cap >>> dep = 2 ^ (depthFor cap - dep) from hspan]
  simp only [bind, Except.bind]
  rw [hrange]
  simp only [merkleizeBoundedUnchecked, merkleizeBoundedUncheckedM, ExceptT.run]
  have hsize : ∀ S W : Nat, (full.extract S (S + W)).size ≤ W := by
    intro S W; rw [Array.size_extract, Nat.min_def]; split <;> omega
  rw [if_neg (Nat.not_lt.mpr (hsize _ _)), depthFor_two_pow]
  have hx := subtreeAt_extract full (lo + j % 2 ^ dep * 2 ^ (depthFor cap - dep)) (2 ^ (depthFor cap - dep))
    (depthFor cap - dep) 0 (by simp)
  rw [Nat.add_zero] at hx
  rw [← hx]
  rfl

theorem boundedNode_below_at (B : Nat) (leaves : Leaves) (lim : Option Nat) (mix : Option ByteArray)
    (j dep lo cap : Nat) (hdep : depthFor cap < dep) :
    boundedNode B ⟨leaves, lim, mix⟩ j dep lo cap =
      match leaves with
      | .packed _ => .error .pathIntoPacked
      | .nested values =>
        match values[lo + (j >>> (dep - depthFor cap)) % 2 ^ depthFor cap]? with
        | some (some (s, v)) => nodeRootAt B s v (gindexRebase j (dep - depthFor cap))
        | _ => .error .pathIntoGap := by
  rw [boundedNode]
  simp only [nextPow2, Nat.log2_two_pow, Nat.not_le.mpr hdep, if_false, gindexBelow]
  cases leaves with
  | packed c => rfl
  | nested values => rfl

/-- One bounded subtree of a level from its first leaf `lo`: EthLib's bounded node and the L0
node walk agree. -/
theorem tree_step_at (D : Descriptor) (m : Memory) (L : Level) (leaves : Leaves) (lim : Option Nat)
    (mix : Option ByteArray) (full : Array ByteArray) (B f cap lo : Nat)
    (hcount : L.count = full.size)
    (hleaf : ∀ k (h : k < full.size), leafRoot D m (valueFuel D) L k = full[k])
    (hrange : ∀ start stop, layoutChunksAt B ⟨leaves, lim, mix⟩ start (some stop) = .ok (full.extract start stop))
    (hbelow : ∀ j below, 1 ≤ below → ∀ leaf, lo ≤ leaf → leaf < lo + 2 ^ depthFor cap →
      withCodes (match leaves with
        | .packed _ => (.error .pathIntoPacked : Except Err ByteArray)
        | .nested values =>
          match values[leaf]? with
          | some (some (s, v)) => nodeRootAt B s v (gindexRebase j below)
          | _ => .error .pathIntoGap) = nodeTree D m f L j below leaf 0)
    (j dep : Nat) :
    withCodes (boundedNode B ⟨leaves, lim, mix⟩ j dep lo cap) = nodeTree D m f L j dep lo (depthFor cap) := by
  by_cases hd : dep ≤ depthFor cap
  · rw [boundedNode_inside_at B _ j dep lo cap full hrange hd, nodeTree_inside D m f L j dep lo _ hd]
    have := subtreeRoot_eq_subtreeAt D m (valueFuel D) L full hcount
      (fun k hk => by rw [hleaf k hk]; simp [padded, hk]) (depthFor cap - dep)
      (lo + j % 2 ^ dep * 2 ^ (depthFor cap - dep))
    rw [this]; rfl
  · rw [boundedNode_below_at B leaves lim mix j dep lo cap (by omega),
      nodeTree_below D m f L j (depthFor cap) lo dep (by omega)]
    exact hbelow j _ (by omega) _ (by omega) (by
      have := Nat.mod_lt (j >>> (dep - depthFor cap)) (Nat.two_pow_pos (depthFor cap)); omega)

/-- `depthFor (4^k) = 2k`. -/
theorem depthFor_pow4 (k : Nat) : depthFor (4 ^ k) = 2 * k := Ssz.Proofs.Progressive.depthFor_four_pow k

theorem spineWalk_zero (n j lo cap : Nat) :
    EthLib.Serialization.Ssz.spineWalk n j 0 lo cap = .ok ⟨0, lo, cap, false⟩ := by
  rw [EthLib.Serialization.Ssz.spineWalk]

theorem spineWalk_past (n j t lo cap : Nat) (h : n ≤ lo) :
    EthLib.Serialization.Ssz.spineWalk n j (t + 1) lo cap = .error .pathPastSpine := by
  rw [EthLib.Serialization.Ssz.spineWalk]
  simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem spineWalk_left (n j t lo cap : Nat) (h : lo < n) (hb : gindexBit j t = false) :
    EthLib.Serialization.Ssz.spineWalk n j (t + 1) lo cap = .ok ⟨t, lo, cap, true⟩ := by
  rw [EthLib.Serialization.Ssz.spineWalk]
  simp [show ¬ n ≤ lo by omega, hb, bind, Except.bind, pure, Except.pure]

theorem spineWalk_right (n j t lo cap : Nat) (h : lo < n) (hb : gindexBit j t = true) :
    EthLib.Serialization.Ssz.spineWalk n j (t + 1) lo cap =
      EthLib.Serialization.Ssz.spineWalk n j t (lo + cap) (cap * 4) := by
  rw [EthLib.Serialization.Ssz.spineWalk]
  simp [show ¬ n ≤ lo by omega, hb, bind, Except.bind, pure, Except.pure]

/-- EthLib's progressive root of the chunks from level `k` on is `spineWith` over leaves that read
the chunks. -/
theorem spine_bridge (leaf : Nat → ByteArray) (full : Array ByteArray)
    (hleaf : ∀ k (h : k < full.size), leaf k = full[k]) (k : Nat) :
    merkleizeProgressiveFrom (full.extract (spineLo k) full.size) (4 ^ k) =
      spineWith leaf full.size (spineLo k) (2 * k) := by
  rw [Ssz.Proofs.Progressive.spineWith_eq_progressiveRoot leaf full.size (full.size - spineLo k) k (Nat.le_refl _)]
  unfold merkleizeProgressiveFrom
  have hlog : Nat.log2 (4 ^ k) / 2 = k := by
    rw [(show 4 ^ k = 2 ^ (2 * k) by rw [Nat.pow_mul]; try rfl), Nat.log2_two_pow]; omega
  rw [hlog, MerkleProgressiveRoot.merkleizeProgressive_eq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [Array.toList_extract, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
      Array.getElem_toList]
    rw [hleaf (spineLo k + i) (by simp at h1; omega)]

/-- The hypotheses of one progressive level at fuel `f`: EthLib's layout of the value and the
leaves of the level agree (as `tree_step_at` needs them). -/
structure SpineLevel (D : Descriptor) (m : Memory) (L : Level) (B : Nat) (layout : MerkleLayout)
    (full : Array ByteArray) (f : Nat) : Prop where
  count : layout.leaves.count = L.count
  size : L.count = full.size
  leaf : ∀ k (h : k < full.size), leafRoot D m (valueFuel D) L k = full[k]
  range : ∀ start stop, layoutChunksAt B layout start (some stop) = .ok (full.extract start stop)
  rest : ∀ start, layoutChunksAt B layout start = .ok (full.extract start full.size)
  below : ∀ j below, 1 ≤ below → ∀ leaf,
    withCodes (match layout.leaves with
        | .packed _ => (.error .pathIntoPacked : Except Err ByteArray)
        | .nested values =>
          match values[leaf]? with
          | some (some (s, v)) => nodeRootAt B s v (gindexRebase j below)
          | _ => .error .pathIntoGap) = nodeTree D m f L j below leaf 0

theorem spine_node (D : Descriptor) (m : Memory) (L : Level) (B : Nat) (layout : MerkleLayout)
    (full : Array ByteArray) (f : Nat) (h : SpineLevel D m L B layout full f) (j : Nat) :
    ∀ t k, withCodes (progressiveNode B layout j t (spineLo k) (4 ^ k)) =
      nodeSpine D m f L j t (spineLo k) (2 * k) := by
  intro t
  induction t with
  | zero =>
    intro k
    rw [nodeSpine, progressiveNode, spineWalk_zero]
    simp only [bind, Except.bind, Bool.false_eq_true, if_false]
    rw [h.rest]
    simp only [pure, Except.pure, withCodes]
    rw [spine_bridge _ full h.leaf k, ← h.size]
    rfl
  | succ t ih =>
    intro k
    rw [nodeSpine, progressiveNode]
    have hgb : gindexBit j t = turnRight j t := rfl
    by_cases hc : L.count ≤ spineLo k
    · rw [spineWalk_past _ _ _ _ _ (by rw [h.count]; exact hc), if_pos hc]
      rfl
    · have hlt : spineLo k < layout.leaves.count := by rw [h.count]; omega
      rw [if_neg hc]
      by_cases hb : turnRight j t = true
      · rw [spineWalk_right _ _ _ _ _ hlt (by rw [hgb, hb]), if_pos hb]
        have e1 : spineLo k + 4 ^ k = spineLo (k + 1) := (spineLo_succ k).symm
        have e2 : 4 ^ k * 4 = 4 ^ (k + 1) := by rw [Nat.pow_succ]
        have e3 : 2 * k + 2 = 2 * (k + 1) := by omega
        have e4 : spineLo k + 2 ^ (2 * k) = spineLo (k + 1) := by rw [two_pow_two_mul]; exact e1
        have ih' := ih (k + 1)
        rw [progressiveNode] at ih'
        rw [e1, e2, e4, e3]
        exact ih'
      · have hb' : turnRight j t = false := by simpa using hb
        rw [spineWalk_left _ _ _ _ _ hlt (by rw [hgb, hb']), if_neg hb]
        simp only [bind, Except.bind, if_true]
        have := tree_step_at D m L layout.leaves layout.limit layout.mixin full B f (4 ^ k) (spineLo k) h.size
          h.leaf h.range (fun j' below hb1 leaf _ _ => h.below j' below hb1 leaf) j t
        rw [depthFor_pow4] at this
        exact this

/-- The word a level's mixin stands for matches the word EthLib's layout mixes in: none for a
level with no mixin, else the word `walkMixinWord` gives. -/
def MixWord (D : Descriptor) (L : Level) : Option ByteArray → Prop
  | none => L.mixin = mixinNone
  | some w => L.mixin ≠ mixinNone ∧ w = walkMixinWord D L

/-- `nodeRootAt` of a value whose layout is on a spine (no limit). -/
theorem nodeRootAt_unfold_none (B : Nat) (d : Desc) (v : Value) (j t : Nat) (leaves : Leaves)
    (mix : Option ByteArray) (hl : merkleLayout d v = .ok ⟨leaves, none, mix⟩) (hj : 2 ≤ j)
    (ht : Nat.log2 j = t) :
    nodeRootAt (B + 1) d v j =
      match mix with
      | some w =>
        if gindexBit j (t - 1) then (if t - 1 ≠ 0 then .error .pathIntoMixin else .ok w)
        else progressiveNode B ⟨leaves, none, mix⟩ j (t - 1) 0 1
      | none => progressiveNode B ⟨leaves, none, mix⟩ j t 0 1 := by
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
      · simp [h0]; rfl
    · simp only [hb, if_false, Bool.false_eq_true]

/-- One progressive level with its mixed-in word: EthLib's `nodeRootAt` and `nodeLevel` agree. -/
theorem level_step_spine (D : Descriptor) (m : Memory) (L : Level) (d : Desc) (v : Value) (leaves : Leaves)
    (mix : Option ByteArray) (full : Array ByteArray) (B f : Nat)
    (hl : merkleLayout d v = .ok ⟨leaves, none, mix⟩) (hmix : MixWord D L mix)
    (hdepth : L.depth = depthSpine) (hS : SpineLevel D m L B ⟨leaves, none, mix⟩ full f)
    (j t : Nat) (hj : 2 ≤ j) (ht : Nat.log2 j = t) :
    withCodes (nodeRootAt (B + 1) d v j) = nodeLevel D m f L j t := by
  rw [nodeRootAt_unfold_none B d v j t leaves mix hl hj ht, nodeLevel]
  have hts : ∀ t', withCodes (progressiveNode B ⟨leaves, none, mix⟩ j t' 0 1) = nodeData D m f L j t' := by
    intro t'
    rw [nodeData, if_pos hdepth]
    have := spine_node D m L B _ full f hS j t' 0
    simpa [spineLo] using this
  cases mix with
  | none =>
    rw [if_neg (by simp [MixWord] at hmix; simp [hmix])]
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

end Ssz.Proofs.Reference.ProofSpine
