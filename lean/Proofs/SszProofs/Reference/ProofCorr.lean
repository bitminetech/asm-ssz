import SszProofs.Reference.ProofEth
import SszProofs.Reference.ProofSpine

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
    (hdepth : L.depth = depthFor cap) (hcap : cap ≤ 2 ^ 63) (hcount : L.count = full.size)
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
  have hnd : L.depth ≠ depthSpine := by rw [hdepth]; exact depthFor_ne_spine hcap
  have hts0 := tree_step D m L leaves cap mix full B f hdepth hcount hleaf hrange hbelow j
  have hts : ∀ t', withCodes (boundedNode B ⟨leaves, some cap, mix⟩ j t' 0 cap) = nodeData D m f L j t' := by
    intro t'
    rw [nodeData, if_neg hnd]
    exact hts0 t'
  rw [nodeRootAt_unfold B d v j t leaves cap mix hl hj ht, nodeLevel]
  cases mix with
  | none =>
    rw [if_neg (by have h0 : L.mixin = 0 := hmix; simp [mixinNone, h0])]
    dsimp only
    exact hts t
  | some w =>
    obtain ⟨h1, rfl⟩ := hmix
    rw [if_pos (show L.mixin ≠ mixinNone by rw [h1]; decide)]
    simp only
    have hw : walkMixinWord D L = lengthWord L.length := by
      unfold walkMixinWord; rw [if_pos (show L.mixin = mixinLength from h1)]
    have hb : gindexBit j (t - 1) = turnRight j (t - 1) := rfl
    rw [hb, hw]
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

theorem mixWord_ok (D : Descriptor) (L : Level) (mix : Option ByteArray) (h : MixOk L mix) :
    ProofSpine.MixWord D L mix := by
  cases mix with
  | none => exact h
  | some w =>
    obtain ⟨h1, rfl⟩ := h
    show L.mixin ≠ mixinNone ∧ lengthWord L.length = walkMixinWord D L
    refine ⟨by rw [h1]; decide, ?_⟩
    unfold walkMixinWord
    rw [if_pos (by rw [h1]; rfl)]

theorem mixWord_positions (D : Descriptor) (L : Level) (w : ByteArray)
    (h : L.mixin = 2 ∧ w = activeWordOf (D.positionsOf ((D.node? (D.nodeIndex L.a)).getD default))) :
    ProofSpine.MixWord D L (some w) := by
  obtain ⟨h2, rfl⟩ := h
  show L.mixin ≠ mixinNone ∧ _ = walkMixinWord D L
  refine ⟨by rw [h2]; decide, ?_⟩
  unfold walkMixinWord
  rw [if_neg (by rw [h2]; decide)]

/-- The root of a nested value whose level corresponds to it, at any budget of at least its nesting. -/
theorem root_of_corr (D : Descriptor) (m : Memory) (L' : Level) (d : Desc) (v : Value) (hc : Corr D m L' d v)
    (B : Nat) (hB : d.nesting ≤ B) (hvf : d.nesting ≤ valueFuel D) :
    hashTreeRootAt B d v = .ok (levelRoot D m (valueFuel D) L') := by
  have hp := MerkleSeq.nesting_pos d
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g, valueFuel D = g + 1 := ⟨valueFuel D - 1, by omega⟩
  rw [hg]
  exact MerkleLevels.corr_root D m _ _ _ hc g b (by omega) (by omega)

/-! ## Levels with one leaf per slot (values, and gaps of a progressive container) -/

/-- The leaves of the first `n` positions of a level. -/
def slotRoots (D : Descriptor) (m : Memory) (L : Level) (n : Nat) : Array ByteArray :=
  ((List.range n).map (leafRoot D m (valueFuel D) L)).toArray

theorem slotRoots_size (D : Descriptor) (m : Memory) (L : Level) (n : Nat) : (slotRoots D m L n).size = n := by
  simp [slotRoots]

theorem slotRoots_get (D : Descriptor) (m : Memory) (L : Level) (n k : Nat) (h : k < (slotRoots D m L n).size) :
    leafRoot D m (valueFuel D) L k = (slotRoots D m L n)[k] := by
  simp [slotRoots]

/-- EthLib's leaves of a nested layout are `slotRoots`. -/
theorem slotRoots_range (D : Descriptor) (m : Memory) (L : Level) (B' : Nat)
    (slots : List (Option (Desc × Value))) (limit : Option Nat) (mix : Option ByteArray)
    (hmode : L.mode ≠ modePacked)
    (hgap : ∀ k (h : k < slots.length), slots[k] = none → childGap D L k = true)
    (hfield : ∀ k (h : k < slots.length) p, slots[k] = some p → childGap D L k = false)
    (hroot : ∀ k (h : k < slots.length) p, slots[k] = some p →
      hashTreeRootAt B' p.1 p.2 = .ok (levelRoot D m (valueFuel D) (childLevel D m L k).1)) :
    (∀ start stop, layoutChunksAt B' ⟨.nested slots, limit, mix⟩ start (some stop) =
      .ok ((slotRoots D m L slots.length).extract start stop)) ∧
    (∀ start, layoutChunksAt B' ⟨.nested slots, limit, mix⟩ start =
      .ok ((slotRoots D m L slots.length).extract start (slotRoots D m L slots.length).size)) := by
  have hlen : ((List.range slots.length).map (leafRoot D m (valueFuel D) L)).length = slots.length := by simp
  have hnone : ∀ k (h₁ : k < slots.length)
      (h₂ : k < ((List.range slots.length).map (leafRoot D m (valueFuel D) L)).length), slots[k] = none →
      ((List.range slots.length).map (leafRoot D m (valueFuel D) L))[k] = zeroChunk := by
    intro k h₁ h₂ hk
    simp only [List.getElem_map, List.getElem_range]
    rw [leafRoot_eq, if_neg hmode, if_pos (hgap k h₁ hk)]
    rfl
  have hsome : ∀ k (h₁ : k < slots.length)
      (h₂ : k < ((List.range slots.length).map (leafRoot D m (valueFuel D) L)).length) p, slots[k] = some p →
      hashTreeRootAt B' p.1 p.2 = .ok ((List.range slots.length).map (leafRoot D m (valueFuel D) L))[k] := by
    intro k h₁ h₂ p hk
    simp only [List.getElem_map, List.getElem_range]
    rw [leafRoot_eq, if_neg hmode, if_neg (by simp [hfield k h₁ p hk])]
    exact hroot k h₁ p hk
  refine ⟨fun start stop => ?_, fun start => ?_⟩
  · rw [layoutChunksAt_slots_range B' slots limit mix _ hlen hnone hsome start (some stop)]
    try rfl
  · rw [layoutChunksAt_slots_range B' slots limit mix _ hlen hnone hsome start none]
    simp [slotRoots]

/-- A turn that goes below a leaf of a level with one leaf per slot. -/
theorem slots_below (D : Descriptor) (m : Memory) (L : Level) (d : Desc)
    (slots : List (Option (Desc × Value))) (B' f : Nat) (hmode : L.mode ≠ modePacked)
    (hcount : L.count = slots.length)
    (hnest : ∀ k (h : k < slots.length) p, slots[k] = some p → p.1.nesting + 1 ≤ d.nesting)
    (hgap : ∀ k (h : k < slots.length), slots[k] = none → childGap D L k = true)
    (hfield : ∀ k (h : k < slots.length) p, slots[k] = some p → childGap D L k = false)
    (hf : d.nesting ≤ f) (hB : d.nesting ≤ B' + 1) (hvf : d.nesting ≤ valueFuel D)
    (ih : ∀ k (h : k < slots.length) p, slots[k] = some p → ∀ f B j t, 2 ≤ j → Nat.log2 j = t →
      p.1.nesting ≤ f → p.1.nesting ≤ B → p.1.nesting ≤ valueFuel D →
      withCodes (nodeRootAt B p.1 p.2 j) = nodeLevel D m f (childLevel D m L k).1 j t) :
    ∀ j below, 1 ≤ below → ∀ lo,
      withCodes (match (Leaves.nested slots) with
        | .packed _ => (.error .pathIntoPacked : Except Err ByteArray)
        | .nested values =>
          match values[lo]? with
          | some (some (s, v)) => nodeRootAt B' s v (gindexRebase j below)
          | _ => .error .pathIntoGap) = nodeTree D m f L j below lo 0 := by
  intro j below hb lo
  have hp := MerkleSeq.nesting_pos d
  obtain ⟨s, rfl⟩ : ∃ s, below = s + 1 := ⟨below - 1, by omega⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  by_cases hlo : lo < slots.length
  · cases hs : slots[lo] with
    | none =>
      have hg := hgap lo hlo hs
      rw [nodeTree, if_neg hmode, if_neg (by omega), if_pos hg]
      have hget : slots[lo]? = some none := by simp [hlo, hs]
      simp only [hget]
      rfl
    | some p =>
      have hn := hnest lo hlo p hs
      have hfl := hfield lo hlo p hs
      rw [nodeTree, if_neg hmode, if_neg (by omega), if_neg (by simp [hfl])]
      have hget : slots[lo]? = some (some p) := by simp [hlo, hs]
      simp only [hget]
      rw [ih lo hlo p hs f' B' (gindexRebase j (s + 1)) (s + 1) (rebase_ge j s)
        (rebase_log2 j (s + 1)) (by omega) (by omega) (by omega)]
      exact node_bits D m f' _ _ _ (s + 1) (by omega) (rebase_agree j (s + 1))
  · rw [nodeTree, if_neg hmode, if_pos (by omega)]
    have hget : slots[lo]? = none := by simp; omega
    simp only [hget]
    rfl

/-- The facts about `pairs.map some` that `slots_below` and `slotRoots_range` take, from the facts
about the pairs. -/
theorem pairs_facts (D : Descriptor) (m : Memory) (L : Level) (d : Desc) (pairs : List (Desc × Value))
    (B' : Nat) (hmode2 : L.mode ≠ modePositions)
    (hnest : ∀ k (h : k < pairs.length), pairs[k].1.nesting + 1 ≤ d.nesting)
    (hchild : ∀ k (h : k < pairs.length), Corr D m (childLevel D m L k).1 pairs[k].1 pairs[k].2)
    (hB : d.nesting ≤ B' + 1) (hvf : d.nesting ≤ valueFuel D)
    (ih : ∀ k (h : k < pairs.length), ∀ f B j t, 2 ≤ j → Nat.log2 j = t →
      pairs[k].1.nesting ≤ f → pairs[k].1.nesting ≤ B → pairs[k].1.nesting ≤ valueFuel D →
      withCodes (nodeRootAt B pairs[k].1 pairs[k].2 j) = nodeLevel D m f (childLevel D m L k).1 j t) :
    (∀ k (h : k < (pairs.map some).length), (pairs.map some)[k] = none → childGap D L k = true) ∧
    (∀ k (h : k < (pairs.map some).length) p, (pairs.map some)[k] = some p → childGap D L k = false) ∧
    (∀ k (h : k < (pairs.map some).length) p, (pairs.map some)[k] = some p → p.1.nesting + 1 ≤ d.nesting) ∧
    (∀ k (h : k < (pairs.map some).length) p, (pairs.map some)[k] = some p →
      hashTreeRootAt B' p.1 p.2 = .ok (levelRoot D m (valueFuel D) (childLevel D m L k).1)) ∧
    (∀ k (h : k < (pairs.map some).length) p, (pairs.map some)[k] = some p → ∀ f B j t, 2 ≤ j →
      Nat.log2 j = t → p.1.nesting ≤ f → p.1.nesting ≤ B → p.1.nesting ≤ valueFuel D →
      withCodes (nodeRootAt B p.1 p.2 j) = nodeLevel D m f (childLevel D m L k).1 j t) := by
  have hk' : ∀ k, k < (pairs.map some).length → k < pairs.length := fun k h => by simpa using h
  have hp : ∀ k (h : k < (pairs.map some).length) p, (pairs.map some)[k] = some p → p = pairs[k]'(hk' k h) := by
    intro k h p hk
    simp at hk
    exact hk.symm
  refine ⟨fun k h hk => by simp at hk, fun k h p _ => childGap_of_ne D L k hmode2, ?_, ?_, ?_⟩
  · intro k h p hk
    obtain rfl := hp k h p hk
    exact hnest k (hk' k h)
  · intro k h p hk
    obtain rfl := hp k h p hk
    have := hnest k (hk' k h)
    exact root_of_corr D m _ _ _ (hchild k (hk' k h)) B' (by omega) (by omega)
  · intro k h p hk
    obtain rfl := hp k h p hk
    exact ih k (hk' k h)

/-- EthLib's `nodeRoot` at any index with turns, on a level that corresponds to the
value, is the node `nodeLevel` reaches, refusals as codes. -/
theorem node_corr (D : Descriptor) (m : Memory) :
    ∀ (L : Level) (d : Desc) (v : Value), Corr D m L d v →
      ∀ f B j t, 2 ≤ j → Nat.log2 j = t → d.nesting ≤ f → d.nesting ≤ B → d.nesting ≤ valueFuel D →
        withCodes (nodeRootAt B d v j) = nodeLevel D m f L j t := by
  intro L d v h
  induction h with
  | packed d v depth a len mixin length cap mix hl room hdepth hcap hmix =>
    intro f B j t hj ht hf hB hvf
    have hp := MerkleSeq.nesting_pos d
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    apply level_step D m _ d v _ cap mix (packBytes (bytesAt m a len)) B' f hl hmix hdepth hcap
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
  | nested L d v pairs cap mix hl hmode hmode2 hcount hdepth hcap room hmix hnest hchild ih =>
    intro f B j t hj ht hf hB hvf
    have hp := MerkleSeq.nesting_pos d
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    obtain ⟨hgap, hfield, hnest', hroot, ih'⟩ := pairs_facts D m L d pairs B' hmode2 hnest hchild hB hvf ih
    have hcount' : L.count = (pairs.map some).length := by simpa using hcount
    obtain ⟨hr1, _⟩ := slotRoots_range D m L B' (pairs.map some) (some cap) mix hmode hgap hfield hroot
    apply level_step D m L d v _ cap mix (slotRoots D m L (pairs.map some).length) B' f hl hmix hdepth hcap
      (by rw [slotRoots_size]; exact hcount')
      (fun k hk => slotRoots_get D m L _ k hk) hr1 _ j t hj ht
    intro j' below hb lo _
    exact slots_below D m L d (pairs.map some) B' f hmode hcount' hnest' hgap hfield hf hB hvf ih' j' below hb lo
  | packedSpine d v depth a len mixin length mix hl hdepth hmix =>
    intro f B j t hj ht hf hB hvf
    have hp := MerkleSeq.nesting_pos d
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    refine ProofSpine.level_step_spine D m _ d v _ mix (packBytes (bytesAt m a len)) B' f hl
      (mixWord_ok D _ mix hmix) hdepth ?_ j t hj ht
    refine ⟨by simp [packedLevel, MerklePacked.packBytes_bytesAt_size, Leaves.count],
      by simp [packedLevel, MerklePacked.packBytes_bytesAt_size],
      fun k hk => by
        rw [leafRoot_eq, if_pos (show (packedLevel depth a len mixin length).mode = modePacked from rfl)]
        exact packedChunk_eq m (packedLevel depth a len mixin length) k hk,
      fun start stop => layoutChunksAt_packed_range _ _ _ _ _ _,
      fun start => layoutChunksAt_packed_rest _ _ _ _ _, ?_⟩
    intro j' below hb lo
    obtain ⟨s, rfl⟩ : ∃ s, below = s + 1 := ⟨below - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [nodeTree, if_pos (show (packedLevel depth a len mixin length).mode = modePacked from rfl)]
    rfl
  | nestedSpine L d v pairs mix hl hmode hmode2 hcount hdepth hmix hnest hchild ih =>
    intro f B j t hj ht hf hB hvf
    have hp := MerkleSeq.nesting_pos d
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    obtain ⟨hgap, hfield, hnest', hroot, ih'⟩ := pairs_facts D m L d pairs B' hmode2 hnest hchild hB hvf ih
    have hcount' : L.count = (pairs.map some).length := by simpa using hcount
    obtain ⟨hr1, hr2⟩ := slotRoots_range D m L B' (pairs.map some) none mix hmode hgap hfield hroot
    refine ProofSpine.level_step_spine D m L d v _ mix (slotRoots D m L (pairs.map some).length) B' f hl
      (mixWord_ok D L mix hmix) hdepth ?_ j t hj ht
    exact ⟨hcount'.symm, by rw [slotRoots_size]; exact hcount', fun k hk => slotRoots_get D m L _ k hk, hr1, hr2,
      slots_below D m L d (pairs.map some) B' f hmode hcount' hnest' hgap hfield hf hB hvf ih'⟩
  | positions L d v slots w hl hmode hcount hdepth hmix hnest hgap hfield hchild ih =>
    intro f B j t hj ht hf hB hvf
    have hp := MerkleSeq.nesting_pos d
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have hmode' : L.mode ≠ modePacked := by rw [hmode]; decide
    have hroot : ∀ k (h : k < slots.length) p, slots[k] = some p →
        hashTreeRootAt B' p.1 p.2 = .ok (levelRoot D m (valueFuel D) (childLevel D m L k).1) := by
      intro k h p hk
      have := hnest k h p hk
      exact root_of_corr D m _ _ _ (hchild k h p hk) B' (by omega) (by omega)
    obtain ⟨hr1, hr2⟩ := slotRoots_range D m L B' slots none (some w) hmode' hgap hfield hroot
    refine ProofSpine.level_step_spine D m L d v _ (some w) (slotRoots D m L slots.length) B' f hl
      (mixWord_positions D L w hmix) hdepth ?_ j t hj ht
    exact ⟨hcount.symm, by rw [slotRoots_size]; exact hcount, fun k hk => slotRoots_get D m L _ k hk, hr1, hr2,
      slots_below D m L d slots B' f hmode' hcount hnest hgap hfield hf hB hvf ih⟩

end Ssz.Proofs.Reference.ProofCorr
