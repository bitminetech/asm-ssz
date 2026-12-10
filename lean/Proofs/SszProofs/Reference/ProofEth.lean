import SszProofs.Reference.ProofNode

/-!
EthLib's side of a proof node: the depth of a power of two, the bounded tree of a
range of chunks, the chunks of a range of a layout, and the low bits that a node
walk reads.
-/
namespace Ssz.Proofs.Reference.ProofEth

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.ProofNode

theorem depthFor_two_pow (k : Nat) : depthFor (2 ^ k) = k := by
  apply Nat.le_antisymm
  · exact depthFor_le_of_le_two_pow (Nat.le_refl _)
  · have := le_two_pow_depthFor (2 ^ k)
    exact (Nat.pow_le_pow_iff_right (by decide)).mp this

/-- The tree over a range of chunks is the tree over all chunks from the range's start. -/
theorem subtreeAt_extract (full : Array ByteArray) (start span : Nat) :
    ∀ d s', s' + 2 ^ d ≤ span →
      subtreeAt (full.extract start (start + span)) d s' = subtreeAt full d (start + s') := by
  intro d
  induction d with
  | zero =>
    intro s' h
    have hsz : (full.extract start (start + span)).size = min (start + span) full.size - start := by simp
    unfold subtreeAt subtreeAtM
    by_cases hs : start + s' < full.size
    · have h1 : ¬ s' ≥ (full.extract start (start + span)).size := by
        rw [hsz, Nat.min_def]; split <;> omega
      rw [if_neg h1, if_neg (by omega)]
      simp only [padded, pure]
      rw [Array.getElem?_extract]
      simp [show s' < min (start + span) full.size - start by rw [Nat.min_def]; split <;> omega]
    · have h1 : s' ≥ (full.extract start (start + span)).size := by
        rw [hsz, Nat.min_def]; split <;> omega
      rw [if_pos h1, if_pos (by omega)]
  | succ d ih =>
    intro s' h
    have hsz : (full.extract start (start + span)).size = min (start + span) full.size - start := by simp
    unfold subtreeAt
    rw [subtreeAtM, subtreeAtM]
    by_cases hs : start + s' < full.size
    · have hpow : s' + 2 ^ d * 2 ≤ span := by rw [Nat.pow_succ] at h; exact h
      have hb : 0 < 2 ^ d := Nat.two_pow_pos d
      have h1 : s' < (full.extract start (start + span)).size := by
        rw [hsz]; apply Nat.lt_sub_of_add_lt; rw [Nat.lt_min]
        constructor <;> omega
      rw [if_neg (Nat.not_le.mpr h1), if_neg (by omega)]
      have h1 := ih s' (by omega)
      have h2 := ih (s' + 2 ^ d) (by omega)
      unfold subtreeAt at h1 h2
      simp only [bind, Id.run] at h1 h2 ⊢
      rw [h1, h2, Nat.add_assoc]
    · have h1 : s' ≥ (full.extract start (start + span)).size := by
        rw [hsz, Nat.min_def]; split <;> omega
      rw [if_pos h1, if_pos (by omega)]

theorem layoutChunksAt_packed_range (b : Nat) (chunks : Array ByteArray) (limit : Option Nat)
    (mixin : Option ByteArray) (start stop : Nat) :
    layoutChunksAt b ⟨.packed chunks, limit, mixin⟩ start (some stop) = .ok (chunks.extract start stop) := rfl

theorem layoutChunksAt_nested_range (b : Nat) (values : List (Desc × Value)) (limit : Option Nat)
    (mixin : Option ByteArray) (roots : List ByteArray) (hlen : roots.length = values.length)
    (hroot : ∀ k (h₁ : k < values.length) (h₂ : k < roots.length),
      hashTreeRootAt b values[k].1 values[k].2 = .ok roots[k]) (start stop : Nat) :
    layoutChunksAt b ⟨.nested (values.map some), limit, mixin⟩ start (some stop) =
      .ok (roots.toArray.extract start stop) := by
  have hm : ∀ (vs : List (Desc × Value)) (rs : List ByteArray), rs.length = vs.length →
      (∀ k (h₁ : k < vs.length) (h₂ : k < rs.length), hashTreeRootAt b vs[k].1 vs[k].2 = .ok rs[k]) →
      ((vs.map some).mapM (fun slot => match slot with
        | none => (pure zeroChunk : ExceptT Err Id ByteArray)
        | some (shape, value) => hashTreeRootAtM sha256Hasher b shape value)).run = .ok rs := by
    intro vs
    induction vs with
    | nil => intro rs h _; cases rs <;> simp_all <;> rfl
    | cons x vs ih =>
      intro rs h hk
      cases rs with
      | nil => simp at h
      | cons r rs =>
        have hx : (hashTreeRootAtM sha256Hasher b x.1 x.2).run = .ok r := hk 0 (by simp) (by simp)
        have hrest := ih rs (by simpa using h) (fun k h₁ h₂ => hk (k + 1) (by simpa using h₁) (by simpa using h₂))
        simp only [List.map_cons, List.mapM_cons, ExceptT.run_bind, hx, hrest]
        rfl
  have hsl : ((values.map some).drop start).take (stop - start) =
      ((values.drop start).take (stop - start)).map some := by
    rw [← List.map_drop, ← List.map_take]
  have hr := hm ((values.drop start).take (stop - start)) ((roots.drop start).take (stop - start))
    (by simp [hlen]) (fun k h₁ h₂ => by
      simp only [List.getElem_take, List.getElem_drop]
      exact hroot _ (by simp at h₁; omega) (by simp at h₂; omega))
  unfold layoutChunksAt layoutChunksAtM layoutChunksWithM
  simp only [Option.getD_some, ExceptT.run_bind, hsl]
  erw [hr]
  show Except.ok ((roots.drop start).take (stop - start)).toArray = _
  congr 1
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp


/-- The leaves of a nested layout with gaps in any range: a gap is the zero chunk, a value its root. -/
theorem layoutChunksAt_slots_range (b : Nat) (slots : List (Option (Desc × Value))) (limit : Option Nat)
    (mixin : Option ByteArray) (roots : List ByteArray) (hlen : roots.length = slots.length)
    (hnone : ∀ k (h₁ : k < slots.length) (h₂ : k < roots.length), slots[k] = none → roots[k] = zeroChunk)
    (hsome : ∀ k (h₁ : k < slots.length) (h₂ : k < roots.length) p, slots[k] = some p →
      hashTreeRootAt b p.1 p.2 = .ok roots[k]) (start : Nat) (stop : Option Nat) :
    layoutChunksAt b ⟨.nested slots, limit, mixin⟩ start stop =
      .ok (roots.toArray.extract start (stop.getD slots.length)) := by
  have hm : ∀ (vs : List (Option (Desc × Value))) (rs : List ByteArray), rs.length = vs.length →
      (∀ k (h₁ : k < vs.length) (h₂ : k < rs.length), vs[k] = none → rs[k] = zeroChunk) →
      (∀ k (h₁ : k < vs.length) (h₂ : k < rs.length) p, vs[k] = some p →
        hashTreeRootAt b p.1 p.2 = .ok rs[k]) →
      (vs.mapM (fun slot => match slot with
        | none => (pure zeroChunk : ExceptT Err Id ByteArray)
        | some (shape, value) => hashTreeRootAtM sha256Hasher b shape value)).run = .ok rs := by
    intro vs
    induction vs with
    | nil => intro rs h _ _; cases rs <;> simp_all <;> rfl
    | cons x vs ih =>
      intro rs h hn hs
      cases rs with
      | nil => simp at h
      | cons r rs =>
        have hrest := ih rs (by simpa using h)
          (fun k h₁ h₂ e => by
            have := hn (k + 1) (by simpa using h₁) (by simpa using h₂) (by simpa using e)
            simpa using this)
          (fun k h₁ h₂ p e => by
            have := hs (k + 1) (by simpa using h₁) (by simpa using h₂) p (by simpa using e)
            simpa using this)
        cases x with
        | none =>
          have hr : r = zeroChunk := by
            have := hn 0 (by simp) (by simp) rfl
            simpa using this
          subst hr
          simp only [List.mapM_cons, ExceptT.run_bind, hrest]
          rfl
        | some p =>
          have hx : (hashTreeRootAtM sha256Hasher b p.1 p.2).run = .ok r := by
            have := hs 0 (by simp) (by simp) p rfl
            exact this
          simp only [List.mapM_cons, ExceptT.run_bind, hx, hrest]
          rfl
  unfold layoutChunksAt layoutChunksAtM layoutChunksWithM
  simp only [Leaves.count]
  generalize stop.getD slots.length = last
  have hr := hm ((slots.drop start).take (last - start)) ((roots.drop start).take (last - start))
    (by simp [hlen]) (fun k h₁ h₂ hk => by
      simp only [List.getElem_take, List.getElem_drop] at hk ⊢
      exact hnone _ (by simp at h₁; omega) (by simp at h₂; omega) hk)
    (fun k h₁ h₂ p hk => by
      simp only [List.getElem_take, List.getElem_drop] at hk ⊢
      exact hsome _ (by simp at h₁; omega) (by simp at h₂; omega) p hk)
  simp only [ExceptT.run_bind]
  erw [hr]
  show Except.ok ((roots.drop start).take (last - start)).toArray = _
  congr 1
  apply Array.ext
  · simp [hlen] <;> omega
  · intro i h₁ h₂
    simp

/-- The leaves of packed data from `start` on. -/
theorem layoutChunksAt_packed_rest (b : Nat) (chunks : Array ByteArray) (limit : Option Nat)
    (mixin : Option ByteArray) (start : Nat) :
    layoutChunksAt b ⟨.packed chunks, limit, mixin⟩ start = .ok (chunks.extract start chunks.size) := rfl

/-! ## A node walk reads only the low bits of its index -/

/-- Two indices that agree on their last `t` turns. -/
def Agree (j j' t : Nat) : Prop := ∀ i, i < t → j.testBit i = j'.testBit i

theorem tree_bits (D : Descriptor) (m : Memory) (fuel : Nat)
    (hlev : ∀ f, f + 1 = fuel → ∀ L j j' t, 1 ≤ t → Agree j j' t → nodeLevel D m f L j t = nodeLevel D m f L j' t) :
    ∀ dd L j j' t lo, Agree j j' t → nodeTree D m fuel L j t lo dd = nodeTree D m fuel L j' t lo dd := by
  intro dd
  induction dd with
  | zero =>
    intro L j j' t lo h
    cases t with
    | zero => rw [nodeTree, nodeTree]
    | succ t =>
      cases fuel with
      | zero => rw [nodeTree, nodeTree]
      | succ f =>
        rw [nodeTree, nodeTree]
        rw [hlev f rfl _ j j' (t + 1) (by omega) h]
  | succ dd ih =>
    intro L j j' t lo h
    cases t with
    | zero => rw [nodeTree, nodeTree]
    | succ t =>
      rw [nodeTree, nodeTree]
      have hb : turnRight j t = turnRight j' t := h t (by omega)
      rw [hb]
      have h' : Agree j j' t := fun i hi => h i (by omega)
      split
      · exact ih L j j' t _ h'
      · exact ih L j j' t _ h'

theorem spine_bits (D : Descriptor) (m : Memory) (fuel : Nat)
    (hlev : ∀ f, f + 1 = fuel → ∀ L j j' t, 1 ≤ t → Agree j j' t → nodeLevel D m f L j t = nodeLevel D m f L j' t) :
    ∀ t L j j' lo d, Agree j j' t → nodeSpine D m fuel L j t lo d = nodeSpine D m fuel L j' t lo d := by
  intro t
  induction t with
  | zero => intro L j j' lo d h; rw [nodeSpine, nodeSpine]
  | succ t ih =>
    intro L j j' lo d h
    rw [nodeSpine, nodeSpine]
    have hb : turnRight j t = turnRight j' t := h t (by omega)
    have h' : Agree j j' t := fun i hi => h i (by omega)
    by_cases hc : L.count ≤ lo
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, hb]
      split
      · exact ih L j j' _ _ h'
      · exact tree_bits D m fuel hlev d L j j' t lo h'

theorem data_bits (D : Descriptor) (m : Memory) (fuel : Nat)
    (hlev : ∀ f, f + 1 = fuel → ∀ L j j' t, 1 ≤ t → Agree j j' t → nodeLevel D m f L j t = nodeLevel D m f L j' t) :
    ∀ L j j' t, Agree j j' t → nodeData D m fuel L j t = nodeData D m fuel L j' t := by
  intro L j j' t h
  by_cases hd : L.depth = depthSpine
  · rw [nodeData, nodeData, if_pos hd, if_pos hd]
    exact spine_bits D m fuel hlev t L j j' 0 0 h
  · rw [nodeData, nodeData, if_neg hd, if_neg hd]
    exact tree_bits D m fuel hlev _ L j j' t 0 h

theorem node_bits_step (D : Descriptor) (m : Memory) (fuel : Nat)
    (hlev : ∀ f, f + 1 = fuel → ∀ L j j' t, 1 ≤ t → Agree j j' t → nodeLevel D m f L j t = nodeLevel D m f L j' t) :
    ∀ L j j' t, 1 ≤ t → Agree j j' t → nodeLevel D m fuel L j t = nodeLevel D m fuel L j' t := by
  intro L j j' t ht h
  rw [nodeLevel, nodeLevel]
  have hb : turnRight j (t - 1) = turnRight j' (t - 1) := h (t - 1) (by omega)
  rw [hb]
  split
  · split
    · rfl
    · exact data_bits D m fuel hlev L j j' _ (fun i hi => h i (by omega))
  · exact data_bits D m fuel hlev L j j' _ h

theorem node_bits (D : Descriptor) (m : Memory) :
    ∀ fuel L j j' t, 1 ≤ t → Agree j j' t → nodeLevel D m fuel L j t = nodeLevel D m fuel L j' t := by
  intro fuel
  induction fuel with
  | zero => exact node_bits_step D m 0 (fun f hf => absurd hf (by omega))
  | succ f ih => exact node_bits_step D m (f + 1) (fun f' hf' => by
      have : f' = f := by omega
      subst this; exact ih)

end Ssz.Proofs.Reference.ProofEth
