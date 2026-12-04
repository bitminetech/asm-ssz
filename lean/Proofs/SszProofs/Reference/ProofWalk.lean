import SszProofs.Reference.ProofNode

/-!
The siblings that `walkLevel` collects along the path to an index are the nodes
that `nodeLevel` reaches at the sibling indices, from the node up, and the walk
refuses exactly when the deepest sibling does, with its code.
-/
namespace Ssz.Proofs.Reference.ProofWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.ProofNode

/-- The sibling of the path node `l` turns above the bottom of index `k`. -/
def sib (k l : Nat) : Nat := (k >>> l) ^^^ 1

theorem sib_bit_pos (k l i : Nat) (hi : 1 ≤ i) : turnRight (sib k l) i = k.testBit (l + i) := by
  unfold turnRight sib
  rw [Nat.testBit_xor, Nat.testBit_shiftRight]
  have : Nat.testBit 1 i = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
    simp [this]
  simp [this]

theorem sib_bit_zero (k l : Nat) : turnRight (sib k l) 0 = !k.testBit l := by
  unfold turnRight sib
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_one_zero, Nat.add_zero]
  cases k.testBit l <;> rfl

/-- The walk inside the tree of one level. -/
def TreeOk (D : Descriptor) (m : Memory) (fuel : Nat) : Prop :=
  ∀ L k t lo dd,
    (∀ W, walkTree D m fuel L k t lo dd = .ok W →
      W.length = t ∧ ∀ l (h : l < W.length), nodeTree D m fuel L (sib k l) (t - l) lo dd = .ok W[l]) ∧
    (∀ c, walkTree D m fuel L k t lo dd = .error c → 1 ≤ t ∧ nodeTree D m fuel L (sib k 0) t lo dd = .error c)

/-- The walk on a spine. -/
def SpineOk (D : Descriptor) (m : Memory) (fuel : Nat) : Prop :=
  ∀ L k t lo d,
    (∀ W, walkSpine D m fuel L k t lo d = .ok W →
      W.length = t ∧ ∀ l (h : l < W.length), nodeSpine D m fuel L (sib k l) (t - l) lo d = .ok W[l]) ∧
    (∀ c, walkSpine D m fuel L k t lo d = .error c → 1 ≤ t ∧ nodeSpine D m fuel L (sib k 0) t lo d = .error c)

/-- The walk from one level down. -/
def LevelOk (D : Descriptor) (m : Memory) (fuel : Nat) : Prop :=
  ∀ L k t,
    (∀ W, walkLevel D m fuel L k t = .ok W →
      W.length = t ∧ ∀ l (h : l < W.length), nodeLevel D m fuel L (sib k l) (t - l) = .ok W[l]) ∧
    (∀ c, walkLevel D m fuel L k t = .error c → 1 ≤ t ∧ nodeLevel D m fuel L (sib k 0) t = .error c)

theorem map_ok {α β ε : Type} (g : α → β) (r : Except ε α) (b : β) (h : r.map g = .ok b) :
    ∃ a, r = .ok a ∧ b = g a := by
  cases r with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by simp [Except.map] at h; exact h.symm⟩

theorem map_error {α β ε : Type} (g : α → β) (r : Except ε α) (c : ε) (h : r.map g = .error c) :
    r = .error c := by
  cases r with
  | error e => simp [Except.map] at h; rw [h]
  | ok a => cases h

theorem tree_ok (D : Descriptor) (m : Memory) (fuel : Nat)
    (hlev : ∀ f, f + 1 = fuel → LevelOk D m f) : TreeOk D m fuel := by
  intro L k t lo dd
  induction dd generalizing t lo with
  | zero =>
    cases t with
    | zero =>
      cases fuel with
      | zero =>
        refine ⟨fun W h => ?_, fun c h => ?_⟩
        · rw [walkTree] at h; cases h; exact ⟨rfl, fun l hl => absurd hl (by simp)⟩
        · rw [walkTree] at h; cases h
      | succ f =>
        refine ⟨fun W h => ?_, fun c h => ?_⟩
        · rw [walkTree] at h; cases h; exact ⟨rfl, fun l hl => absurd hl (by simp)⟩
        · rw [walkTree] at h; cases h
    | succ t =>
      cases fuel with
      | zero =>
        refine ⟨fun W h => ?_, fun c h => ?_⟩
        · rw [walkTree] at h; simp at h
        · rw [walkTree] at h
          simp only [Nat.add_one_ne_zero, if_false, Except.error.injEq] at h
          refine ⟨by omega, ?_⟩
          rw [nodeTree, h]
      | succ f =>
        rw [walkTree]
        simp only [Nat.add_one_ne_zero, if_false]
        split
        · rename_i hp
          refine ⟨fun W h => (by cases h), fun c h => ?_⟩
          cases h
          refine ⟨by omega, ?_⟩
          rw [nodeTree, if_pos hp]
        split
        · rename_i hp hg
          refine ⟨fun W h => (by cases h), fun c h => ?_⟩
          cases h
          refine ⟨by omega, ?_⟩
          rw [nodeTree, if_neg hp, if_pos hg]
        split
        · rename_i hp hg hs
          refine ⟨fun W h => (by cases h), fun c h => ?_⟩
          cases h
          refine ⟨by omega, ?_⟩
          rw [nodeTree, if_neg hp, if_neg hg, if_pos hs]
        rename_i hp hg hs
        obtain ⟨hok, herr⟩ := hlev f rfl (childLevel D m L lo).1 k (t + 1)
        refine ⟨fun W h => ?_, fun c h => ?_⟩
        · obtain ⟨hl, hW⟩ := hok W h
          refine ⟨hl, fun l hl' => ?_⟩
          obtain ⟨u, hu⟩ : ∃ u, t + 1 - l = u + 1 := ⟨t - l, by omega⟩
          rw [hu, nodeTree, if_neg hp, if_neg hg, if_neg hs, ← hu]
          exact hW l hl'
        · obtain ⟨h1, h2⟩ := herr c h
          exact ⟨h1, by rw [nodeTree, if_neg hp, if_neg hg, if_neg hs]; exact h2⟩
  | succ dd ih =>
    cases t with
    | zero =>
      refine ⟨fun W h => ?_, fun c h => ?_⟩
      · rw [walkTree] at h; cases h; exact ⟨rfl, fun l hl => absurd hl (by simp)⟩
      · rw [walkTree] at h; cases h
    | succ t =>
      rw [walkTree]
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      by_cases hb : turnRight k t = true
      · rw [if_pos hb]
        obtain ⟨hok, herr⟩ := ih t (lo + 2 ^ dd)
        refine ⟨fun W h => ?_, fun c h => ?_⟩
        · obtain ⟨W', hW', rfl⟩ := map_ok _ _ _ h
          obtain ⟨hl, hWl⟩ := hok W' hW'
          refine ⟨by simp [hl], fun l hl' => ?_⟩
          simp only [List.length_append, List.length_singleton] at hl'
          by_cases hlt : l < W'.length
          · rw [List.getElem_append_left hlt]
            obtain ⟨u, hu⟩ : ∃ u, t + 1 - l = u + 1 := ⟨t - l, by omega⟩
            have hbt : k.testBit t = true := hb
            rw [hu, nodeTree, sib_bit_pos k l u (by omega), show l + u = t by omega, hbt, if_pos rfl,
              show u = t - l by omega]
            exact hWl l hlt
          · have hl2 : l = W'.length := by omega
            rw [List.getElem_append_right (by omega)]
            simp only [hl2, Nat.sub_self, List.getElem_singleton]
            have hbt : k.testBit t = true := hb
            rw [hl, show t + 1 - t = 0 + 1 by omega, nodeTree, sib_bit_zero, hbt]
            simp only [Bool.not_true, Bool.false_eq_true, if_false]
            rw [nodeTree]
        · have h' := map_error _ _ _ h
          obtain ⟨h1, h2⟩ := herr c h'
          refine ⟨by omega, ?_⟩
          have hbt : k.testBit t = true := hb
          rw [nodeTree, sib_bit_pos k 0 t h1, Nat.zero_add, hbt, if_pos rfl]
          exact h2
      · rw [if_neg hb]
        have hb' : turnRight k t = false := by simpa using hb
        obtain ⟨hok, herr⟩ := ih t lo
        refine ⟨fun W h => ?_, fun c h => ?_⟩
        · obtain ⟨W', hW', rfl⟩ := map_ok _ _ _ h
          obtain ⟨hl, hWl⟩ := hok W' hW'
          refine ⟨by simp [hl], fun l hl' => ?_⟩
          simp only [List.length_append, List.length_singleton] at hl'
          by_cases hlt : l < W'.length
          · rw [List.getElem_append_left hlt]
            obtain ⟨u, hu⟩ : ∃ u, t + 1 - l = u + 1 := ⟨t - l, by omega⟩
            rw [hu, nodeTree, sib_bit_pos k l u (by omega), show l + u = t by omega]
            unfold turnRight at hb'
            rw [hb', if_neg (by simp), show u = t - l by omega]
            exact hWl l hlt
          · have hl2 : l = W'.length := by omega
            rw [List.getElem_append_right (by omega)]
            simp only [hl2, Nat.sub_self, List.getElem_singleton]
            rw [hl, show t + 1 - t = 0 + 1 by omega, nodeTree, sib_bit_zero]
            unfold turnRight at hb'
            rw [hb']
            simp only [Bool.not_false, if_true]
            rw [nodeTree]
        · have h' := map_error _ _ _ h
          obtain ⟨h1, h2⟩ := herr c h'
          refine ⟨by omega, ?_⟩
          rw [nodeTree, sib_bit_pos k 0 t h1, Nat.zero_add]
          unfold turnRight at hb'
          rw [hb', if_neg (by simp)]
          exact h2

theorem spine_ok (D : Descriptor) (m : Memory) (fuel : Nat) (ht : TreeOk D m fuel) : SpineOk D m fuel := by
  intro L k t
  induction t with
  | zero =>
    intro lo d
    refine ⟨fun W h => ?_, fun c h => ?_⟩
    · rw [walkSpine] at h; cases h; exact ⟨rfl, fun l hl => absurd hl (by simp)⟩
    · rw [walkSpine] at h; cases h
  | succ t ih =>
    intro lo d
    rw [walkSpine]
    by_cases hc : L.count ≤ lo
    · rw [if_pos hc]
      refine ⟨fun W h => (by cases h), fun c h => ?_⟩
      cases h
      refine ⟨by omega, ?_⟩
      rw [nodeSpine, if_pos hc]
    rw [if_neg hc]
    by_cases hb : turnRight k t = true
    · rw [if_pos hb]
      obtain ⟨hok, herr⟩ := ih (lo + 2 ^ d) (d + 2)
      refine ⟨fun W h => ?_, fun c h => ?_⟩
      · obtain ⟨W', hW', rfl⟩ := map_ok _ _ _ h
        obtain ⟨hl, hWl⟩ := hok W' hW'
        refine ⟨by simp [hl], fun l hl' => ?_⟩
        simp only [List.length_append, List.length_singleton] at hl'
        by_cases hlt : l < W'.length
        · rw [List.getElem_append_left hlt]
          obtain ⟨u, hu⟩ : ∃ u, t + 1 - l = u + 1 := ⟨t - l, by omega⟩
          have hbt : k.testBit t = true := hb
          rw [hu, nodeSpine, if_neg hc, sib_bit_pos k l u (by omega), show l + u = t by omega, hbt,
            if_pos rfl, show u = t - l by omega]
          exact hWl l hlt
        · have hl2 : l = W'.length := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hl2, Nat.sub_self, List.getElem_singleton]
          have hbt : k.testBit t = true := hb
          rw [hl, show t + 1 - t = 0 + 1 by omega, nodeSpine, if_neg hc, sib_bit_zero, hbt]
          simp only [Bool.not_true, Bool.false_eq_true, if_false]
          rw [nodeTree]
      · have h' := map_error _ _ _ h
        obtain ⟨h1, h2⟩ := herr c h'
        refine ⟨by omega, ?_⟩
        have hbt : k.testBit t = true := hb
        rw [nodeSpine, if_neg hc, sib_bit_pos k 0 t h1, Nat.zero_add, hbt, if_pos rfl]
        exact h2
    · rw [if_neg hb]
      have hb' : turnRight k t = false := by simpa using hb
      obtain ⟨hok, herr⟩ := ht L k t lo d
      refine ⟨fun W h => ?_, fun c h => ?_⟩
      · obtain ⟨W', hW', rfl⟩ := map_ok _ _ _ h
        obtain ⟨hl, hWl⟩ := hok W' hW'
        refine ⟨by simp [hl], fun l hl' => ?_⟩
        simp only [List.length_append, List.length_singleton] at hl'
        by_cases hlt : l < W'.length
        · rw [List.getElem_append_left hlt]
          obtain ⟨u, hu⟩ : ∃ u, t + 1 - l = u + 1 := ⟨t - l, by omega⟩
          rw [hu, nodeSpine, if_neg hc, sib_bit_pos k l u (by omega), show l + u = t by omega]
          unfold turnRight at hb'
          rw [hb', if_neg (by simp), show u = t - l by omega]
          exact hWl l hlt
        · have hl2 : l = W'.length := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hl2, Nat.sub_self, List.getElem_singleton]
          rw [hl, show t + 1 - t = 0 + 1 by omega, nodeSpine, if_neg hc, sib_bit_zero]
          unfold turnRight at hb'
          rw [hb']
          simp only [Bool.not_false, if_true]
          rw [nodeSpine]
      · have h' := map_error _ _ _ h
        obtain ⟨h1, h2⟩ := herr c h'
        refine ⟨by omega, ?_⟩
        rw [nodeSpine, if_neg hc, sib_bit_pos k 0 t h1, Nat.zero_add]
        unfold turnRight at hb'
        rw [hb', if_neg (by simp)]
        exact h2

/-- The walk in the data tree of a level. -/
def DataOk (D : Descriptor) (m : Memory) (fuel : Nat) : Prop :=
  ∀ L k t,
    (∀ W, walkData D m fuel L k t = .ok W →
      W.length = t ∧ ∀ l (h : l < W.length), nodeData D m fuel L (sib k l) (t - l) = .ok W[l]) ∧
    (∀ c, walkData D m fuel L k t = .error c → 1 ≤ t ∧ nodeData D m fuel L (sib k 0) t = .error c)

theorem data_ok (D : Descriptor) (m : Memory) (fuel : Nat) (ht : TreeOk D m fuel) : DataOk D m fuel := by
  intro L k t
  have hs := spine_ok D m fuel ht L k t 0 0
  have hr := ht L k t 0 L.depth
  by_cases hd : L.depth = depthSpine
  · refine ⟨fun W h => ?_, fun c h => ?_⟩
    · rw [walkData, if_pos hd] at h
      obtain ⟨h1, h2⟩ := hs.1 W h
      exact ⟨h1, fun l hl => by rw [nodeData, if_pos hd]; exact h2 l hl⟩
    · rw [walkData, if_pos hd] at h
      obtain ⟨h1, h2⟩ := hs.2 c h
      exact ⟨h1, by rw [nodeData, if_pos hd]; exact h2⟩
  · refine ⟨fun W h => ?_, fun c h => ?_⟩
    · rw [walkData, if_neg hd] at h
      obtain ⟨h1, h2⟩ := hr.1 W h
      exact ⟨h1, fun l hl => by rw [nodeData, if_neg hd]; exact h2 l hl⟩
    · rw [walkData, if_neg hd] at h
      obtain ⟨h1, h2⟩ := hr.2 c h
      exact ⟨h1, by rw [nodeData, if_neg hd]; exact h2⟩

theorem dataRoot_eq (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (k : Nat) :
    nodeData D m fuel L k 0 = .ok (dataRoot D m (valueFuel D) L) := by
  unfold nodeData dataRoot
  by_cases hd : L.depth = depthSpine
  · rw [if_pos hd, if_pos hd, nodeSpine] <;> rfl
  · rw [if_neg hd, if_neg hd, nodeTree]

theorem level_ok_of_data (D : Descriptor) (m : Memory) (fuel : Nat) (hd : DataOk D m fuel) : LevelOk D m fuel := by
  intro L k t
  cases t with
  | zero =>
    refine ⟨fun W h => ?_, fun c h => ?_⟩
    · rw [walkLevel] at h; simp at h; subst h; exact ⟨rfl, fun l hl => absurd hl (by simp)⟩
    · rw [walkLevel] at h; simp at h
  | succ t =>
    rw [walkLevel]
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    by_cases hm : L.mixin ≠ mixinNone
    · rw [if_pos hm]
      by_cases hb : turnRight k t = true
      · rw [if_pos hb]
        have hbt : k.testBit t = true := hb
        by_cases h0 : t ≠ 0
        · rw [if_pos h0]
          refine ⟨fun W h => (by cases h), fun c h => ?_⟩
          cases h
          refine ⟨by omega, ?_⟩
          rw [nodeLevel, if_pos hm, Nat.add_sub_cancel, sib_bit_pos k 0 t (by omega), Nat.zero_add, hbt,
            if_pos rfl, if_pos h0]
        · rw [if_neg h0]
          have ht0 : t = 0 := by omega
          subst ht0
          refine ⟨fun W h => ?_, fun c h => (by cases h)⟩
          cases h
          refine ⟨rfl, fun l hl => ?_⟩
          have hl0 : l = 0 := by simpa using hl
          subst hl0
          rw [nodeLevel, if_pos hm, Nat.sub_self, sib_bit_zero, hbt]
          simp only [Bool.not_true, Bool.false_eq_true, if_false]
          simp only [List.getElem_singleton]
          exact dataRoot_eq D m fuel L _
      · rw [if_neg hb]
        have hbt : k.testBit t = false := by simpa [turnRight] using hb
        obtain ⟨hok, herr⟩ := hd L k t
        refine ⟨fun W h => ?_, fun c h => ?_⟩
        · obtain ⟨W', hW', rfl⟩ := map_ok _ _ _ h
          obtain ⟨hl, hWl⟩ := hok W' hW'
          refine ⟨by simp [hl], fun l hl' => ?_⟩
          simp only [List.length_append, List.length_singleton] at hl'
          by_cases hlt : l < W'.length
          · rw [List.getElem_append_left hlt]
            obtain ⟨u, hu⟩ : ∃ u, t + 1 - l = u + 1 := ⟨t - l, by omega⟩
            rw [hu, nodeLevel, if_pos hm, Nat.add_sub_cancel, sib_bit_pos k l u (by omega),
              show l + u = t by omega, hbt, if_neg (by simp), show u = t - l by omega]
            exact hWl l hlt
          · have hl2 : l = W'.length := by omega
            rw [List.getElem_append_right (by omega)]
            simp only [hl2, Nat.sub_self, List.getElem_singleton]
            rw [hl, show t + 1 - t = 0 + 1 by omega, nodeLevel, if_pos hm, Nat.add_sub_cancel, sib_bit_zero, hbt]
            simp
        · have h' := map_error _ _ _ h
          obtain ⟨h1, h2⟩ := herr c h'
          refine ⟨by omega, ?_⟩
          rw [nodeLevel, if_pos hm, Nat.add_sub_cancel, sib_bit_pos k 0 t h1, Nat.zero_add, hbt, if_neg (by simp)]
          exact h2
    · rw [if_neg hm]
      obtain ⟨hok, herr⟩ := hd L k (t + 1)
      refine ⟨fun W h => ?_, fun c h => ?_⟩
      · obtain ⟨hl, hWl⟩ := hok W h
        refine ⟨hl, fun l hl' => ?_⟩
        rw [nodeLevel, if_neg hm]
        exact hWl l hl'
      · obtain ⟨h1, h2⟩ := herr c h
        exact ⟨h1, by rw [nodeLevel, if_neg hm]; exact h2⟩

theorem walk_ok (D : Descriptor) (m : Memory) : ∀ fuel, LevelOk D m fuel := by
  intro fuel
  induction fuel with
  | zero => exact level_ok_of_data D m 0 (data_ok D m 0 (tree_ok D m 0 (fun f hf => absurd hf (by omega))))
  | succ f ih =>
    exact level_ok_of_data D m (f + 1) (data_ok D m (f + 1) (tree_ok D m (f + 1) (fun f' hf' => by
      have : f' = f := by omega
      subst this; exact ih)))

end Ssz.Proofs.Reference.ProofWalk
