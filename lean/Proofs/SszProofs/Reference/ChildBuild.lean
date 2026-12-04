import SszProofs.Reference.ReadMono

/-!
Facts of the descriptor builder (`Builder.info`) that the child slot lemma needs:
the builder's numbers are stable under more fuel, every alignment is at least 1,
and the container field loop (`Builder.containerFields`) places each field inside
the fixed part of its container.
-/
namespace Ssz.Proofs.Reference.ChildBuild

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders

/-! ## Rounding up -/

theorem roundUp_ge (a b : Nat) (hb : 1 ≤ b) : a ≤ Builder.roundUp a b := by
  unfold Builder.roundUp
  have h1 := Nat.mod_add_div (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) (show b > 0 by omega)
  rw [Nat.mul_comm]
  omega

theorem roundUp_mod (a b : Nat) : Builder.roundUp a b % b = 0 := by
  unfold Builder.roundUp
  exact Nat.mul_mod_left _ _

/-! ## More fuel -/

theorem info_mono (D : Descriptor) : ∀ g i x, Builder.info D g i = some x → Builder.info D (g + 1) i = some x := by
  intro g
  induction g with
  | zero => intro i x h; simp [Builder.info] at h
  | succ g ih =>
    intro i x h
    cases hn : D.node? i with
    | none => rw [Builder.info, hn] at h; cases h
    | some n =>
    rw [info_succ D _ i n hn] at h ⊢
    by_cases k1 : n.kind = kindBoolean; · simpa [k1] using h
    by_cases k2 : n.kind = kindUint; · simpa [k1, k2] using h
    by_cases k3 : n.kind = kindByteVector; · simpa [k1, k2, k3] using h
    by_cases k4 : n.kind = kindByteList; · simpa [k1, k2, k3, k4] using h
    by_cases k5 : n.kind = kindBitVector; · simpa [k1, k2, k3, k4, k5] using h
    by_cases k6 : n.kind = kindBitList; · simpa [k1, k2, k3, k4, k5, k6] using h
    rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6] at h ⊢
    by_cases k7 : n.kind = kindVector ∨ n.kind = kindList
    · rw [if_pos k7] at h ⊢
      cases hen : D.node? n.element with
      | none => simp [hen, bind] at h
      | some en =>
      cases he : Builder.info D g n.element with
      | none => simp [hen, he, bind] at h
      | some e =>
      simp only [hen, he, bind, Option.bind_some] at h
      simp only [ih _ _ he, bind, Option.bind_some]
      exact h
    rw [if_neg k7] at h ⊢
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9] at h ⊢
      cases hfs : D.fieldsOf n with
      | none => simp [hfs, bind] at h
      | some fs =>
      simp only [hfs, bind, Option.bind_some] at h ⊢
      by_cases he : fs.isEmpty = true
      · simp [he] at h
      simp only [he, if_false, Bool.false_eq_true] at h ⊢
      cases hinf : fs.mapM (fun f => Builder.info D g f.node) with
      | none => simp [hinf] at h
      | some infos =>
      have hinf' := ReadMono.mapM_mono _ _ (fun f y hy => ih f.node y hy) fs infos hinf
      simp only [hinf, Option.bind_some] at h
      simp only [hinf', Option.bind_some]
      exact h
    · rw [if_neg k9] at h; cases h

theorem info_le (D : Descriptor) (g k i : Nat) (x : Builder.Info) (h : Builder.info D g i = some x) :
    Builder.info D (g + k) i = some x := by
  induction k with
  | zero => exact h
  | succ k ih => exact info_mono D _ i x ih

/-! ## The container field loop -/

/-- One step of `Builder.containerFields`. -/
def cfStep (acc : List (Nat × Nat × Nat) × Nat × Nat × Nat) (f : Builder.Info) :
    List (Nat × Nat × Nat) × Nat × Nat × Nat :=
  let (records, at_, sszAt, largest) := acc
  let at' := Builder.roundUp at_ f.align
  (records ++ [(at', sszAt, if f.ssz = 0 then 1 else 0)], at' + f.mem,
    sszAt + (if f.ssz = 0 then 4 else f.ssz), max largest f.align)

theorem containerFields_eq (v : Bool) (infos : List Builder.Info) :
    Builder.containerFields v infos = infos.foldl cfStep ([], if v then 8 else 0, 0, 1) := rfl

/-- What the field loop gives: each field starts at a multiple of its alignment, after
the start, and ends at or before the end of the loop. -/
theorem cf_fold : ∀ (infos : List Builder.Info) (acc : List (Nat × Nat × Nat) × Nat × Nat × Nat),
    (∀ f ∈ infos, 1 ≤ f.align) →
    ∃ newRecs, (infos.foldl cfStep acc).1 = acc.1 ++ newRecs ∧ newRecs.length = infos.length ∧
      acc.2.1 ≤ (infos.foldl cfStep acc).2.1 ∧
      acc.2.2.1 + infos.length ≤ (infos.foldl cfStep acc).2.2.1 ∧
      acc.2.2.2 ≤ (infos.foldl cfStep acc).2.2.2 ∧
      ∀ k (h₁ : k < newRecs.length) (h₂ : k < infos.length),
        acc.2.1 ≤ newRecs[k].1 ∧ newRecs[k].1 + infos[k].mem ≤ (infos.foldl cfStep acc).2.1 ∧
          newRecs[k].1 % infos[k].align = 0
  | [], acc, _ => by
    refine ⟨[], by simp, rfl, by simp, by simp, by simp, ?_⟩
    intro k h₁; simp at h₁
  | f :: rest, ⟨recs, at_, sszAt, largest⟩, hal => by
    have hf := hal f (by simp)
    obtain ⟨nr, h1, h2, h3, h4, h5, h6⟩ := cf_fold rest (cfStep ⟨recs, at_, sszAt, largest⟩ f)
      (fun g hg => hal g (by simp [hg]))
    simp only [List.foldl_cons]
    simp only [cfStep] at h1 h2 h3 h4 h5 h6
    refine ⟨(Builder.roundUp at_ f.align, sszAt, if f.ssz = 0 then 1 else 0) :: nr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cfStep]; rw [h1]; simp
    · simp [h2]
    · simp only [cfStep]; have := roundUp_ge at_ f.align hf; omega
    · simp only [cfStep, List.length_cons]
      have : 1 ≤ (if f.ssz = 0 then 4 else f.ssz) := by split <;> omega
      omega
    · simp only [cfStep]; have := Nat.le_max_left largest f.align; omega
    · intro k hk₁ hk₂
      have hr := roundUp_ge at_ f.align hf
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, cfStep]
        exact ⟨hr, h3, roundUp_mod _ _⟩
      | succ k =>
        simp only [List.getElem_cons_succ, cfStep]
        obtain ⟨a1, a2, a3⟩ := h6 k (by simpa using hk₁) (by simpa using hk₂)
        exact ⟨by omega, a2, a3⟩

/-! ## Alignment -/

theorem align_pos (D : Descriptor) : ∀ g i x, Builder.info D g i = some x → 1 ≤ x.align := by
  intro g
  induction g with
  | zero => intro i x h; simp [Builder.info] at h
  | succ g ih =>
    intro i x h
    cases hn : D.node? i with
    | none => rw [Builder.info, hn] at h; cases h
    | some n =>
    rw [info_succ D _ i n hn] at h
    by_cases k1 : n.kind = kindBoolean
    · rw [if_pos k1] at h; cases h; simp [Builder.finish]
    rw [if_neg k1] at h
    by_cases k2 : n.kind = kindUint
    · rw [if_pos k2] at h
      split at h
      · rename_i hl
        cases h
        have hpos : 1 ≤ n.length := by
          apply Nat.pos_of_ne_zero
          intro hc
          rw [hc] at hl
          simp at hl
        simp only [Builder.finish]
        omega
      · cases h
    rw [if_neg k2] at h
    by_cases k3 : n.kind = kindByteVector
    · rw [if_pos k3] at h; cases h; simp [Builder.finish]
    rw [if_neg k3] at h
    by_cases k4 : n.kind = kindByteList
    · rw [if_pos k4] at h; cases h; simp [Builder.finish]
    rw [if_neg k4] at h
    by_cases k5 : n.kind = kindBitVector
    · rw [if_pos k5] at h; cases h; simp [Builder.finish]
    rw [if_neg k5] at h
    by_cases k6 : n.kind = kindBitList
    · rw [if_pos k6] at h; cases h; simp [Builder.finish]
    rw [if_neg k6] at h
    by_cases k7 : n.kind = kindVector ∨ n.kind = kindList
    · rw [if_pos k7] at h
      cases hen : D.node? n.element with
      | none => simp [hen, bind] at h
      | some en =>
      cases he : Builder.info D g n.element with
      | none => simp [hen, he, bind] at h
      | some e =>
      simp only [hen, he, bind, Option.bind_some, pure] at h
      have := ih _ _ he
      split at h <;> (cases h; simp [Builder.finish]; try omega)
    rw [if_neg k7] at h
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9] at h
      cases hfs : D.fieldsOf n with
      | none => simp [hfs, bind] at h
      | some fs =>
      simp only [hfs, bind, Option.bind_some] at h
      split at h; · cases h
      cases hinf : fs.mapM (fun f => Builder.info D g f.node) with
      | none => simp [hinf] at h
      | some infos =>
      simp only [hinf, Option.bind_some, pure] at h
      have hal : ∀ f ∈ infos, 1 ≤ f.align := by
        intro f hf
        obtain ⟨hl, hget⟩ := option_mapM_spec _ _ infos hinf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        exact ih _ _ (hget k (by omega) hk)
      obtain ⟨_, _, _, _, _, h5, _⟩ := cf_fold infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal
      rw [← containerFields_eq] at h5
      generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at h h5
      obtain ⟨recs, at_, sz, lg⟩ := cf
      simp only at h h5
      split at h
      · cases h; simp [Builder.finish]
      · cases h; simp only [Builder.finish]; omega
    · rw [if_neg k9] at h; cases h

/-! ## Node facts -/

/-- A node's numbers are the builder's numbers at one less fuel than `D.fuel`. -/
theorem child_info (D : Descriptor) (hN : MerkleSeq.AllValid D) (j : Nat) (c : TypeNode) (y : Builder.Info)
    (hc : D.node? j = some c) (hy : Builder.info D D.nodesCount j = some y) :
    c.sszSize = y.ssz ∧ c.memSize = y.mem ∧ c.memAlign = y.align ∧ c.valueFixed = y.valueFixed := by
  obtain ⟨c', y', hc', hy', hs, hm, ha, hvf, _⟩ := hN j (node_lt hc)
  rw [hc] at hc'; cases hc'
  have hy2 : Builder.info D (D.nodesCount + 1) j = some y := info_mono D _ j y hy
  have hy3 : Builder.info D (D.nodesCount + 1) j = some y' := hy'
  rw [hy2] at hy3; cases hy3
  exact ⟨hs, hm, ha, hvf⟩

theorem kind_ne_basic {k : Nat} (h : k = kindVector ∨ k = kindList ∨ k = kindContainer) :
    k ≠ kindBoolean ∧ k ≠ kindUint ∧ k ≠ kindByteVector ∧ k ≠ kindByteList ∧ k ≠ kindBitVector ∧
      k ≠ kindBitList := by
  rcases h with h | h | h <;> subst h <;> decide

/-- The records of a progressive container keep their offsets when the flags get positions. -/
theorem placeFlags_get (recs : List (Nat × Nat × Nat)) (ps : List Nat) (k : Nat) (hr : k < recs.length)
    (hp : k < ps.length) :
    (Builder.placeFlags recs ps)[k]? =
      some ((recs[k]).1, (recs[k]).2.1, (recs[k]).2.2 + 2 ^ fieldPositionShift * ps[k]) := by
  unfold Builder.placeFlags
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

/-- A field of a container lies in its container's in-place storage (fixed-size
container) or fixed part (variable-size container), at a multiple of its alignment. -/
theorem container_field (D : Descriptor) (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindContainer) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (k : Nat) (hkl : k < fs.length) (c : TypeNode) (hc : D.node? fs[k].node = some c) :
    (n.sszSize ≠ 0 → fs[k].memOffset + c.memSize ≤ n.memSize) ∧
      (n.sszSize = 0 → fs[k].memOffset + c.memSize ≤ n.valueFixed) ∧
      fs[k].memOffset % c.memAlign = 0 := by
  obtain ⟨n', x, hn', hx, hs, hm, _, hvf, _, _, _, hcont, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨_, fs', hfs', _, hmap⟩ := hcont hk
  rw [hfs] at hfs'; cases hfs'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (Or.inr (Or.inr hk))
  have k7 : ¬(n.kind = kindVector ∨ n.kind = kindList) := by rw [hk]; decide
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_neg k7, if_pos hk] at hx'
  simp only [hfs, bind, Option.bind_some] at hx'
  split at hx'; · cases hx'
  rename_i hne
  cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
  | none => simp [hinf] at hx'
  | some infos =>
  simp only [hinf, Option.bind_some, pure] at hx'
  obtain ⟨hil, higet⟩ := option_mapM_spec _ _ infos hinf
  have hal : ∀ f ∈ infos, 1 ≤ f.align := by
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    exact align_pos D _ _ _ (higet j (by omega) hj)
  have hyk := higet k hkl (by omega)
  obtain ⟨cs, cm, ca, _⟩ := child_info D hN _ c _ hc hyk
  obtain ⟨nr, e1, e2, _, e4, e5, e6⟩ := cf_fold infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal
  rw [← containerFields_eq] at e1 e4 e5 e6
  generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx' e1 e4 e5 e6
  obtain ⟨recs, at_, sz, lg⟩ := cf
  simp only [List.nil_append] at hx' e1 e4 e5 e6
  subst e1
  obtain ⟨o1, o2, o3⟩ := e6 k (by omega) (by omega)
  have hmk : fs[k].memOffset = recs[k].1 := by
    have hrk : k < recs.length := by omega
    split at hx' <;>
    · cases hx'
      simp only [Builder.finish] at hmap
      have h1 := congrArg (fun l => (l[k]?).map Prod.fst) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hkl] at h1
      by_cases hsp : n.chunks = chunksSpine
      · rw [if_pos hsp, placeFlags_get recs _ k hrk (by rw [List.length_map]; exact hkl)] at h1
        simp only [Option.map_some] at h1
        exact Option.some.inj h1
      · rw [if_neg hsp, List.getElem?_eq_getElem hrk] at h1
        simp only [Option.map_some] at h1
        exact Option.some.inj h1
  have hfl : 1 ≤ fs.length := by
    cases fs with
    | nil => simp at hne
    | cons _ _ => simp
  rw [hmk, cm, ca]
  refine ⟨?_, ?_, o3⟩
  · intro hs0
    split at hx'
    · cases hx'; simp [Builder.finish] at hs; exact absurd hs hs0
    · cases hx'; simp only [Builder.finish] at hm
      have := roundUp_ge at_ lg (by omega)
      omega
  · intro hs0
    split at hx'
    · cases hx'; simp only [Builder.finish, Option.getD_some] at hvf
      have := roundUp_ge at_ 8 (by omega)
      omega
    · cases hx'; simp only [Builder.finish] at hs; omega

/-- A variable-size node that a part can hold is 16 bytes in place, aligned to 8. -/
theorem var_node (D : Descriptor) (hN : MerkleSeq.AllValid D) (hne : D.NoEmptyVector) (j : Nat) (c : TypeNode)
    (hc : D.node? j = some c) (hs : c.sszSize = 0)
    (hk : c.kind = kindByteList ∨ c.kind = kindBitList ∨ c.kind = kindVector ∨ c.kind = kindList ∨
      c.kind = kindContainer) :
    c.memSize = 16 ∧ c.memAlign = 8 := by
  obtain ⟨c', x, hc', hx, hs', hm, ha, _⟩ := hN j (node_lt hc)
  rw [hc] at hc'; cases hc'
  have hx' : Builder.info D (D.nodesCount + 1) j = some x := hx
  rw [info_succ D _ j c hc] at hx'
  rw [hm, ha]
  rcases hk with hk | hk | hk
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
      if_pos hk] at hx'
    cases hx'; simp [Builder.finish]
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hx'
    cases hx'; simp [Builder.finish]
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic hk
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6] at hx'
  rcases hk with hk | hk | hk
  · rw [if_pos (Or.inl hk)] at hx'
    cases hen : D.node? c.element with
    | none => simp [hen, bind] at hx'
    | some en =>
    cases he : Builder.info D D.nodesCount c.element with
    | none => simp [hen, he, bind] at hx'
    | some e =>
    simp only [hen, he, bind, Option.bind_some, pure] at hx'
    split at hx'
    · rename_i hv
      cases hx'
      simp only [Builder.finish] at hs'
      have hl := hne j (node_lt hc) c hc hk
      have : c.length * e.ssz ≠ 0 := Nat.mul_ne_zero hl hv.2
      omega
    · cases hx'; simp [Builder.finish]
  · rw [if_pos (Or.inr hk)] at hx'
    cases hen : D.node? c.element with
    | none => simp [hen, bind] at hx'
    | some en =>
    cases he : Builder.info D D.nodesCount c.element with
    | none => simp [hen, he, bind] at hx'
    | some e =>
    simp only [hen, he, bind, Option.bind_some, pure] at hx'
    split at hx'
    · rename_i hv; rw [hk] at hv; exact absurd hv.1 (by decide)
    · cases hx'; simp [Builder.finish]
  · rw [if_neg (by rw [hk]; decide), if_pos hk] at hx'
    cases hfs : D.fieldsOf c with
    | none => simp [hfs, bind] at hx'
    | some fs =>
    simp only [hfs, bind, Option.bind_some] at hx'
    split at hx'; · cases hx'
    rename_i hne'
    cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
    | none => simp [hinf] at hx'
    | some infos =>
    simp only [hinf, Option.bind_some, pure] at hx'
    have hil := (option_mapM_spec _ _ infos hinf).1
    have hal : ∀ f ∈ infos, 1 ≤ f.align := by
      intro f hf
      obtain ⟨jj, hj, rfl⟩ := List.mem_iff_getElem.mp hf
      exact align_pos D _ _ _ ((option_mapM_spec _ _ infos hinf).2 jj (by omega) hj)
    obtain ⟨_, _, _, _, e4, _, _⟩ := cf_fold infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal
    rw [← containerFields_eq] at e4
    generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx' e4
    obtain ⟨recs, at_, sz, lg⟩ := cf
    simp only at hx' e4
    have hfl : 1 ≤ fs.length := by
      cases fs with
      | nil => simp at hne'
      | cons _ _ => simp
    split at hx'
    · cases hx'; simp [Builder.finish]
    · cases hx'; simp only [Builder.finish] at hs'; omega

/-- A fixed-size vector holds its elements one after another, each `mem_size` bytes. -/
theorem vector_fixed (D : Descriptor) (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindVector) (hs : n.sszSize ≠ 0) (en : TypeNode)
    (hen : D.node? n.element = some en) : n.length * en.memSize = n.memSize := by
  obtain ⟨n', x, hn', hx, hs', hm, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (Or.inl hk)
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos (Or.inl hk)] at hx'
  cases he : Builder.info D D.nodesCount n.element with
  | none => simp [hen, he, bind] at hx'
  | some e =>
  simp only [hen, he, bind, Option.bind_some, pure] at hx'
  obtain ⟨_, cm, _⟩ := child_info D hN _ en e hen he
  split at hx'
  · cases hx'; simp only [Builder.finish] at hm; rw [hm, cm]
  · cases hx'; simp [Builder.finish] at hs'; exact absurd hs' hs

end Ssz.Proofs.Reference.ChildBuild
