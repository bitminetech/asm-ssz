import SszProofs.X86_64.ssz_value_level.Reader
import SszProofs.Reference.MerkleNodes

/-! The one fact about the reference that this folder takes from the Merkle layer: the packed
bytes of a valid slot's level lie inside the value's bytes (`packed_cover`). Copies of the proofs of
`MerkleWalkBounds2` and `ChildBuild` (pre-progressive snapshot), with `info_succ` from the repaired
`MerkleNodes`, and a `part_used` limited to the packed part kinds (no nested reader lemmas needed). -/
namespace Ssz.X86_64.ssz_value_level.Cover
open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0
open Ssz.Proofs.Reference.MerkleNodes Ssz.X86_64.ssz_value_level.Reader

theorem fieldsLevel_mode (D : Descriptor) (depth i start : Nat) : (fieldsLevel D depth i start).mode ≠ modePacked := by
  unfold fieldsLevel; dsimp only; split <;> simp [modePositions, modeFields, modePacked]

theorem node_some (D : Descriptor) (i : Nat) (hi : i < D.nodesCount) : ∃ n, D.node? i = some n := by
  unfold Descriptor.node?; simp [hi]

/-- The entries of a part that reads and gives a packed level fit its capacity. -/
theorem part_used_packed (D : Descriptor) (m : Memory) (r i a cap cnt depth : Nat) (x : Value)
    (hp : (partLevel D depth i a cnt).mode = modePacked)
    (h : readPart D m r i a cap cnt = some x) : partUsed D m i a cnt ≤ cap := by
  cases r with
  | zero => simp [readPart] at h
  | succ r =>
  cases hn : D.node? i with
  | none => rw [readPart, hn] at h; cases h
  | some n =>
  rw [Reader.readPart_succ D m r i a cap cnt n hn] at h
  unfold partUsed
  simp only [hn, Option.getD_some]
  split at h; · cases h
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4] at h ⊢; split at h; · omega
    · cases h
  rw [if_neg k4] at h ⊢
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6] at h ⊢; split at h; · omega
    · cases h
  rw [if_neg k6] at h ⊢
  by_cases k7 : n.kind = kindList ∨ n.kind = kindVector
  · have k9 : n.kind ≠ kindContainer := by rcases k7 with k | k <;> rw [k] <;> decide
    rw [if_pos k7] at h
    rw [if_neg k9]
    cases hen : D.node? n.element with
    | none => rw [hen] at h; cases h
    | some en =>
    rw [hen, Option.bind_some] at h
    simp only [Option.getD_some]
    split at h; · cases h
    split at h; · cases h
    split at h
    · rename_i hs
      rw [if_pos hs]
      split at h; · assumption
      · cases h
    · rename_i hs
      exfalso
      have hz : en.sszSize = 0 := by simpa using hs
      rcases k7 with k | k <;>
        simp [partLevel, elementsLevel, hn, hen, k, k4, k6, k9, hz, modeVariable, modePacked, kindList, kindVector, kindContainer, kindByteList, kindBitList] at hp
  rw [if_neg k7] at h
  by_cases k9 : n.kind = kindContainer
  · exfalso
    unfold partLevel at hp; rw [hn] at hp; simp only [Option.getD_some, if_pos k9] at hp
    exact absurd hp (fieldsLevel_mode _ _ _ _)
  · rw [if_neg k9] at h; cases h

theorem mapM_mono {α β : Type} (f g : α → Option β) (h : ∀ x y, f x = some y → g x = some y) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → l.mapM g = some ys
  | [], ys, hl => hl
  | x :: l, ys, hl => by
    rw [List.mapM_cons] at hl ⊢
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl ⊢
    obtain ⟨y, hy, rest, hrest, rfl⟩ := hl
    exact ⟨y, h x y hy, rest, mapM_mono f g h l rest hrest, rfl⟩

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
      have hinf' := mapM_mono _ _ (fun f y hy => ih f.node y hy) fs infos hinf
      simp only [hinf, Option.bind_some] at h
      simp only [hinf', Option.bind_some]
      exact h
    · rw [if_neg k9] at h; cases h

/-- A node's numbers are the builder's numbers at one less fuel than `D.fuel`. -/
theorem child_info (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (y : Builder.Info)
    (hc : D.node? j = some c) (hy : Builder.info D D.nodesCount j = some y) :
    c.sszSize = y.ssz ∧ c.memSize = y.mem ∧ c.memAlign = y.align ∧ c.valueFixed = y.valueFixed := by
  obtain ⟨c', y', hc', hy', hs, hm, ha, hvf, _⟩ := hN j (node_lt hc)
  rw [hc] at hc'; cases hc'
  have hy2 : Builder.info D (D.nodesCount + 1) j = some y := info_mono D _ j y hy
  have hy3 : Builder.info D (D.nodesCount + 1) j = some y' := hy'
  rw [hy2] at hy3; cases hy3
  exact ⟨hs, hm, ha, hvf⟩

theorem node_info (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c) :
    ∃ x, Builder.info D (D.nodesCount + 1) j = some x ∧ c.sszSize = x.ssz ∧ c.memSize = x.mem ∧
      c.valueFixed = x.valueFixed := by
  obtain ⟨c', x, hc', hx, hs, hm, _, hvf, _⟩ := hN j (node_lt hc)
  rw [hc] at hc'; cases hc'
  exact ⟨x, hx, hs, hm, hvf⟩

theorem flat_ssz_le_mem (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c)
    (hk : c.kind ≠ kindVector ∧ c.kind ≠ kindContainer) : c.sszSize ≤ c.memSize := by
  obtain ⟨x, hx, h1, h2, _⟩ := node_info D hN j c hc
  rw [h1, h2]
  rw [info_succ D _ j c hc] at hx
  by_cases k1 : c.kind = kindBoolean
  · rw [if_pos k1] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k1] at hx
  by_cases k2 : c.kind = kindUint
  · rw [if_pos k2] at hx
    split at hx
    · cases hx; simp [Builder.finish]
    · cases hx
  rw [if_neg k2] at hx
  by_cases k3 : c.kind = kindByteVector
  · rw [if_pos k3] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k3] at hx
  by_cases k4 : c.kind = kindByteList
  · rw [if_pos k4] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k4] at hx
  by_cases k5 : c.kind = kindBitVector
  · rw [if_pos k5] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k5] at hx
  by_cases k6 : c.kind = kindBitList
  · rw [if_pos k6] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k6] at hx
  by_cases k7 : c.kind = kindVector ∨ c.kind = kindList
  · rw [if_pos k7] at hx
    cases hen : D.node? c.element with
    | none => simp [hen, bind] at hx
    | some en =>
    cases he : Builder.info D D.nodesCount c.element with
    | none => simp [hen, he, bind] at hx
    | some e =>
    simp only [hen, he, bind, Option.bind_some, pure] at hx
    split at hx
    · rename_i hv; exact absurd hv.1 hk.1
    · cases hx; simp [Builder.finish]
  rw [if_neg k7, if_neg hk.2] at hx
  cases hx

/-- A fixed-size vector holds its elements one after another, each `mem_size` bytes. -/
theorem vector_fixed (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode)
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

/-- A packed level of elements: the bytes start at `start`, number `count × ssz_size`
of the element, which is at most `count × mem_size`. -/
theorem elements_packed (D : Descriptor) (hN : AllValid D) (depth e start count mixin length : Nat)
    (hp : (elementsLevel D depth e start count mixin length).mode = modePacked) :
    (elementsLevel D depth e start count mixin length).a = start ∧
      (elementsLevel D depth e start count mixin length).b = count * ((D.node? e).getD default).sszSize ∧
      ((D.node? e).getD default).sszSize ≠ 0 ∧
      ((D.node? e).getD default).sszSize ≤ ((D.node? e).getD default).memSize ∧
      (elementsLevel D depth e start count mixin length).count =
        ((elementsLevel D depth e start count mixin length).b + 31) / 32 := by
  unfold elementsLevel at hp ⊢
  dsimp only at hp ⊢
  split at hp
  · rename_i hb
    rw [if_pos hb]
    cases he : D.node? e with
    | none =>
      exfalso; apply hb.1; simp [he]; rfl
    | some c =>
      simp only [he, Option.getD_some] at hb ⊢
      have hk : c.kind ≠ kindVector ∧ c.kind ≠ kindContainer := by
        have := hb.2
        unfold Descriptor.isBasicKind at this
        simp at this
        rcases this with h | h <;> rw [h] <;> decide
      exact ⟨rfl, rfl, hb.1, flat_ssz_le_mem D hN e c he hk, rfl⟩
  · split at hp <;> simp [modeFixed, modeVariable, modePacked] at hp


/-- A packed level of a part: the bytes start at the part, are at most `partUsed`, and
the count is ceil(length / 32). -/
theorem part_packed (D : Descriptor) (hN : AllValid D) (m : Memory) (depth i part cnt : Nat)
    (hp : (partLevel D depth i part cnt).mode = modePacked) :
    (partLevel D depth i part cnt).a = part ∧ (partLevel D depth i part cnt).b ≤ partUsed D m i part cnt ∧
      (partLevel D depth i part cnt).count = ((partLevel D depth i part cnt).b + 31) / 32 := by
  unfold partLevel at hp ⊢
  unfold partUsed
  dsimp only at hp ⊢
  by_cases k9 : ((D.node? i).getD default).kind = kindContainer
  · rw [if_pos k9] at hp; exact absurd hp (fieldsLevel_mode _ _ _ _)
  rw [if_neg k9] at hp ⊢
  by_cases k4 : ((D.node? i).getD default).kind = kindByteList
  · simp [k4, packedLevel]
  rw [if_neg k4] at hp ⊢
  by_cases k6 : ((D.node? i).getD default).kind = kindBitList
  · simp [k6, packedLevel, kindBitList, kindByteList]
  rw [if_neg k6] at hp ⊢
  rw [if_neg k9]
  have key : ∀ mx ln, (elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).mode = modePacked →
      (elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).a = part ∧
      (elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).b ≤
        (if ((D.node? ((D.node? i).getD default).element).getD default).sszSize ≠ 0 then
          cnt * ((D.node? ((D.node? i).getD default).element).getD default).memSize
        else walkFrom m cnt part - part) ∧
      (elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).count =
        ((elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).b + 31) / 32 := by
    intro mx ln h
    obtain ⟨h1, h2, h3, h4, h5⟩ := elements_packed D hN depth _ part cnt mx ln h
    refine ⟨h1, ?_, h5⟩
    rw [if_pos h3, h2]
    exact Nat.mul_le_mul_left _ h4
  split
  · exact key _ _ (by simpa [*] using hp)
  · exact key _ _ (by simpa [*] using hp)


/-- The packed data of a level for a valid slot lies inside the value's bytes, which
end strictly below 2^64, and its count is ceil(length / 32). -/
theorem packed_cover_lt (D : Descriptor) (hN : AllValid D) (m : Memory) (i : Nat) (s : SlotRef)
    (hs : SlotValid D m i s) (hp : (valueLevel D m i s).mode = modePacked) :
    (valueLevel D m i s).count = ((valueLevel D m i s).b + 31) / 32 ∧
      ∃ x n, x + n < 2 ^ 64 ∧ x ≤ (valueLevel D m i s).a ∧
        (valueLevel D m i s).a + (valueLevel D m i s).b ≤ x + n ∧ ∀ q, Within x n q → slotSpan D m i s q := by
  obtain ⟨hi, hsome, _, hfits⟩ := hs
  obtain ⟨c, hc⟩ := node_some D i hi
  unfold slotValue at hsome
  rw [hc] at hsome
  dsimp only at hsome
  unfold SlotFits at hfits
  simp only [hc, Option.getD_some] at hfits
  by_cases hform : s.form = formPlace
  · rw [if_pos hform] at hsome hfits
    by_cases hz : c.sszSize = 0
    · -- a `PartRef` in place
      rw [if_neg (by omega)] at hfits
      have hvl : valueLevel D m i s =
          partLevel D (depthFor c.chunks) i (s.b + partOffset m s.p) (partCount m s.p) := by
        unfold valueLevel; simp [hc, hform, hz]
      rw [hvl] at hp ⊢
      obtain ⟨ha, hb, hcnt⟩ := part_packed D hN m _ i _ _ hp
      refine ⟨hcnt, _, _, hfits.2.2, by rw [ha], by rw [ha]; omega, fun q hq => ?_⟩
      unfold slotSpan
      simp only [hc, Option.getD_some, hform, if_true, show ¬c.sszSize ≠ 0 by omega, if_false]
      exact Or.inr hq
    · rw [if_pos hz] at hfits
      have hspan : ∀ q, Within s.p c.memSize q → slotSpan D m i s q := by
        intro q hq
        unfold slotSpan
        simp only [hc, Option.getD_some, hform, if_true, hz, ne_eq, not_false_eq_true]
        exact hq
      by_cases k9 : c.kind = kindContainer
      · have hvl : valueLevel D m i s = fieldsLevel D (depthFor c.chunks) i s.p := by
          unfold valueLevel; simp [hc, hform, hz, k9]
        rw [hvl] at hp; exact absurd hp (fieldsLevel_mode _ _ _ _)
      by_cases k7 : c.kind = kindVector
      · have hvl : valueLevel D m i s = elementsLevel D (depthFor c.chunks) c.element s.p c.length 0 0 := by
          unfold valueLevel; simp [hc, hform, hz, k9, k7, kindVector, kindContainer]
        rw [hvl] at hp ⊢
        obtain ⟨ha, hb, hes, hle, hcnt⟩ := elements_packed D hN _ c.element s.p c.length 0 0 hp
        cases hen : D.node? c.element with
        | none => simp [hen] at hes; exact absurd rfl hes
        | some en =>
        simp only [hen, Option.getD_some] at hb hes hle
        have hvm := vector_fixed D hN i c hc k7 hz en hen
        refine ⟨hcnt, s.p, c.memSize, hfits.2, by rw [ha], ?_, hspan⟩
        rw [ha, hb, ← hvm]
        have := Nat.mul_le_mul_left c.length hle
        omega
      · have hvl : valueLevel D m i s = packedLevel (depthFor c.chunks) s.p c.sszSize 0 0 := by
          unfold valueLevel; simp [hc, hform, hz, k9, k7]
        rw [hvl]
        have := flat_ssz_le_mem D hN i c hc ⟨k7, k9⟩
        exact ⟨rfl, s.p, c.memSize, hfits.2, Nat.le_refl _, by simp only [packedLevel]; omega, hspan⟩
  · rw [if_neg hform] at hsome hfits
    split at hsome
    rotate_left; · simp at hsome
    rename_i hv
    split at hsome
    rotate_left; · simp at hsome
    rename_i hvf
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hspan : ∀ q, Within s.p (u64At m s.p) q → slotSpan D m i s q := by
      intro q hq
      unfold slotSpan
      simp only [hform, if_false]
      exact hq
    by_cases k9 : c.kind = kindContainer
    · have hvl : valueLevel D m i s = fieldsLevel D (depthFor c.chunks) i s.p := by
        unfold valueLevel; simp [hc, hform, k9]
      rw [hvl] at hp; exact absurd hp (fieldsLevel_mode _ _ _ _)
    have hvl : valueLevel D m i s =
        partLevel D (depthFor c.chunks) i (s.p + partOffset m (s.p + 8)) (partCount m (s.p + 8)) := by
      unfold valueLevel; simp [hc, hform, k9]
    rw [hvl] at hp ⊢
    obtain ⟨ha, hb, hcnt⟩ := part_packed D hN m _ i _ _ hp
    have hr : valueFuel D = (4 * D.nodesCount + 7) + 1 := by unfold valueFuel; omega
    rw [hr, readVar, hc] at hx
    simp only [Option.bind_some, bind, pure] at hx
    split at hx; · cases hx
    try rw [if_neg k9] at hx
    split at hx
    rotate_left; · cases hx
    rename_i hoff
    have hu := part_used_packed D m _ _ _ _ _ _ _ hp hx
    refine ⟨hcnt, s.p, u64At m s.p, hfits.2, by rw [ha]; omega, by rw [ha]; omega, hspan⟩

/-- The packed data of a level for a valid slot lies inside the value's bytes, which
fit below 2^64, and its count is ceil(length / 32). -/
theorem packed_cover (D : Descriptor) (hN : AllValid D) (m : Memory) (i : Nat) (s : SlotRef)
    (hs : SlotValid D m i s) (hp : (valueLevel D m i s).mode = modePacked) :
    (valueLevel D m i s).count = ((valueLevel D m i s).b + 31) / 32 ∧
      ∃ x n, x + n ≤ 2 ^ 64 ∧ x ≤ (valueLevel D m i s).a ∧
        (valueLevel D m i s).a + (valueLevel D m i s).b ≤ x + n ∧ ∀ q, Within x n q → slotSpan D m i s q := by
  obtain ⟨hc, x, n, hx, h1, h2, h3⟩ := packed_cover_lt D hN m i s hs hp
  exact ⟨hc, x, n, Nat.le_of_lt hx, h1, h2, h3⟩

end Ssz.X86_64.ssz_value_level.Cover
