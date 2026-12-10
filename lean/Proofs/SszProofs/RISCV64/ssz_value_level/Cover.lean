import SszReference.Reference.ValueLevelWalk
import SszReference.Contract.ssz_value_level

/-! The packed bytes of the level of a valid slot lie inside the bytes of the value
(`packed_cover`). Chain free: copies of the facts of `info_succ`,
`ReadMono.mapM_mono`, `ChildBuild.{info_mono, child_info, vector_fixed}`,
`ChildRead.{nested_facts, seq_facts, part_used}`, `MerklePart.readPart_succ` and
`MerkleWalkBounds.{flat_ssz_le_mem, elements_packed, part_packed, packed_cover}`, so that no
folder needs the `Merkle*` proof chain for this fact. -/

namespace Ssz.Proofs.ValueCover

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0

def AllValid (D : Descriptor) : Prop := ∀ j, j < D.nodesCount → D.NodeValid j

theorem node_lt {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) : i < D.nodesCount := by
  unfold Descriptor.node? at hn
  split at hn
  · assumption
  · cases hn

theorem node_some (D : Descriptor) (i : Nat) (hi : i < D.nodesCount) : ∃ n, D.node? i = some n := by
  unfold Descriptor.node?; simp [hi]

theorem kind_ne_basic {k : Nat} (h : k = kindVector ∨ k = kindList ∨ k = kindContainer) :
    k ≠ kindBoolean ∧ k ≠ kindUint ∧ k ≠ kindByteVector ∧ k ≠ kindByteList ∧ k ≠ kindBitVector ∧
      k ≠ kindBitList := by
  rcases h with h | h | h <;> subst h <;> decide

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


theorem readPart_succ (D : Descriptor) (m : Memory) (r i a cap cnt : Nat) (n : TypeNode)
    (hn : D.node? i = some n) :
    readPart D m (r + 1) i a cap cnt =
      if n.sszSize ≠ 0 then none
      else if n.kind = kindByteList then
        (if cnt ≤ n.length ∧ cnt ≤ cap then some (.bytes (bytesAt m a cnt)) else none)
      else if n.kind = kindBitList then
        (if cnt ≤ n.length ∧ (cnt + 7) / 8 ≤ cap ∧ paddingClear (bytesAt m a ((cnt + 7) / 8)) cnt = true then
          some (.bits (bitsOf (bytesAt m a ((cnt + 7) / 8)) cnt)) else none)
      else if n.kind = kindList ∨ n.kind = kindVector then
        (D.node? n.element).bind fun e =>
          if n.kind = kindList ∧ ¬cnt ≤ n.length then none
          else if n.kind = kindVector ∧ cnt ≠ n.length then none
          else if e.sszSize ≠ 0 then
            (if cnt * e.memSize ≤ cap then
              ((List.range cnt).mapM fun k => readFixed D m r n.element (a + k * e.memSize)).map .seq
            else none)
          else (readNestedSeq D m r n.element a cap cnt).map .seq
      else if n.kind = kindContainer then
        (if cnt = 1 then (readNested D m r i a cap).map Prod.fst else none)
      else none := by
  rw [readPart, hn]
  simp only [Option.bind_some, bind, pure]
  split; · rfl
  split; · split <;> rfl
  split; · split <;> rfl
  split
  · cases D.node? n.element with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      split; · rfl
      split; · rfl
      split
      · split
        · cases (List.range cnt).mapM (fun k => readFixed D m r n.element (a + k * e.memSize)) <;> rfl
        · rfl
      · cases readNestedSeq D m r n.element a cap cnt <;> rfl
  split
  · split
    · cases readNested D m r i a cap with
      | none => rfl
      | some x => rfl
    · rfl
  · rfl


theorem child_info (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (y : Builder.Info)
    (hc : D.node? j = some c) (hy : Builder.info D D.nodesCount j = some y) :
    c.sszSize = y.ssz ∧ c.memSize = y.mem ∧ c.memAlign = y.align ∧ c.valueFixed = y.valueFixed := by
  obtain ⟨c', y', hc', hy', hs, hm, ha, hvf, _⟩ := hN j (node_lt hc)
  rw [hc] at hc'; cases hc'
  have hy2 : Builder.info D (D.nodesCount + 1) j = some y := info_mono D _ j y hy
  have hy3 : Builder.info D (D.nodesCount + 1) j = some y' := hy'
  rw [hy2] at hy3; cases hy3
  exact ⟨hs, hm, ha, hvf⟩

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


/-- A nested value: its size header is its size, a multiple of 8, at least its fixed
part and within the room. -/
theorem nested_facts (D : Descriptor) (m : Memory) (r e v cap : Nat) (x : Value) (s : Nat)
    (h : readNested D m r e v cap = some (x, s)) :
    ∃ r' n, r = r' + 1 ∧ D.node? e = some n ∧ s = u64At m v ∧ s % 8 = 0 ∧ n.valueFixed ≤ s ∧ s ≤ cap ∧
      readVar D m r' e v s = some x := by
  cases r with
  | zero => simp [readNested] at h
  | succ r =>
  cases hn : D.node? e with
  | none => rw [readNested, hn] at h; cases h
  | some n =>
  rw [readNested, hn] at h
  simp only [Option.bind_some, bind, pure] at h
  split at h
  · rename_i hc
    cases hx : readVar D m r e v (u64At m v) with
    | none => rw [hx] at h; cases h
    | some y =>
      rw [hx] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨r, n, rfl, rfl, rfl, hc.1, hc.2.1, hc.2.2, hx⟩
  · cases h

/-- A run of nested values: each value starts at its walk address, inside the room,
and the run ends inside the room. -/
theorem seq_facts (D : Descriptor) (m : Memory) : ∀ (cnt r e a cap : Nat) (vs : List Value),
    readNestedSeq D m r e a cap cnt = some vs →
    a ≤ walkFrom m cnt a ∧ walkFrom m cnt a ≤ a + cap ∧ (a % 8 = 0 → walkFrom m cnt a % 8 = 0) ∧
      ∀ k, k < cnt → ∃ r' x, r' < r ∧
        readNested D m r' e (walkFrom m k a) (a + cap - walkFrom m k a) = some (x, u64At m (walkFrom m k a)) ∧
        a ≤ walkFrom m k a ∧ (a % 8 = 0 → walkFrom m k a % 8 = 0) := by
  intro cnt
  induction cnt with
  | zero =>
    intro r e a cap vs _
    simp only [walkFrom]
    exact ⟨Nat.le_refl _, by omega, id, fun k hk => absurd hk (by omega)⟩
  | succ cnt ih =>
    intro r e a cap vs h
    cases r with
    | zero => simp [readNestedSeq] at h
    | succ r =>
    rw [readNestedSeq_succ] at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, s⟩, hx, rest, hrest, _⟩ := h
    obtain ⟨r', n, hr', hn, hs, hs8, hvf, hcap, hvar⟩ := nested_facts D m r e a cap x s hx
    obtain ⟨i1, i2, i3, i4⟩ := ih (r + 1) e (a + s) (cap - s) rest hrest
    have hw : walkFrom m (cnt + 1) a = walkFrom m cnt (a + s) := by rw [hs]; rfl
    refine ⟨by omega, by omega, fun h8 => by rw [hw]; exact i3 (by omega), ?_⟩
    intro k hk
    cases k with
    | zero =>
      refine ⟨r, x, by omega, ?_, by simp [walkFrom], fun h8 => by simpa [walkFrom] using h8⟩
      simp only [walkFrom, Nat.add_sub_cancel_left]
      rw [← hs]; exact hx
    | succ k =>
      obtain ⟨r'', y, hr'', hy, hle, h8'⟩ := i4 k (by omega)
      have hwk : walkFrom m (k + 1) a = walkFrom m k (a + s) := by rw [hs]; rfl
      refine ⟨r'', y, by omega, ?_, by omega, fun h8 => by rw [hwk]; exact h8' (by omega)⟩
      rw [hwk, show a + cap - walkFrom m k (a + s) = a + s + (cap - s) - walkFrom m k (a + s) by omega]
      exact hy

/-- The entries of a part that reads fit its capacity. -/
theorem part_used (D : Descriptor) (m : Memory) (r i a cap cnt : Nat) (x : Value)
    (h : readPart D m r i a cap cnt = some x) : Contract.L0.partUsed D m i a cnt ≤ cap := by
  cases r with
  | zero => simp [readPart] at h
  | succ r =>
  cases hn : D.node? i with
  | none => rw [readPart, hn] at h; cases h
  | some n =>
  rw [readPart_succ D m r i a cap cnt n hn] at h
  unfold Contract.L0.partUsed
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
      rw [if_neg hs]
      cases hq : readNestedSeq D m r n.element a cap cnt with
      | none => rw [hq] at h; cases h
      | some vs =>
        obtain ⟨_, h2, _⟩ := seq_facts D m cnt r n.element a cap vs hq
        omega
  rw [if_neg k7] at h
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9] at h ⊢
    split at h
    · cases hq : readNested D m r i a cap with
      | none => rw [hq] at h; cases h
      | some y =>
        obtain ⟨_, _, _, _, hs, _, _, hcap, _⟩ := nested_facts D m r i a cap y.1 y.2 hq
        rw [← hs]; exact hcap
    · cases h
  · rw [if_neg k9] at h; cases h

theorem node_info (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c) :
    ∃ x, Builder.info D (D.nodesCount + 1) j = some x ∧ c.sszSize = x.ssz ∧ c.memSize = x.mem ∧
      c.valueFixed = x.valueFixed := by
  obtain ⟨c', x, hc', hx, hs, hm, _, hvf, _⟩ := hN j (node_lt hc)
  rw [hc] at hc'; cases hc'
  exact ⟨x, hx, hs, hm, hvf⟩

/-- In-place storage of a type other than a vector, list or container holds its
serialized bytes: `ssz_size ≤ mem_size`. -/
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
  · rw [if_pos k9] at hp
    simp only [fieldsLevel] at hp
    split at hp <;> simp [modeFields, modePositions, modePacked] at hp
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
      refine ⟨hcnt, _, _, hfits.2.2, by omega, by omega, fun q hq => ?_⟩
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
        rw [hvl] at hp
        simp only [fieldsLevel] at hp
        split at hp <;> simp [modeFields, modePositions, modePacked] at hp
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
        refine ⟨hcnt, s.p, c.memSize, hfits.2, by omega, ?_, hspan⟩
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
      rw [hvl] at hp
      simp only [fieldsLevel] at hp
      split at hp <;> simp [modeFields, modePositions, modePacked] at hp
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
    have hu := part_used D m _ _ _ _ _ _ hx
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


theorem readLE_lt (m : Memory) : ∀ (w p : Nat), readLE m p w < 2 ^ (8 * w)
  | 0, p => by simp [readLE]
  | w + 1, p => by
    show (byteAt m p).toNat + 256 * readLE m (p + 1) w < _
    have ih := readLE_lt m w (p + 1)
    have hb := (byteAt m p).toNat_lt
    have hp : 2 ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hp]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := readLE_lt m 8 a

open Ssz.Contract.ValueLevel in
/-- Under the `ssz_value_level` entry the part address `b + offset` of a place slot of a
variable-size type is below 2^64 (copy of `LevelBounds.value_level_partBelow`). -/
theorem value_level_partBelow (m : Memory) (a : Args) (he : spec.entry m a) :
    (slotRef m a).form = formPlace → (((D m a).node? (nodeIndex m a)).getD default).sszSize = 0 →
      (slotRef m a).b + partOffset m (slotRef m a).p < 2 ^ 64 := by
  intro hf hs
  have hfits := he.2.2.2.2.1.2.2.2
  unfold SlotFits at hfits
  rw [if_pos hf, if_neg (by omega)] at hfits
  omega

end Ssz.Proofs.ValueCover
