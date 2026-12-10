import SszProofs.RISCV64.ssz_child_level.Pos

/-! The shape of the level of an entry of `ssz_child_level` (chain free): which node it belongs
to, and what its `mode` says about `a`, `count` and the walk fields. `csOf` is the child slot as
the code computes it, in every mode. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.Baseline Ssz.Layout Ssz.Reference
open Ssz.Contract.ChildLevel
open Ssz.Contract.L0 (WalkOf LevelOf SlotValid)

local notation "ofN" => BitVec.ofNat 64

/-- The node and slot of leaf `k` of level `L`, as `ssz_child_level` passes them to
`ssz_value_level`: element `k` in place (`SSZ_MODE_FIXED`), nested value `k` of the walk
(`SSZ_MODE_VARIABLE`), the field at layout position `k` (`SSZ_MODE_POSITIONS`; `default` at a gap),
or field `k` of a container (`SSZ_MODE_FIELDS`). -/
def csOf (D : Descriptor) (m : Memory) (L : Level) (k : Nat) : Nat × SlotRef :=
  if L.mode = modeFixed then (D.nodeIndex L.a, ⟨L.b + k * L.c, L.b + k * L.c, formPlace⟩)
  else if L.mode = modeVariable then (D.nodeIndex L.a, ⟨walkFrom m k L.b, walkFrom m k L.b, formNested⟩)
  else if L.mode = modePositions then
    let f := (D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k).getD default
    (f.node, ⟨L.b + f.memOffset, L.b, formPlace⟩)
  else
    let n := (D.node? (D.nodeIndex L.a)).getD default
    let f := (D.field? (n.element + k)).getD default
    (f.node, ⟨L.b + f.memOffset, L.b, formPlace⟩)

theorem csOf_fixed (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (h : L.mode = modeFixed) :
    csOf D m L k = (D.nodeIndex L.a, ⟨L.b + k * L.c, L.b + k * L.c, formPlace⟩) := by
  unfold csOf; rw [if_pos h]

theorem csOf_var (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (h : L.mode = modeVariable) :
    csOf D m L k = (D.nodeIndex L.a, ⟨walkFrom m k L.b, walkFrom m k L.b, formNested⟩) := by
  unfold csOf; rw [if_neg (by rw [h]; decide), if_pos h]

theorem csOf_pos (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (h : L.mode = modePositions) :
    csOf D m L k =
      (((D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k).getD default).node,
        ⟨L.b + ((D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k).getD default).memOffset, L.b,
          formPlace⟩) := by
  unfold csOf; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem csOf_fields (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (h1 : L.mode ≠ modeFixed)
    (h2 : L.mode ≠ modeVariable) (h3 : L.mode ≠ modePositions) :
    csOf D m L k =
      (((D.field? (((D.node? (D.nodeIndex L.a)).getD default).element + k)).getD default).node,
        ⟨L.b + ((D.field? (((D.node? (D.nodeIndex L.a)).getD default).element + k)).getD default).memOffset, L.b,
          formPlace⟩) := by
  unfold csOf; rw [if_neg h1, if_neg h2, if_neg h3]

theorem walkFrom_add' (m : Memory) : ∀ a b v, walkFrom m (a + b) v = walkFrom m b (walkFrom m a v)
  | 0, b, v => by simp [walkFrom]
  | a + 1, b, v => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [walkFrom]
    exact walkFrom_add' m a b (v + u64At m v)

/-! ## The shape of `valueLevel` -/

/-- What a level of node `i` (`n`) can look like. -/
def Shp (D : Descriptor) (i : Nat) (n : TypeNode) (W : Level) : Prop :=
  W.mode = modePacked ∨
  (W.mode = modeFixed ∧ W.a = D.nodeAddr n.element) ∨
  (W.mode = modeVariable ∧ W.a = D.nodeAddr n.element ∧ W.walkI = 0 ∧ W.walkV = W.b) ∨
  (W.mode = modeFields ∧ n.kind = kindContainer ∧ n.chunks ≠ chunksSpine ∧ W.a = D.nodeAddr i ∧
    W.count = n.length) ∨
  (W.mode = modePositions ∧ n.kind = kindContainer ∧ n.chunks = chunksSpine ∧ W.a = D.nodeAddr i ∧
    W.count = D.lastPosition n + 1)

theorem elementsLevel_shp (D : Descriptor) (i : Nat) (n : TypeNode) (depth start count mixin length : Nat) :
    Shp D i n (elementsLevel D depth n.element start count mixin length) := by
  unfold elementsLevel
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

theorem fieldsLevel_shp {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (depth start : Nat) : Shp D i n (fieldsLevel D depth i start) := by
  by_cases hs : n.chunks = chunksSpine
  · rw [Ssz.Proofs.Reference.ChildPositions.fieldsLevel_spine hn hs]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hk, hs, rfl, rfl⟩)))
  · unfold fieldsLevel
    simp only [hn, Option.getD_some, if_neg hs]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hk, hs, rfl, rfl⟩)))

theorem partLevel_shp {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (depth part count : Nat) :
    Shp D i n (partLevel D depth i part count) := by
  unfold partLevel
  simp only [hn, Option.getD_some]
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9]; exact fieldsLevel_shp hn k9 _ _
  rw [if_neg k9]
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4]; exact Or.inl rfl
  rw [if_neg k4]
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6]; exact Or.inl rfl
  rw [if_neg k6]
  by_cases k7 : n.kind = kindList
  · rw [if_pos k7]; exact elementsLevel_shp D i n _ _ _ _ _
  · rw [if_neg k7]; exact elementsLevel_shp D i n _ _ _ _ _

theorem valueLevel_shp {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (m : Memory)
    (s : SlotRef) : Shp D i n (valueLevel D m i s) := by
  unfold valueLevel
  simp only [hn, Option.getD_some]
  by_cases h1 : s.form ≠ formPlace
  · rw [if_pos h1]
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9]; exact fieldsLevel_shp hn k9 _ _
    · rw [if_neg k9]; exact partLevel_shp hn _ _ _
  · rw [if_neg h1]
    by_cases h2 : n.sszSize ≠ 0
    · rw [if_pos h2]
      by_cases k9 : n.kind = kindContainer
      · rw [if_pos k9]; exact fieldsLevel_shp hn k9 _ _
      rw [if_neg k9]
      by_cases k7 : n.kind = kindVector
      · rw [if_pos k7]; exact elementsLevel_shp D i n _ _ _ _ _
      · rw [if_neg k7]; exact Or.inl rfl
    · rw [if_neg h2]; exact partLevel_shp hn _ _ _

/-- The shape of the level of an entry: its mode, and for each mode the facts the code needs. -/
theorem lv_shape {m : Bytes} {a : Args} (he : entry m a) :
    ∃ n, (D m a).node? a.node = some n ∧
      ((L m a).mode = modePacked ∨
      ((L m a).mode = modeFixed ∧ (L m a).a = (D m a).nodeAddr n.element) ∨
      ((L m a).mode = modeVariable ∧ (L m a).a = (D m a).nodeAddr n.element ∧
        (L m a).walkV = walkFrom m (L m a).walkI (L m a).b) ∨
      ((L m a).mode = modeFields ∧ n.kind = kindContainer ∧ n.chunks ≠ chunksSpine ∧
        (L m a).a = (D m a).nodeAddr a.node ∧ (L m a).count = n.length) ∨
      ((L m a).mode = modePositions ∧ n.kind = kindContainer ∧ n.chunks = chunksSpine ∧
        (L m a).a = (D m a).nodeAddr a.node ∧ (L m a).count = (D m a).lastPosition n + 1)) := by
  obtain ⟨-, ⟨hsv, hw⟩, -⟩ := he
  have hi : a.node < (D m a).nodesCount := hsv.1
  obtain ⟨n, hn⟩ : ∃ n, (D m a).node? a.node = some n := by
    unfold Descriptor.node?; simp [hi]
  refine ⟨n, hn, ?_⟩
  have hS := valueLevel_shp hn m a.slot
  rcases hw with hw | ⟨hmv, k, hk, hw⟩
  · rw [hw]
    rcases hS with h | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, ?_⟩))
      simp [h3, h4, walkFrom]
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rw [hw]
    rcases hS with h | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | h | h
    · exact absurd hmv (by rw [h]; decide)
    · exact absurd hmv (by rw [h1]; decide)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩))
    · exact absurd hmv (by rw [h.1]; decide)
    · exact absurd hmv (by rw [h.1]; decide)

/-- A valid slot has its `p` below 2^64. -/
theorem slotValid_p_lt {D : Descriptor} {m : Memory} {i : Nat} {s : SlotRef} (h : SlotValid D m i s) :
    s.p < 2 ^ 64 := by
  obtain ⟨-, -, -, hf⟩ := h
  unfold Ssz.Contract.L0.SlotFits at hf
  dsimp only at hf
  split_ifs at hf with h1 h2
  · unfold Fits at hf; omega
  · unfold Fits at hf; omega
  · unfold Fits at hf; omega

end Ssz.RISCV64.ssz_child_level
