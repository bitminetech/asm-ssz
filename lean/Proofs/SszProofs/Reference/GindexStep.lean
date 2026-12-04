import SszProofs.Reference.GindexEth
import SszProofs.Reference.GindexSpine
import SszProofs.Reference.MerkleFixed

/-!
One loop turn of `Reference.gindexWalk` against EthLib's `Desc.resolveStep`.
-/
namespace Ssz.Proofs.Reference.GindexStep

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.GindexArith Ssz.Proofs.Reference.GindexEth Ssz.Proofs.Reference.MerkleNodes
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.GindexSpine

/-- The walk state `st` stands for EthLib type `d` at the exact index `A`. -/
def Inv (D : Descriptor) (st : GState) (d : Desc) (A : Nat) : Prop :=
  1 ≤ A ∧ Rel st.index st.over A ∧
    ((st.packed = true ∧ (d = .bool ∨ ∃ w, d = .uint w)) ∨
      (st.packed = false ∧ ∃ g, D.desc g st.node = some d))

/-- One turn agrees with EthLib's step: the same refusal, the mixed-in length, or the
same relative index and a state that stands for the child type. -/
def StepRel (D : Descriptor) (st : GState) (d : Desc) (A s : Nat) (last : Bool) : Prop :=
  (∃ e, d.resolveStep (toStep s) = .error e ∧ gindexStep D st s last = .fail (codeOf e)) ∨
  (∃ idx, d.resolveStep (toStep s) = .ok (idx, none) ∧ 1 ≤ idx ∧
    (last = true → ∃ st', gindexStep D st s last = .stop st' ∧ Rel st'.index st'.over (cat A idx)) ∧
    (last = false → gindexStep D st s last = .fail Status.NO_PARTS_MIXIN)) ∨
  (∃ idx child st', d.resolveStep (toStep s) = .ok (idx, some child) ∧ 1 ≤ idx ∧
    gindexStep D st s last = .next st' ∧ Inv D st' child (cat A idx))

theorem nodeRec_eq {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) : nodeRec D i = n := by
  unfold Descriptor.node? at hn
  split at hn
  · cases hn; rfl
  · cases hn

theorem fieldRec_eq {D : Descriptor} {k : Nat} (hk : k < D.fieldsCount) :
    (D.field? k).getD default = fieldRec D k := by
  unfold Descriptor.field?; rw [if_pos hk]; rfl

/-! ## The walk's turn -/

theorem walk_noParts (D : Descriptor) (st : GState) (s : Nat) (last : Bool)
    (h : st.packed = true ∨ (nodeRec D st.node).kind ≤ kindBoolean) :
    gindexStep D st s last = .fail Status.NO_PARTS := by
  unfold gindexStep
  rcases h with h | h
  · simp [h]
  · by_cases hp : st.packed = true
    · simp [hp]
    · simp [hp, h]

theorem walk_len (D : Descriptor) (st : GState) (last : Bool) (n : TypeNode) (hp : st.packed = false)
    (hn : nodeRec D st.node = n) (hk : ¬n.kind ≤ kindBoolean) :
    gindexStep D st stepLength last =
      if isListKind n.kind then
        (if !last then .fail Status.NO_PARTS_MIXIN
        else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) })
      else .fail Status.NO_MIXIN := by
  rw [gindexStep]; dsimp only; rw [hn]
  simp only [hp, Bool.false_eq_true, if_false, hk, if_true]

/-- A position turn that EthLib accepts. -/
theorem finish_pos (D : Descriptor) (st : GState) (d : Desc) (A s : Nat) (last : Bool) (n : TypeNode)
    (hA : 1 ≤ A) (hrel : Rel st.index st.over A) (hp : st.packed = false) (hn : nodeRec D st.node = n)
    (hk : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields)
    (hsp : n.chunks ≠ chunksSpine) (c next : Nat) (pk : Bool) (child : Desc)
    (hleaf : gindexLeaf D st n s = .ok (c, next, pk)) (hc : c < 2 ^ treeDepth n.chunks)
    (ht : treeDepth n.chunks ≤ 64)
    (hrs : d.resolveStep (toStep s) =
      .ok (2 ^ (if isListKind n.kind then treeDepth n.chunks + 1 else treeDepth n.chunks) + c, some child))
    (hchild : (pk = true ∧ (child = .bool ∨ ∃ w, child = .uint w)) ∨ (pk = false ∧ ∃ g, D.desc g next = some child)) :
    StepRel D st d A s last := by
  have hK1 : 1 ≤ 2 ^ (if isListKind n.kind then treeDepth n.chunks + 1 else treeDepth n.chunks) + c :=
    Nat.le_add_right_of_le Nat.one_le_two_pow
  have hcK : c < 2 ^ (if isListKind n.kind then treeDepth n.chunks + 1 else treeDepth n.chunks) := by
    split
    · rw [Nat.pow_succ]; omega
    · exact hc
  have hstep : ∃ st', gindexStep D st s last = .next st' ∧ st'.node = next ∧ st'.packed = pk ∧
      Rel st'.index st'.over (cat A (2 ^ (if isListKind n.kind then treeDepth n.chunks + 1
        else treeDepth n.chunks) + c)) := by
    rw [cat_pow A _ c hcK]
    rw [gindexStep]; dsimp only; rw [hn]
    simp only [hp, Bool.false_eq_true, if_false, hk, hs, hs2, hleaf, hsp]
    generalize treeDepth n.chunks = t at hc ht
    by_cases hL : isListKind n.kind = true
    · have h1 := rel_double st.index st.over A hrel
      have h2 := rel_shift _ _ (A * 2) c t h1 hc ht
      rw [show A * 2 * 2 ^ t = A * 2 ^ (t + 1) by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ t)]] at h2
      by_cases h0 : t = 0
      · simp only [hL, h0, if_true] at h2 ⊢; exact ⟨_, rfl, rfl, rfl, h2⟩
      · simp only [hL, h0, if_true, if_false] at h2 ⊢; exact ⟨_, rfl, rfl, rfl, h2⟩
    · have h2 := rel_shift _ _ A c t hrel hc ht
      by_cases h0 : t = 0
      · simp only [hL, h0, if_true, Bool.false_eq_true, if_false] at h2 ⊢; exact ⟨_, rfl, rfl, rfl, h2⟩
      · simp only [hL, h0, Bool.false_eq_true, if_false] at h2 ⊢; exact ⟨_, rfl, rfl, rfl, h2⟩
  obtain ⟨st', h1, h2, h3, h4⟩ := hstep
  refine Or.inr (Or.inr ⟨_, child, st', hrs, hK1, h1, cat_pos A _ hA, h4, ?_⟩)
  rw [h2, h3]; exact hchild

theorem toStep_len : toStep stepLength = .length := by simp [toStep]

theorem toStep_pos (s : Nat) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields) : toStep s = .position s := by
  simp [toStep, hs, hs2]

theorem toStep_active : toStep stepActiveFields = .activeFields := by
  simp [toStep, stepActiveFields, stepLength]

theorem len_other (D : Descriptor) (st : GState) (d : Desc) (A : Nat) (last : Bool) (n : TypeNode)
    (hp : st.packed = false) (hn : nodeRec D st.node = n) (hk : ¬n.kind ≤ kindBoolean)
    (hL : isListKind n.kind = false) (hrs : d.resolveStep .length = .error .noMixin) :
    StepRel D st d A stepLength last :=
  Or.inl ⟨.noMixin, by rw [toStep_len, hrs], by rw [walk_len D st last n hp hn hk, hL]; rfl⟩

theorem len_list (D : Descriptor) (st : GState) (d : Desc) (A : Nat) (last : Bool) (n : TypeNode)
    (hrel : Rel st.index st.over A) (hp : st.packed = false) (hn : nodeRec D st.node = n)
    (hk : ¬n.kind ≤ kindBoolean) (hL : isListKind n.kind = true) (hrs : d.resolveStep .length = .ok (3, none)) :
    StepRel D st d A stepLength last := by
  refine Or.inr (Or.inl ⟨3, by rw [toStep_len, hrs], by decide, ?_, ?_⟩)
  · intro hl
    subst hl
    rw [walk_len D st true n hp hn hk, hL]
    refine ⟨_, rfl, ?_⟩
    rw [show (3 : Nat) = 2 ^ 1 + 1 by rfl, cat_pow A 1 1 (by decide), Nat.pow_one]
    exact rel_double_one _ _ _ hrel
  · intro hl
    subst hl
    rw [walk_len D st false n hp hn hk, hL]
    rfl

theorem err_pos (D : Descriptor) (st : GState) (d : Desc) (A s : Nat) (last : Bool) (n : TypeNode)
    (hp : st.packed = false) (hn : nodeRec D st.node = n) (hk : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength)
    (hs2 : s ≠ stepActiveFields)
    (e : Err) (hleaf : gindexLeaf D st n s = .error (codeOf e)) (hrs : d.resolveStep (.position s) = .error e) :
    StepRel D st d A s last := by
  refine Or.inl ⟨e, by rw [toStep_pos s hs hs2, hrs], ?_⟩
  rw [gindexStep]; dsimp only; rw [hn]
  simp only [hp, Bool.false_eq_true, if_false, hk, hs, hs2, hleaf]

theorem u64_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := MerklePacked.readLE_lt m 8 _

theorem len_lt (D : Descriptor) (i : Nat) : (nodeRec D i).length < 2 ^ 64 :=
  MerklePacked.readLE_lt D.mem 8 _

theorem chunks_lt (D : Descriptor) (i : Nat) : (nodeRec D i).chunks < 2 ^ 64 :=
  MerklePacked.readLE_lt D.mem 8 _

/-! ## The step `SSZ_STEP_ACTIVE_FIELDS` and the spine turn -/

theorem walk_active (D : Descriptor) (st : GState) (last : Bool) (n : TypeNode) (hp : st.packed = false)
    (hn : nodeRec D st.node = n) (hk : ¬n.kind ≤ kindBoolean) :
    gindexStep D st stepActiveFields last =
      if n.kind = kindContainer ∧ n.chunks = chunksSpine then
        (if !last then .fail Status.NO_PARTS_MIXIN
        else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) })
      else .fail Status.NO_MIXIN := by
  have hne : stepActiveFields ≠ stepLength := by decide
  rw [gindexStep]; dsimp only; rw [hn]
  simp only [hp, Bool.false_eq_true, if_false, hk, if_true, hne]

theorem act_other (D : Descriptor) (st : GState) (d : Desc) (A : Nat) (last : Bool) (n : TypeNode)
    (hp : st.packed = false) (hn : nodeRec D st.node = n) (hk : ¬n.kind ≤ kindBoolean)
    (hnp : ¬(n.kind = kindContainer ∧ n.chunks = chunksSpine))
    (hrs : d.resolveStep .activeFields = .error .noMixin) :
    StepRel D st d A stepActiveFields last :=
  Or.inl ⟨.noMixin, by rw [toStep_active, hrs], by rw [walk_active D st last n hp hn hk, if_neg hnp]; rfl⟩

theorem act_prog (D : Descriptor) (st : GState) (d : Desc) (A : Nat) (last : Bool) (n : TypeNode)
    (hrel : Rel st.index st.over A) (hp : st.packed = false) (hn : nodeRec D st.node = n)
    (hk : ¬n.kind ≤ kindBoolean) (hnp : n.kind = kindContainer ∧ n.chunks = chunksSpine)
    (hrs : d.resolveStep .activeFields = .ok (3, none)) :
    StepRel D st d A stepActiveFields last := by
  refine Or.inr (Or.inl ⟨3, by rw [toStep_active, hrs], by decide, ?_, ?_⟩)
  · intro hl
    subst hl
    rw [walk_active D st true n hp hn hk, if_pos hnp]
    refine ⟨_, rfl, ?_⟩
    rw [show (3 : Nat) = 2 ^ 1 + 1 by rfl, cat_pow A 1 1 (by decide), Nat.pow_one]
    exact rel_double_one _ _ _ hrel
  · intro hl
    subst hl
    rw [walk_active D st false n hp hn hk, if_pos hnp]
    rfl

theorem spineTurn_node (st : GState) (leaf next : Nat) (pk : Bool) : (spineTurn st leaf next pk).node = next := by
  unfold spineTurn; split <;> (try split) <;> rfl

theorem spineTurn_packed (st : GState) (leaf next : Nat) (pk : Bool) : (spineTurn st leaf next pk).packed = pk := by
  unfold spineTurn; split <;> (try split) <;> rfl

/-- A position turn on a progressive node: the leaf goes on the spine. -/
theorem finish_spine (D : Descriptor) (st : GState) (d : Desc) (A s : Nat) (last : Bool) (n : TypeNode)
    (hA : 1 ≤ A) (hrel : Rel st.index st.over A) (hp : st.packed = false) (hn : nodeRec D st.node = n)
    (hk : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields)
    (hsp : n.chunks = chunksSpine) (c next : Nat) (pk : Bool) (child : Desc)
    (hleaf : gindexLeaf D st n s = .ok (c, next, pk)) (hc : c < 2 ^ 64)
    (hrs : d.resolveStep (toStep s) = .ok (progressiveChunkGindex c, some child))
    (hchild : (pk = true ∧ (child = .bool ∨ ∃ w, child = .uint w)) ∨ (pk = false ∧ ∃ g, D.desc g next = some child)) :
    StepRel D st d A s last := by
  refine Or.inr (Or.inr ⟨_, child, spineTurn st c next pk, hrs, progressiveChunkGindex_pos hc, ?_,
    cat_pos A _ hA, rel_spine st A c next pk hA hrel hc, ?_⟩)
  · rw [gindexStep]; dsimp only; rw [hn]
    simp only [hp, Bool.false_eq_true, if_false, hk, hs, hs2, hleaf, hsp, if_true]
  · rw [spineTurn_node, spineTurn_packed]; exact hchild

end Ssz.Proofs.Reference.GindexStep
