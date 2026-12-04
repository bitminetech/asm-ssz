import SszProofs.Reference.MerkleReaders

/-!
The induction statements of `MerkleComposes`, one per value reader, and the
sequences of elements read in place.
-/
namespace Ssz.Proofs.Reference.MerkleSeq

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleLevels
  Ssz.Proofs.Reference.MerkleReaders

/-- Every node of the descriptor holds what the builder writes. -/
def AllValid (D : Descriptor) : Prop := ∀ j, j < D.nodesCount → D.NodeValid j

/-- The depth of the tree of node `i`, as `ssz_value_level` sets it. -/
def depthOf (D : Descriptor) (i : Nat) : Nat := depthFor ((D.node? i).getD default).chunks

/-- In-place values of fixed-size types. -/
def FixedOk (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ i p v g d q, readFixed D m r i p = some v → D.desc g i = some d →
    Corr D m (valueLevel D m i ⟨p, q, formPlace⟩) d v

/-- Parts of variable-size types. -/
def PartOk (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ i a cap cnt v g d, readPart D m r i a cap cnt = some v → D.desc g i = some d →
    Corr D m (partLevel D (depthOf D i) i a cnt) d v

/-- Values of variable-size types with a size header. -/
def VarOk (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ i v s val g d q form, form ≠ formPlace → readVar D m r i v s = some val → D.desc g i = some d →
    Corr D m (valueLevel D m i ⟨v, q, form⟩) d val

/-- Nested values: their size is their header. -/
def NestedOk (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ i v cap val s, readNested D m r i v cap = some (val, s) →
    s = u64At m v ∧ ∀ g d q, D.desc g i = some d → Corr D m (valueLevel D m i ⟨v, q, formNested⟩) d val

/-- Consecutive nested values, stepped by their size headers. -/
def SeqOk (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ e a cap cnt vs, readNestedSeq D m r e a cap cnt = some vs →
    vs.length = cnt ∧ ∀ g d, D.desc g e = some d →
      ∀ k (h : k < vs.length),
        Corr D m (valueLevel D m e ⟨walkFrom m k a, walkFrom m k a, formNested⟩) d vs[k]

theorem nesting_pos (d : Desc) : 1 ≤ d.nesting := by
  cases d <;> simp [Desc.nesting]

theorem deepest_le : ∀ (ds : List Desc) k (h : k < ds.length), ds[k].nesting ≤ Desc.deepestNesting ds
  | d :: ds, 0, _ => by simp only [Desc.deepestNesting, List.getElem_cons_zero]; exact Nat.le_max_left _ _
  | d :: ds, k + 1, h => by
    simp only [Desc.deepestNesting, List.getElem_cons_succ]
    have := deepest_le ds k (by simpa using h)
    omega

/-- A basic node: its EthLib type is basic, of its own width. -/
theorem basic_desc (D : Descriptor) (hN : AllValid D) (g j : Nat) (en : TypeNode) (ed : Desc)
    (hn : D.node? j = some en) (hb : Descriptor.isBasicKind en.kind = true) (hd : D.desc g j = some ed) :
    ed.isBasic = true ∧ ed.itemLength = en.sszSize ∧ en.memSize = en.sszSize ∧ en.sszSize ≠ 0 := by
  have hv := hN j (node_lt hn)
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  rw [desc_succ D g j en hn] at hd
  by_cases hu : en.kind = kindUint
  · obtain ⟨hs, hm, _, h1, _⟩ := node_uint hv hn hu
    rw [if_pos hu] at hd; cases hd
    exact ⟨rfl, by simp [Desc.itemLength, hs], by omega, by omega⟩
  · have hk : en.kind = kindBoolean := by
      simp [Descriptor.isBasicKind] at hb; rcases hb with hb | hb
      · exact absurd hb hu
      · exact hb
    obtain ⟨hs, hm, _⟩ := node_bool hv hn hk
    rw [if_neg hu, if_pos hk] at hd; cases hd
    exact ⟨rfl, by simp [Desc.itemLength, hs], by omega, by omega⟩

/-- A sequence of in-place elements: packed basic elements, or roots of fixed-size values. -/
theorem corr_seq_fixed (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat) (ihF : FixedOk D m r)
    (e : Nat) (en : TypeNode) (hen : D.node? e = some en) (g : Nat) (ed : Desc) (hed : D.desc g e = some ed)
    (d : Desc) (vs : List Value) (N depth a mixin length : Nat) (mix : Option ByteArray)
    (hl : merkleLayout d (.seq vs) = sequenceLayout ed vs (some N) mix) (room : vs.length ≤ N)
    (hreads : ∀ k (h : k < vs.length), readFixed D m r e (a + k * en.memSize) = some vs[k])
    (hmix : MixOk (packedLevel 0 0 0 mixin length) mix)
    (hdepth : depth = depthFor (if Descriptor.isBasicKind en.kind then (N * en.sszSize + 31) / 32 else N))
    (hcap : (if Descriptor.isBasicKind en.kind then (N * en.sszSize + 31) / 32 else N) ≤ 2 ^ 63)
    (hnest : ed.nesting + 1 ≤ d.nesting) :
    Corr D m (elementsLevel D depth e a vs.length mixin length) d (.seq vs) := by
  unfold elementsLevel
  simp only [hen, Option.getD_some]
  by_cases hbk : Descriptor.isBasicKind en.kind = true
  · obtain ⟨hbe, hw, hms, hs⟩ := basic_desc D hN g e en ed hen hbk hed
    rw [if_pos ⟨hs, hbk⟩]
    rw [if_pos hbk] at hdepth hcap
    apply corr_seq_packed D m d ed vs N a en.sszSize depth mixin length mix hl hbe hw room hdepth hcap hmix
    intro k hk
    have := (basic_read D m hN r g e (a + k * en.memSize) en vs[k] ed hen hbk (hreads k hk) hed).1
    rwa [hms] at this
  · have hbe : ed.isBasic = false := by rw [desc_isBasic D g e en ed hen hed]; simpa using hbk
    rw [if_neg hbk] at hdepth hcap
    have hl' := (hl.trans (sequenceLayout_nested ed vs N mix hbe))
    have hfix : ∀ k, k < vs.length → en.sszSize ≠ 0 := by
      intro k hk
      obtain ⟨en', hen', hs⟩ := readFixed_node D m r e _ _ (hreads k hk)
      rw [hen] at hen'; cases hen'; exact hs
    split
    · rename_i h; exact absurd h.2 hbk
    split
    · rename_i hs
      apply Corr.nested _ d (.seq vs) (vs.map fun v => (ed, v)) N mix hl'
        (by exact (by decide : modeFixed ≠ modePacked)) (by exact (by decide : modeFixed ≠ modePositions))
        (by simp) (by simp [hdepth]) hcap (by simpa using room) (by exact hmix)
        (fun k hk => by simpa using hnest)
      intro k hk
      rw [childLevel_fixed D m _ e k rfl rfl]
      have hk' : k < vs.length := by simpa using hk
      simp only [List.getElem_map]
      exact ihF e _ (vs[k]'hk') g ed _ (hreads k hk') hed
    · rename_i hs
      apply Corr.nested _ d (.seq vs) (vs.map fun v => (ed, v)) N mix hl'
        (by exact (by decide : modeVariable ≠ modePacked)) (by exact (by decide : modeVariable ≠ modePositions))
        (by simp) (by simp [hdepth]) hcap (by simpa using room) (by exact hmix)
        (fun k hk => by simpa using hnest)
      intro k hk
      exact absurd (hfix k (by simpa using hk)) hs

/-- A progressive sequence of in-place elements: packed basic elements, or roots of fixed-size
values, on the spine. -/
theorem corr_seq_fixed_spine (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat) (ihF : FixedOk D m r)
    (e : Nat) (en : TypeNode) (hen : D.node? e = some en) (g : Nat) (ed : Desc) (hed : D.desc g e = some ed)
    (d : Desc) (vs : List Value) (depth a mixin length : Nat) (mix : Option ByteArray)
    (hl : merkleLayout d (.seq vs) = sequenceLayout ed vs none mix)
    (hreads : ∀ k (h : k < vs.length), readFixed D m r e (a + k * en.memSize) = some vs[k])
    (hmix : MixOk (packedLevel 0 0 0 mixin length) mix)
    (hdepth : depth = depthSpine)
    (hnest : ed.nesting + 1 ≤ d.nesting) :
    Corr D m (elementsLevel D depth e a vs.length mixin length) d (.seq vs) := by
  unfold elementsLevel
  simp only [hen, Option.getD_some]
  by_cases hbk : Descriptor.isBasicKind en.kind = true
  · obtain ⟨hbe, hw, hms, hs⟩ := basic_desc D hN g e en ed hen hbk hed
    rw [if_pos ⟨hs, hbk⟩]
    apply corr_seq_packed_spine D m d ed vs a en.sszSize depth mixin length mix hl hbe hw hdepth hmix
    intro k hk
    have := (basic_read D m hN r g e (a + k * en.memSize) en vs[k] ed hen hbk (hreads k hk) hed).1
    rwa [hms] at this
  · have hbe : ed.isBasic = false := by rw [desc_isBasic D g e en ed hen hed]; simpa using hbk
    have hl' := (hl.trans (sequenceLayout_nested_none ed vs mix hbe))
    have hfix : ∀ k, k < vs.length → en.sszSize ≠ 0 := by
      intro k hk
      obtain ⟨en', hen', hs⟩ := readFixed_node D m r e _ _ (hreads k hk)
      rw [hen] at hen'; cases hen'; exact hs
    split
    · rename_i h; exact absurd h.2 hbk
    split
    · rename_i hs
      apply Corr.nestedSpine _ d (.seq vs) (vs.map fun v => (ed, v)) mix hl'
        (by exact (by decide : modeFixed ≠ modePacked)) (by exact (by decide : modeFixed ≠ modePositions))
        (by simp) (by simp [hdepth]) (by exact hmix) (fun k hk => by simpa using hnest)
      intro k hk
      rw [childLevel_fixed D m _ e k rfl rfl]
      have hk' : k < vs.length := by simpa using hk
      simp only [List.getElem_map]
      exact ihF e _ (vs[k]'hk') g ed _ (hreads k hk') hed
    · rename_i hs
      apply Corr.nestedSpine _ d (.seq vs) (vs.map fun v => (ed, v)) mix hl'
        (by exact (by decide : modeVariable ≠ modePacked)) (by exact (by decide : modeVariable ≠ modePositions))
        (by simp) (by simp [hdepth]) (by exact hmix) (fun k hk => by simpa using hnest)
      intro k hk
      exact absurd (hfix k (by simpa using hk)) hs

end Ssz.Proofs.Reference.MerkleSeq
