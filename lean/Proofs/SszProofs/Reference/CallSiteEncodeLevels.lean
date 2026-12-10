import SszProofs.Reference.CallSiteBounds
import SszProofs.Reference.EncodeComposesNodes
import SszReference.Contract.ssz_encode_value
import SszReference.Contract.ssz_decode_value

/-!
Call-site lemmas, part 7d: the levels, measure and stack of the self recursion of
`ssz_encode_value`.

Every recursive call of the walk (`encElems`, `encFixedPass`, `encVarPass`) is on the
element node `n.element` of a `Vector` or `List` node `n`, or on the node of a field of
a container node `n` (`fieldRecs D n`). Both have fewer `levels` than `n`
(`elem_levels_lt`, `field_levels_lt`), so `levelsOf D node` is a measure that strictly
decreases along each call, and the levels conjunct of the child's entry holds.

Stack: `ssz_encode_value` takes 144 bytes per frame (`EncodeValue.stack`), so a call on a
node of `ℓ` levels uses at most `ℓ × 144` bytes (`encStack`); `encStack_call` is the
inequality of the induction step (own frame + callee bound ≤ caller bound) and
`enc_stack` bounds it by the contract's `stackBound` for every entry.
-/
namespace Ssz.Proofs.Reference.CallSite.EncodeLevels

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract Ssz.Contract.L0
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleSeq
  Ssz.Proofs.Reference.ChildBuild Ssz.Proofs.Reference.CallSite.Measure

/-- The element node of a `Vector` or `List` node has fewer levels. -/
theorem elem_levels_lt (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList) : levelsOf D n.element + 1 ≤ levelsOf D i := by
  obtain ⟨n', x, hn', hx, _, _, _, _, _, _, _, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (hk.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h)))
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos hk] at hx'
  cases hen : D.node? n.element with
  | none => simp [hen, bind] at hx'
  | some en =>
  cases he : Builder.info D D.nodesCount n.element with
  | none => simp [hen, he, bind] at hx'
  | some e =>
  simp only [hen, he, bind, Option.bind_some, pure] at hx'
  rw [levelsOf_of D _ _ he]
  split at hx' <;>
    (cases hx'; exact levels_lt D i _ hx [e.levels] (by simp only [Builder.finish]) _ (List.mem_singleton.mpr rfl))

/-- The node of each field of a container node has fewer levels. -/
theorem field_levels_lt (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (f : TypeField) (hf : f ∈ fieldRecs D n) : levelsOf D f.node + 1 ≤ levelsOf D i := by
  obtain ⟨n', x, hn', hx, _, _, _, _, _, _, _, hcont, _, _, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨_, fs, hfs, _, _⟩ := hcont hk
  rw [EncodeComposes.fieldRecs_eq D n fs hfs] at hf
  obtain ⟨k, hkf, rfl⟩ := List.mem_iff_getElem.mp hf
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (Or.inr (Or.inr hk))
  have k7 : ¬(n.kind = kindVector ∨ n.kind = kindList) := by rw [hk]; decide
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_neg k7, if_pos hk] at hx'
  simp only [hfs, bind, Option.bind_some] at hx'
  split at hx'; · cases hx'
  cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
  | none => simp [hinf] at hx'
  | some infos =>
  simp only [hinf, Option.bind_some, pure] at hx'
  obtain ⟨hil, higet⟩ := option_mapM_spec _ _ infos hinf
  have hyk := higet k hkf (by omega)
  rw [levelsOf_of D _ _ hyk]
  generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx'
  obtain ⟨recs, at_, sz, lg⟩ := cf
  simp only at hx'
  have hki : k < infos.length := by omega
  have hmem : (infos[k]'hki).levels ∈ infos.map (·.levels) := List.mem_map.mpr ⟨_, List.getElem_mem hki, rfl⟩
  split at hx' <;> (cases hx'; exact levels_lt D i _ hx (infos.map (·.levels)) (by simp only [Builder.finish]) _ hmem)

/-! ## Measure and stack of the self recursion -/

/-- The measure of a call of `ssz_encode_value`: the levels of its node. -/
def encMeasure (m : Memory) (a : EncodeValue.Args) : Nat := levelsOf (EncodeValue.D m a) (EncodeValue.nodeIndex m a)

/-- The stack a call on a node of `l` levels uses: one 144-byte frame per level. -/
def encStack (l : Nat) : Nat := l * 144

theorem encStack_call {l l' : Nat} (hl : l' + 1 ≤ l) : 144 + encStack l' ≤ encStack l := by
  unfold encStack
  have := Nat.mul_le_mul_right 144 hl
  rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- For every entry, `1 ≤ ℓ` (the node is valid) and `encStack ℓ` is at most the contract's
`stackBound`. -/
theorem enc_stack (isa : Isa) {m : Memory} {a : EncodeValue.Args} (he : EncodeValue.entry m a) :
    1 ≤ encMeasure m a ∧ encStack (encMeasure m a) ≤ EncodeValue.spec.stackBound isa m a := by
  obtain ⟨hx, _, _, _, hsv, _, _, _, _, _, _, _, _, hlv⟩ := he
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hx.1
    obtain ⟨_, y, _, hy, _⟩ := hN _ hsv.1
    unfold encMeasure levelsOf EncodeValue.D
    rw [hy]; exact Bounds.info_levels_pos _ _ _ _ hy
  · have hlv' : encMeasure m a ≤ Builder.maxLevels := hlv
    show encStack (encMeasure m a) ≤ EncodeValue.stack isa
    unfold encStack EncodeValue.stack
    cases isa <;> exact Nat.mul_le_mul_right 144 hlv'

/-! ## `ssz_decode_value` -/

/-- The measure of a call of `ssz_decode_value`: the levels of its node. Its recursive calls
are on element and field nodes too, so `elem_levels_lt` and `field_levels_lt` lower it. -/
def decMeasure (m : Memory) (a : DecodeValue.Args) : Nat := levelsOf (DecodeValue.D m a) (DecodeValue.nodeIndex m a)

/-- For every entry, `1 ≤ ℓ ≤ 12`. The calls take at most two frames for each level, within
the contract's `stackBound` (`DecodeValue.decodeStack`; `CallSite.DecodeBounds.dv_stack_spec`). -/
theorem dec_levels {m : Memory} {a : DecodeValue.Args} (he : DecodeValue.entry m a) :
    1 ≤ decMeasure m a ∧ decMeasure m a ≤ Builder.maxLevels := by
  obtain ⟨hx, hnode, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlv, _⟩ := he
  refine ⟨?_, hlv⟩
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hx.1
  obtain ⟨k, hk, hka⟩ := hnode
  have hi : DecodeValue.nodeIndex m a = k := by
    show (DecodeValue.D m a).nodeIndex a.node = k
    rw [hka]; exact MerkleLevels.nodeIndex_nodeAddr _ _
  obtain ⟨_, y, _, hy, _⟩ := hN k hk
  unfold decMeasure levelsOf DecodeValue.D
  rw [hi, hy]; exact Bounds.info_levels_pos _ _ _ _ hy

end Ssz.Proofs.Reference.CallSite.EncodeLevels
