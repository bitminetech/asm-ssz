import SszProofs.Reference.SubtreeWalk
import SszProofs.Reference.ChildShape
import SszReference.Contract.ssz_subtree_root

/-!
`ssz_subtree_root` through its loop-level reference:

- the work area split (`subtree_work`): the size, the frontier of `depth + 1` nodes and
  the node `h` fit in the work area; the leaf work starts at `work + 8 + 32 × (depth + 2)`,
  a multiple of 8, ends where the work area ends, and has the bytes a leaf needs;
- `leafRoot_walkOf`: a leaf of a level whose walk fields moved is the leaf of the
  level `ssz_value_level` wrote, so each `ssz_level_leaf` call in the loop gives the
  leaf of the level at entry;
- `SubtreeRoot.result_iff_walk`: the contract result through `subtreeWalk`.
-/
namespace Ssz.Proofs.Reference.SubtreeContract

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0
  Ssz.Proofs.Reference.MerkleBase

/-! ## The builder's work area -/

theorem finish_ge (ssz mem align chunks : Nat) (vf : Option Nat) (cw cl : List Nat) (fs : List (Nat × Nat × Nat)) :
    subtreeOwnBytes (depthFor (Builder.finish ssz mem align chunks vf cw cl fs).chunks) ≤
      (Builder.finish ssz mem align chunks vf cw cl fs).work := by
  simp only [Builder.finish, Builder.work, subtreeOwnBytes]
  split <;> omega

/-- Every node's work area holds the size, the frontier and `h` of its whole tree. -/
theorem info_work_ge (D : Descriptor) (g i : Nat) (x : Builder.Info) (h : Builder.info D (g + 1) i = some x) :
    subtreeOwnBytes (depthFor x.chunks) ≤ x.work := by
  cases hn : D.node? i with
  | none => rw [Builder.info, hn] at h; cases h
  | some n =>
  rw [MerkleNodes.info_succ D _ i n hn] at h
  by_cases k1 : n.kind = kindBoolean
  · rw [if_pos k1] at h; cases h; exact finish_ge ..
  rw [if_neg k1] at h
  by_cases k2 : n.kind = kindUint
  · rw [if_pos k2] at h
    split at h
    · cases h; exact finish_ge ..
    · cases h
  rw [if_neg k2] at h
  by_cases k3 : n.kind = kindByteVector
  · rw [if_pos k3] at h; cases h; exact finish_ge ..
  rw [if_neg k3] at h
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4] at h; cases h; exact finish_ge ..
  rw [if_neg k4] at h
  by_cases k5 : n.kind = kindBitVector
  · rw [if_pos k5] at h; cases h; exact finish_ge ..
  rw [if_neg k5] at h
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6] at h; cases h; exact finish_ge ..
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
    split at h <;> (cases h; exact finish_ge ..)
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
    generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at h
    obtain ⟨recs, at_, sz, lg⟩ := cf
    simp only at h
    split at h <;> (cases h; exact finish_ge ..)
  · rw [if_neg k9] at h; cases h

/-- The work area of a node of a valid descriptor holds the size, the frontier and `h`
of the node's whole tree. -/
theorem own_le_need (m : Memory) (d i : Nat) (hv : DescriptorValid m d) (hi : i < (descriptorAt m d).nodesCount) :
    subtreeOwnBytes (depthFor (((descriptorAt m d).node? i).getD default).chunks) ≤ workNeed (descriptorAt m d) i := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨n, x, hn, hx, _, _, _, _, hc, _⟩ := hN i hi
  have hw := info_work_ge _ _ i x hx
  unfold workNeed
  rw [hx, hn]
  simp only [Option.map_some, Option.getD_some, hc]
  exact hw

/-! ## Level facts -/

theorem valueLevel_depth (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) :
    (valueLevel D m i s).depth = depthFor ((D.node? i).getD default).chunks := by
  unfold valueLevel partLevel elementsLevel fieldsLevel packedLevel
  dsimp only
  repeat (first | rfl | split)

theorem walkOf_same (m : Memory) (W L : Level) (h : WalkOf m W L) :
    L.mode = W.mode ∧ L.count = W.count ∧ L.a = W.a ∧ L.b = W.b ∧ L.depth = W.depth ∧
      L.mixin = W.mixin ∧ L.length = W.length := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A level that corresponds to a value has at most 2^depth leaves, unless it is a spine level
(`depth = depthSpine`, which has no bound of its own). -/
theorem corr_count (D : Descriptor) (m : Memory) (L : Level) (d : Desc) (v : Value) (h : Corr D m L d v) :
    L.depth = depthSpine ∨ L.count ≤ 2 ^ L.depth := by
  cases h with
  | packed d v depth a len mixin length cap mix hl room hdepth hcap hmix =>
    rw [packBytes_size, bytesAt_size] at room
    right
    simp only [packedLevel]
    rw [hdepth]
    exact Nat.le_trans room (le_two_pow_depthFor cap)
  | nested L d v pairs cap mix hl hmode hmode2 hcount hdepth hcap room hmix hnest hchild =>
    right
    rw [hcount, hdepth]
    exact Nat.le_trans room (le_two_pow_depthFor cap)
  | packedSpine d v depth a len mixin length mix hl hdepth hmix => left; exact hdepth
  | nestedSpine L d v pairs mix hl hmode hmode2 hcount hdepth hmix hnest hchild => left; exact hdepth
  | positions L d v slots w hl hmode hcount hdepth hmix hnest hgap hfield hchild => left; exact hdepth

/-- A leaf of a level whose walk fields `ssz_child_level` moved is the leaf of the
level `ssz_value_level` wrote. -/
theorem leafRoot_walkOf (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (L : Level) (fuel k : Nat)
    (hw : WalkOf m (valueLevel D m i s) L) :
    leafRoot D m fuel L k = leafRoot D m fuel (valueLevel D m i s) k := by
  rcases hw with rfl | ⟨hm, j, _, rfl⟩
  · rfl
  · obtain ⟨hw0, hwv⟩ := MerkleLinks.value_wz D m i s
    have h2 := MerkleLinks.childLevel_var D m (valueLevel D m i s) k hm (fun _ => by rw [hwv hm, hw0]; rfl)
    have h1 := MerkleLinks.childLevel_var D m
      { valueLevel D m i s with walkI := j, walkV := walkFrom m j (valueLevel D m i s).b } k hm (fun _ => rfl)
    have hp : ¬(valueLevel D m i s).mode = modePacked := by rw [hm]; decide
    unfold leafRoot
    rw [if_neg hp, if_neg hp, h1, h2]
    rfl

end Ssz.Proofs.Reference.SubtreeContract

namespace Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0
  Ssz.Contract.SubtreeRoot Ssz.Proofs.Reference.SubtreeContract

theorem level_depth (m : Memory) (a : Args) (he : spec.entry m a) :
    (L m a).depth = depthFor (((D m a).node? a.node).getD default).chunks := by
  rw [(walkOf_same m _ _ he.2.1.2).2.2.2.2.1, valueLevel_depth]

/-- The work area split of `ssz_subtree_root` on every entry. `sz` is the work size. -/
theorem subtree_work (m : Memory) (a : Args) (he : spec.entry m a) :
    let sz := workSize m a.work
    let dp := depth m a
    subtreeOwnBytes dp ≤ sz ∧
    subtreeLeafWorkAt a.work dp = a.work + subtreeOwnBytes dp ∧
    subtreeLeafWorkAt a.work dp % 8 = 0 ∧
    subtreeNodeAt a.work dp + 32 = subtreeLeafWorkAt a.work dp ∧
    (∀ j, j ≤ dp → a.work + 8 ≤ subtreeSlotAt a.work j ∧ subtreeSlotAt a.work j + 32 ≤ subtreeNodeAt a.work dp) ∧
    subtreeLeafWorkAt a.work dp + subtreeLeafWorkSize sz a.work dp = a.work + sz ∧
    leafWorkNeed (D m a) a.node ≤ subtreeLeafWorkSize sz a.work dp := by
  intro sz dp
  have hld := level_depth m a he
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hdep, _, ⟨hw8, hneed, _⟩, _⟩ := he
  have hi : a.node < (D m a).nodesCount := hL.1.1
  have hown : subtreeOwnBytes (depthFor (((D m a).node? a.node).getD default).chunks) ≤ workNeed (D m a) a.node :=
    own_le_need m a.desc a.node hv hi
  have hdp : dp ≤ depthFor (((D m a).node? a.node).getD default).chunks := by
    show depth m a ≤ _; rw [← hld]; exact hdep
  have hsz : workNeed (D m a) a.node ≤ sz := hneed
  unfold subtreeOwnBytes at hown
  unfold leafWorkNeed subtreeLeafWorkSize subtreeLeafWorkAt subtreeNodeAt subtreeSlotAt subtreeOwnBytes
  refine ⟨by omega, by omega, by omega, rfl, fun j hj => ⟨by omega, by omega⟩, by omega, by omega⟩

theorem levelAt_count_lt (m : Memory) (l : Nat) : (levelAt m l).count < 2 ^ 64 :=
  MerklePacked.readLE_lt m 8 (l + 8)

/-- `ssz_subtree_root` returns `SSZ_OK` on every run its contract allows. -/
theorem status_ok (m : Memory) (a : Args) (status : Nat) (m' : Memory) (h : spec.result m a status m') :
    status = Status.OK := h.1

/-- The contract result of `ssz_subtree_root` through the frontier loop, from any work
bytes at entry. -/
theorem result_iff_walk (m : Memory) (a : Args) (status : Nat) (m' : Memory) (F0 : Frontier) (h0 : ByteArray) :
    spec.result m a status m' ↔
      status = Status.OK ∧
        rootAt m' a.out =
          subtreeWalk (leafRoot (D m a) m (valueFuel (D m a)) (L m a)) (L m a).count (lo m a) (depth m a) F0 h0 ∧
        WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt m' a.level) ∧
        workSize m' a.work = workSize m a.work := by
  rw [SubtreeWalk.subtreeWalk_eq_u64 (leafRoot (D m a) m (valueFuel (D m a)) (L m a)) (L m a).count (lo m a)
    (depth m a) F0 h0 (levelAt_count_lt m a.level)]
  exact Iff.rfl

end Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot
