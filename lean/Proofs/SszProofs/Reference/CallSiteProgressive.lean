import SszReference.Contract.ssz_progressive_root
import SszReference.Contract.ssz_subtree_root
import SszReference.Contract.ssz_level_root
import SszReference.Contract.ssz_active_fields_word
import SszReference.Contract.ssz_hash_pair

/-!
Call-site lemmas for the new edges of the Merkle recursion, at one memory: the entry of a
callee from the entry of its caller (the part of a call-site lemma that does not depend on
what the call wrote).

The recursion is now `ssz_level_root` → `ssz_progressive_root` → `ssz_subtree_root` →
`ssz_level_leaf` → `ssz_level_root`; `ssz_level_root` also calls `ssz_active_fields_word`, and
`ssz_progressive_root` also calls `ssz_hash_pair`.

- Range arithmetic (`spineStart_*`): each spine level `k` from 0 to 32 is a range that
  `ssz_subtree_root` accepts on a level of depth `SSZ_DEPTH_SPINE` (`RangeStart`).
- `subtreeEntry`: `ssz_progressive_root` → `ssz_subtree_root` at spine level `k`.
- `progressiveEntry`: `ssz_level_root` → `ssz_progressive_root` at range `(0, 0)`, level 0.
- `hashPairEntry`: `ssz_progressive_root` → `ssz_hash_pair` (`out := hash(t, out)`).
- `activeFieldsEntry`: `ssz_level_root` → `ssz_active_fields_word`.

The callee buffers that the caller keeps on its stack (the `Range`, the subtree root, the
mix-in word) are named by their addresses and the facts the stack frame gives (aligned, apart
from the buffers the caller's contract keeps apart). The framed versions (the call memory
differs from the entry memory) are the existing `entry_frame` lemmas
(`Reference/FrameContractRoot.lean`) for each pair of contracts.
-/
set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.ProgressiveCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

/-! ## Range arithmetic -/

/-- Spine level `k` (4^k leaves from `spineLo k`, depth `2 k`) is a range of the spine. -/
theorem spineStart_of_level (k : Nat) (hk : k ≤ 32) : SpineStart (spineLo k) (2 * k) := ⟨k, hk, rfl, rfl⟩

/-- Level 0 is the range `(0, 0)` that `ssz_level_root` passes. -/
theorem spineStart_zero : SpineStart 0 0 := ⟨0, by omega, rfl, rfl⟩

/-- A spine level is inside itself: it ends where the next level starts. -/
theorem inSpineLevel_of_spineStart {lo d : Nat} (h : SpineStart lo d) : ∃ k, InSpineLevel lo d k := by
  obtain ⟨k, hk, hd, hlo⟩ := h
  refine ⟨k, hk, by omega, by omega, ?_, ?_⟩
  · subst hd; subst hlo
    rw [two_pow_two_mul, spineLo_succ]; omega
  · subst hlo; simp

/-- The depth of a spine level is at most 64. -/
theorem spineStart_depth_le {lo d : Nat} (h : SpineStart lo d) : d ≤ 64 := by
  obtain ⟨k, hk, hd, _⟩ := h; omega

/-- A spine level is a range that `ssz_subtree_root` accepts on a level of depth `SSZ_DEPTH_SPINE`
(the two range conjuncts of its entry). -/
theorem rangeStart_of_spineStart {lo d : Nat} (h : SpineStart lo d) :
    d ≤ depthSpine ∧ RangeStart depthSpine lo d := by
  refine ⟨spineStart_depth_le h, Or.inr ⟨rfl, inSpineLevel_of_spineStart h⟩⟩

/-! ## `ssz_progressive_root` → `ssz_subtree_root` -/

abbrev PArgs := Ssz.Contract.ProgressiveRoot.Args
abbrev SArgs := Ssz.Contract.SubtreeRoot.Args
abbrev RArgs := Ssz.Contract.LevelRoot.Args

/-- The arguments of the call of `ssz_subtree_root`: the `Range` at `r` (on the stack) and the
subtree root into `t` (on the stack). -/
def stArgs (a : PArgs) (r t : Nat) : SArgs := ⟨a.ctx, a.level, r, a.work, t, a.desc, a.node, a.slot⟩

/-- The entry of the `ssz_subtree_root` call, from the entry of `ssz_progressive_root`, when the range
at `r` names a spine level and `r`, `t` are stack buffers apart from what the contract keeps
apart. -/
theorem subtreeEntry {m : Memory} {a : PArgs} {r t : Nat} (he : Ssz.Contract.ProgressiveRoot.entry m a)
    (hs : SpineStart (rangeLo m r) (rangeDepth m r))
    (hr8 : r % 8 = 0) (hrF : Fits r 16) (ht : RootBuffer t)
    (hwt : Apart a.work (workSize m a.work) t 32) (hlt : Apart t 32 a.level levelSize)
    (hwr : Apart a.work (workSize m a.work) r 16) (htr : Apart t 32 r 16)
    (hAt : ApartFromShared m a.ctx a.desc t 32)
    (hVt : ApartFromValue (Ssz.Contract.ProgressiveRoot.D m a) m a.node a.slot t 32) :
    Ssz.Contract.SubtreeRoot.entry m (stArgs a r t) := by
  obtain ⟨c1, c2, c3, c4, _, _, hd, _, c9, _, _, c12, _, _, _, c16, _, c18, c19, _, c21, c22, c23, c24, c25,
    c26, c27, c28⟩ := he
  obtain ⟨hdle, hrs⟩ := rangeStart_of_spineStart hs
  refine ⟨c1, c2, c3, c4, hr8, hrF, ?_, ?_, c9, ht, hwt, c12, hlt, hwr, htr, c16, hAt, c18, c19, hVt, c21,
    c22, c23, c24, c25, c26, c27, c28⟩
  · show rangeDepth m r ≤ (levelAt m a.level).depth
    have : (levelAt m a.level).depth = depthSpine := hd
    rw [this]; exact hdle
  · show RangeStart (levelAt m a.level).depth (rangeLo m r) (rangeDepth m r)
    have : (levelAt m a.level).depth = depthSpine := hd
    rw [this]; exact hrs

/-! ## `ssz_level_root` → `ssz_progressive_root` -/

/-- The arguments of the call of `ssz_progressive_root` with the range at `r`. -/
def prArgs (a : RArgs) (r : Nat) : PArgs := ⟨a.ctx, a.level, r, a.work, a.out, a.desc, a.node, a.slot⟩

/-- The entry of the `ssz_progressive_root` call from the entry of `ssz_level_root` on a level of
depth `SSZ_DEPTH_SPINE`, with the `Range` `(0, 0)` at `r` on the stack. -/
theorem progressiveEntry {m : Memory} {a : RArgs} {r : Nat} (he : Ssz.Contract.LevelRoot.entry m a)
    (hd : (Ssz.Contract.LevelRoot.L m a).depth = depthSpine)
    (hlo : rangeLo m r = 0) (hdep : rangeDepth m r = 0) (hr8 : r % 8 = 0) (hrF : Fits r 16)
    (hwr : Apart a.work (workSize m a.work) r 16) (hor : Apart a.out 32 r 16) :
    Ssz.Contract.ProgressiveRoot.entry m (prArgs a r) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21,
    c22⟩ := he
  refine ⟨c1, c2, c3, c4, hr8, hrF, hd, ?_, c5, c6, c7, c8, c9, hwr, hor, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, c19, c20, c21, c22⟩
  show SpineStart (rangeLo m r) (rangeDepth m r)
  rw [hlo, hdep]; exact spineStart_zero

/-! ## `ssz_progressive_root` → `ssz_hash_pair` -/

/-- The arguments of the call of `ssz_hash_pair`: `out := hash(t, out)`. -/
def hpArgs (a : PArgs) (t : Nat) : Ssz.Contract.HashPair.Args := ⟨a.ctx, t, a.out, a.out⟩

/-- The entry of the `ssz_hash_pair` call from the entry of `ssz_progressive_root`, with the subtree
root `t` on the stack apart from the `sha` ByteList. -/
theorem hashPairEntry {m : Memory} {a : PArgs} {t : Nat} (he : Ssz.Contract.ProgressiveRoot.entry m a)
    (ht : RootBuffer t) (hts : Apart t 32 (ctxSha m a.ctx) 88) :
    Ssz.Contract.HashPair.entry m (hpArgs a t) := by
  obtain ⟨⟨_, hctx⟩, _, _, _, _, _, _, _, _, hob, _, _, _, _, _, _, hAo, _, _, _, _, hcs, _, _, _, _,
    _, _⟩ := he
  obtain ⟨hc8, hcF, _, _, hshl, _, _⟩ := hctx
  obtain ⟨_, hoC, hoS, _⟩ := hAo
  exact ⟨hc8, hcF, hshl, ht, hob, hob, hoC, hoS, hts, hoS, hcs⟩

/-! ## `ssz_level_root` → `ssz_active_fields_word` -/

theorem nodeIdx_lt {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) : i < D.nodesCount := by
  unfold Descriptor.node? at hn
  split at hn
  · assumption
  · cases hn

theorem walkOf_same (m : Memory) (W L : Level) (h : WalkOf m W L) :
    L.mode = W.mode ∧ L.a = W.a ∧ L.mixin = W.mixin := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

theorem elementsLevel_mixin (D : Descriptor) (depth e start count mixin length : Nat) :
    (elementsLevel D depth e start count mixin length).mixin = mixin := by
  unfold elementsLevel
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- A container's level mixes in the active fields word (mixin 2) exactly for a progressive node. -/
theorem fieldsLevel_mixin_two (D : Descriptor) (depth i start : Nat)
    (h : (fieldsLevel D depth i start).mixin = 2) :
    ((D.node? i).getD default).chunks = chunksSpine ∧ (fieldsLevel D depth i start).mode = modePositions ∧
      (fieldsLevel D depth i start).a = D.nodeAddr i := by
  unfold fieldsLevel at h ⊢
  dsimp only at h ⊢
  by_cases hc : ((D.node? i).getD default).chunks = chunksSpine
  · rw [if_pos hc]; exact ⟨hc, rfl, rfl⟩
  · rw [if_neg hc] at h; simp at h

theorem partLevel_mixin_two (D : Descriptor) (depth i part count : Nat)
    (h : (partLevel D depth i part count).mixin = 2) :
    ((D.node? i).getD default).kind = kindContainer ∧ partLevel D depth i part count = fieldsLevel D depth i part := by
  unfold partLevel at h ⊢
  dsimp only at h ⊢
  by_cases hk : ((D.node? i).getD default).kind = kindContainer
  · rw [if_pos hk]; exact ⟨hk, rfl⟩
  · exfalso
    rw [if_neg hk] at h
    split at h
    · simp [packedLevel] at h
    split at h
    · simp [packedLevel] at h
    split at h
    · rw [elementsLevel_mixin] at h; omega
    · rw [elementsLevel_mixin] at h; omega

theorem valueLevel_mixin_two (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef)
    (h : (valueLevel D m i s).mixin = 2) :
    ((D.node? i).getD default).kind = kindContainer ∧
      ∃ depth start, valueLevel D m i s = fieldsLevel D depth i start := by
  unfold valueLevel at h ⊢
  dsimp only at h ⊢
  by_cases h1 : s.form ≠ formPlace
  · rw [if_pos h1] at h ⊢
    by_cases hk : ((D.node? i).getD default).kind = kindContainer
    · rw [if_pos hk]; exact ⟨hk, _, _, rfl⟩
    · rw [if_neg hk] at h ⊢
      obtain ⟨hk', hp⟩ := partLevel_mixin_two D _ i _ _ h
      exact ⟨hk', _, _, hp⟩
  · rw [if_neg h1] at h ⊢
    by_cases h2 : ((D.node? i).getD default).sszSize ≠ 0
    · rw [if_pos h2] at h ⊢
      by_cases hk : ((D.node? i).getD default).kind = kindContainer
      · rw [if_pos hk]; exact ⟨hk, _, _, rfl⟩
      · exfalso
        rw [if_neg hk] at h
        split at h
        · rw [elementsLevel_mixin] at h; omega
        · simp [packedLevel] at h
    · rw [if_neg h2] at h ⊢
      obtain ⟨hk', hp⟩ := partLevel_mixin_two D _ i _ _ h
      exact ⟨hk', _, _, hp⟩

/-- A level with `mixin` 2 is a progressive container: it is in `SSZ_MODE_POSITIONS`, and `level.a`
is the address of a node of kind container with `chunks` `SSZ_CHUNKS_SPINE`. -/
theorem levelOf_mixin_two {D : Descriptor} {m : Memory} {i : Nat} {s : SlotRef} {L : Level}
    (hL : LevelOf D m i s L) (h : L.mixin = 2) :
    ∃ j n, D.node? j = some n ∧ L.a = D.nodeAddr j ∧ L.mode = modePositions ∧ n.kind = kindContainer ∧
      n.chunks = chunksSpine := by
  obtain ⟨hmode, ha, hmix⟩ := walkOf_same m _ _ hL.2
  rw [hmix] at h
  obtain ⟨hk, depth, start, hv⟩ := valueLevel_mixin_two D m i s h
  rw [hv] at h hmode ha
  obtain ⟨hc, hm', ha'⟩ := fieldsLevel_mixin_two D depth i start h
  cases hn : D.node? i with
  | none => rw [hn] at hc; simp [show (default : TypeNode).chunks = 0 from rfl, chunksSpine] at hc
  | some n =>
    rw [hn] at hc hk
    exact ⟨i, n, hn, by rw [ha, ha'], by rw [hmode, hm'], hk, hc⟩

/-- The entry of the `ssz_active_fields_word` call from the entry of `ssz_level_root` on a level that
mixes in the active fields word, with the word's 32 bytes at `x` on the stack. -/
theorem activeFieldsEntry {m : Memory} {a : RArgs} {x : Nat} (he : Ssz.Contract.LevelRoot.entry m a)
    (hm2 : (Ssz.Contract.LevelRoot.L m a).mixin = 2) (hx : RootBuffer x) (hxc : Apart x 32 a.ctx 64)
    (hxd : Apart x 32 a.desc (descriptorAt m a.desc).size) :
    Ssz.Contract.ActiveFieldsWord.entry m ⟨a.ctx, (Ssz.Contract.LevelRoot.L m a).a, x, a.desc⟩ := by
  obtain ⟨hctx, hL, _⟩ := he
  obtain ⟨j, n, hn, ha, _, hk, hc⟩ := levelOf_mixin_two hL hm2
  have hj : j < (descriptorAt m a.desc).nodesCount := nodeIdx_lt hn
  have hnode : nodeAt m ((descriptorAt m a.desc).nodeAddr j) = n := by
    have h2 : Descriptor.node? (descriptorAt m a.desc) j = some n := hn
    unfold Descriptor.node? at h2
    simp only [hj, ↓reduceIte] at h2
    exact Option.some.inj h2
  refine ⟨hctx, ⟨j, hj, ha⟩, ?_, ?_, hx, hxc, hxd⟩
  · show (nodeAt m (Ssz.Contract.LevelRoot.L m a).a).kind = kindContainer
    rw [ha]
    change (nodeAt m ((descriptorAt m a.desc).nodeAddr j)).kind = kindContainer
    rw [hnode]; exact hk
  · show (nodeAt m (Ssz.Contract.LevelRoot.L m a).a).chunks = chunksSpine
    rw [ha]
    change (nodeAt m ((descriptorAt m a.desc).nodeAddr j)).chunks = chunksSpine
    rw [hnode]; exact hc

end Ssz.Proofs.Reference.CallSite.ProgressiveCall
