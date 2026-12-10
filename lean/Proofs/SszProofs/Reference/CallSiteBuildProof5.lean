import SszReference.Reference.BuildProof
import SszProofs.Reference.CallSiteBuildProof4
import SszProofs.Reference.CallSiteProgressive
import SszReference.Contract.ssz_progressive_root
import SszReference.Contract.ssz_active_fields_word

/-!
Call-site lemmas, part 5e: the new call edges of `ssz_build_proof` (progressive types).

- `progressiveRoot_call`: `ssz_progressive_root(ctx, lv, r, w, o)` at a level state `(lv, w, i, s)` of
  depth `SSZ_DEPTH_SPINE`, with the `Range` `(lo, dp)` at `r` a spine level (`SpineStart`): the data
  root at the mixin turn (`(0, 0)`), and the rest of the spine on a left turn of a spine level
  (`(lo + 2^d, d + 2)`, which is spine level `k + 1` when `(lo, d)` is level `k`). Its result is
  `spineWith` over the leaves of the level of node `i` in slot `s` at `m`.
- `activeFieldsWord_call`: `ssz_active_fields_word(ctx, level.a, o)` for the mixin word of a level with
  `mixin` 2: its result is `walkMixinWord` of the level of node `i` in slot `s` at `m`.
- `subtreeRoot_call` (part 5c) takes a `RangeOut` with `rangeStart : RangeStart depth lo dp` in place of
  the old aligned `lo`: `inSpine_sub` and `aligned_sub` give it for each sibling of the bounded walk
  with leaf offset `base` (0 for a bounded level, `spineLo k` for spine level `k`).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.BuildProofCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

/-! ## Range arithmetic of the walk -/

/-- A sibling subtree of the bounded walk of spine level `k` (leaf offset `spineLo k`, tree depth
`2 k`): the subtree of depth `dd` that starts `x` subtrees in is a range inside spine level `k`. -/
theorem inSpine_sub (k : Nat) (hk : k ≤ 32) (dd x : Nat) (hdd : dd ≤ 2 * k) (hx : x < 2 ^ (2 * k - dd)) :
    InSpineLevel (spineLo k + x * 2 ^ dd) dd k := by
  refine ⟨hk, hdd, Nat.le_add_right _ _, ?_, ?_⟩
  · have h1 : (x + 1) * 2 ^ dd ≤ 2 ^ (2 * k - dd) * 2 ^ dd := Nat.mul_le_mul_right _ hx
    have h2 : 2 ^ (2 * k - dd) * 2 ^ dd = 4 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hdd, Nat.pow_mul]; try rfl
    rw [spineLo_succ]
    have : (x + 1) * 2 ^ dd = x * 2 ^ dd + 2 ^ dd := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _

/-- A sibling subtree of the bounded walk of a bounded level (leaf offset 0). -/
theorem aligned_sub (dd x : Nat) : (0 + x * 2 ^ dd) % 2 ^ dd = 0 := by
  rw [Nat.zero_add]; exact Nat.mul_mod_left _ _

/-- A spine level is within the depth of a level of depth `SSZ_DEPTH_SPINE`. -/
theorem spineRange_dpLe {m' : Memory} {lv lo dp : Nat} (hd : (levelAt m' lv).depth = depthSpine)
    (hst : SpineStart lo dp) : dp ≤ (levelAt m' lv).depth := by
  rw [hd]; exact (ProgressiveCall.rangeStart_of_spineStart hst).1

/-- A spine level is a range of a level of depth `SSZ_DEPTH_SPINE`. -/
theorem spineRange_start {m' : Memory} {lv lo dp : Nat} (hd : (levelAt m' lv).depth = depthSpine)
    (hst : SpineStart lo dp) : RangeStart (levelAt m' lv).depth lo dp := by
  rw [hd]; exact (ProgressiveCall.rangeStart_of_spineStart hst).2

/-- On a spine level `k` the next spine level starts at `lo + 2^d` with depth `d + 2`. -/
theorem spineNext (k : Nat) : spineLo k + 2 ^ (2 * k) = spineLo (k + 1) ∧ 2 * k + 2 = 2 * (k + 1) := by
  refine ⟨?_, by omega⟩
  rw [two_pow_two_mul]; exact (spineLo_succ k).symm

/-! ## `ssz_progressive_root` -/

/-- The arguments of a call of `ssz_progressive_root`. -/
def prArgs (a : BArgs) (lv w r o i : Nat) (s : SlotRef) : Ssz.Contract.ProgressiveRoot.Args :=
  ⟨ctxOf a, lv, r, w, o, a.type, i, s⟩

/-- The entry of `ssz_progressive_root` from the entry of `ssz_subtree_root` with the same arguments:
the two range conjuncts differ. -/
theorem progressiveEntry_of_subtree {m' : Memory} {a : BArgs} {lv w r o i : Nat} {s : SlotRef}
    (h : Ssz.Contract.SubtreeRoot.entry m' (stArgs a lv w r o i s))
    (hd : (levelAt m' lv).depth = depthSpine) (hst : SpineStart (rangeLo m' r) (rangeDepth m' r)) :
    Ssz.Contract.ProgressiveRoot.entry m' (prArgs a lv w r o i s) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, _, _, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22,
    c23, c24, c25, c26, c27, c28⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, hd, hst, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22,
    c23, c24, c25, c26, c27, c28⟩

/-- `spineWith` over the leaves of a level that `ssz_value_level` wrote, at the call memory. -/
theorem spineWith_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (f : Nat) (hf : (descriptorAt m d).nodesCount ≤ f) (lo depth : Nat) :
    spineWith (leafRoot (descriptorAt m' d) m' f L) L.count lo depth =
      spineWith (leafRoot (descriptorAt m d) m f L) L.count lo depth :=
  MerkleLinks.spineWith_congr _ _ L.count (fun k hk => leafRoot_frame h hL f hf k hk) (L.count - lo) lo depth
    (Nat.le_refl _)

/-- `spineWith` does not read the walk fields. -/
theorem spineWith_walkOf (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (L : Level) (f lo d : Nat)
    (hw : WalkOf m (valueLevel D m i s) L) :
    spineWith (leafRoot D m f L) L.count lo d =
      spineWith (leafRoot D m f (valueLevel D m i s)) (valueLevel D m i s).count lo d := by
  have hc := (SubtreeContract.walkOf_same m _ _ hw).2.1
  have hl : leafRoot D m f L = leafRoot D m f (valueLevel D m i s) :=
    funext fun k => SubtreeContract.leafRoot_walkOf D m i s L f k hw
  rw [hc, hl]

section
variable {m m' : Memory} {a : BArgs}

/-- The call of `ssz_progressive_root`: (a) its entry at `m'`; (b) its result puts the spine of the
level of node `i` at `m` from range `(lo, dp)` into the branch node `o` and keeps the level a level of
its value; (c) its readable bytes are the caller's readable or writable bytes, the range and the zero
roots; its writable bytes the caller's. -/
theorem progressiveRoot_call {lv w i r o lo dp : Nat} {s : SlotRef} (he : Ssz.Contract.BuildProof.entry m a)
    (hs : Setup m m' a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (st : LevelState m m' a lv w i s) (ro : RangeOut m m' a lv r o lo dp)
    (zeroAligned : ctxZero m' (ctxOf a) % 8 = 0) (hd : (levelAt m' lv).depth = depthSpine)
    (hst : SpineStart lo dp) :
    Ssz.Contract.ProgressiveRoot.entry m' (prArgs a lv w r o i s) ∧
    (∀ st' m'', Ssz.Contract.ProgressiveRoot.result m' (prArgs a lv w r o i s) st' m'' →
      st' = Status.OK ∧
      rootAt m'' o = spineWith (leafRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type))
        (valueLevel (descriptorAt m a.type) m i s)) (valueLevel (descriptorAt m a.type) m i s).count lo dp ∧
      WalkOf m (valueLevel (descriptorAt m a.type) m i s) (levelAt m'' lv) ∧
      workSize m'' w = workSize m' w) ∧
    (∀ p, Ssz.Contract.ProgressiveRoot.readable m' (prArgs a lv w r o i s) p →
      Ssz.Contract.BuildProof.readable m a p ∨ Ssz.Contract.BuildProof.writable m a p ∨ Within r 16 p ∨
        Within (ctxZero m' (ctxOf a)) (65 * 32) p) ∧
    (∀ p, Ssz.Contract.ProgressiveRoot.writable m' (prArgs a lv w r o i s) p →
      Ssz.Contract.BuildProof.writable m a p) := by
  obtain ⟨hE, _, hRd, hW⟩ := subtreeRoot_call he hs big st ro zeroAligned
  have F := facts he hs
  have hA := slotAgree he hs st.level.1 st.sub
  have hlo : Ssz.Contract.ProgressiveRoot.lo m' (prArgs a lv w r o i s) = lo := ro.loH.2
  have hdp : Ssz.Contract.ProgressiveRoot.depth m' (prArgs a lv w r o i s) = dp := ro.dpH.2
  have hD : Ssz.Contract.ProgressiveRoot.D m' (prArgs a lv w r o i s) = descriptorAt m' a.type := rfl
  have hL : Ssz.Contract.ProgressiveRoot.L m' (prArgs a lv w r o i s) = levelAt m' lv := rfl
  have fl : (prArgs a lv w r o i s).level = lv := rfl
  have fo : (prArgs a lv w r o i s).out = o := rfl
  have fw : (prArgs a lv w r o i s).work = w := rfl
  have fn : (prArgs a lv w r o i s).node = i := rfl
  have fs : (prArgs a lv w r o i s).slot = s := rfl
  have e1 : rangeLo m' r = lo := ro.loH.2
  have e2 : rangeDepth m' r = dp := ro.dpH.2
  refine ⟨progressiveEntry_of_subtree hE hd (by rw [e1, e2]; exact hst), ?_, ?_, ?_⟩
  · intro st' m'' hr
    obtain ⟨r1, r2, r3, r4⟩ := hr
    rw [hD, hL, hlo, hdp, fo, valueFuel_same F.same,
      spineWith_frame hA st.level _ (Nat.le_of_succ_le (valueFuel_ge _)),
      spineWith_walkOf _ m i s _ _ _ _ st.level.2] at r2
    rw [fl, fn, fs] at r3
    rw [fw] at r4
    exact ⟨r1, r2, walkOf_back hA r3, r4⟩
  · exact fun p hp => hRd p hp
  · exact fun p hp => hW p hp

end

/-! ## `ssz_active_fields_word` -/

theorem fieldsOf_same {D D' : Descriptor} (h : DescSame D D') (n : TypeNode) : D'.fieldsOf n = D.fieldsOf n := by
  unfold Descriptor.fieldsOf
  simp only [h.field]

theorem positionsOf_same {D D' : Descriptor} (h : DescSame D D') (n : TypeNode) :
    D'.positionsOf n = D.positionsOf n := by
  unfold Descriptor.positionsOf
  rw [fieldsOf_same h]

/-- The arguments of a call of `ssz_active_fields_word` on the node of the level at `lv`. -/
def afArgs (a : BArgs) (m' : Memory) (lv o : Nat) : Ssz.Contract.ActiveFieldsWord.Args :=
  ⟨ctxOf a, (levelAt m' lv).a, o, a.type⟩

section
variable {m m' : Memory} {a : BArgs}

/-- The active fields word at the call memory is the word `walkMixinWord` of the level at `m`. -/
theorem activeWord_frame {lv w i : Nat} {s : SlotRef} (he : Ssz.Contract.BuildProof.entry m a)
    (hs : Setup m m' a) (st : LevelState m m' a lv w i s) (hm2 : (levelAt m' lv).mixin = 2) :
    activeWordOf ((descriptorAt m' a.type).positionsOf (nodeAt m' (levelAt m' lv).a)) =
      walkMixinWord (descriptorAt m a.type) (valueLevel (descriptorAt m a.type) m i s) := by
  have F := facts he hs
  have hA := slotAgree he hs st.level.1 st.sub
  obtain ⟨j, n, hn, ha, _, hk, hc⟩ := ProgressiveCall.levelOf_mixin_two (levelOf_frame hA st.level) hm2
  have hj := ProgressiveCall.nodeIdx_lt hn
  have hn' : (descriptorAt m a.type).node? j = some n := by rw [← F.same.node j]; exact hn
  have hnode : nodeAt m' ((descriptorAt m' a.type).nodeAddr j) = n := by
    have := hn
    simp only [Descriptor.node?, if_pos hj] at this
    exact Option.some.inj this
  obtain ⟨_, ha2, hmix⟩ := ProgressiveCall.walkOf_same m _ _ st.level.2
  have hmx : (valueLevel (descriptorAt m a.type) m i s).mixin = 2 := by rw [← hmix]; exact hm2
  unfold walkMixinWord
  rw [if_neg (by rw [hmx]; decide), ← ha2, ha, nodeAddr_same F.same,
    MerkleLevels.nodeIndex_nodeAddr, hn', Option.getD_some, ← nodeAddr_same F.same j, hnode, positionsOf_same F.same]

/-- The call of `ssz_active_fields_word`: (a) its entry at `m'`; (b) its result is the mixin word
`walkMixinWord` of the level of node `i` at `m`; (c) its readable bytes are the caller's readable or
writable bytes; its writable bytes the caller's. -/
theorem activeFieldsWord_call {lv w i o : Nat} {s : SlotRef} (he : Ssz.Contract.BuildProof.entry m a)
    (hs : Setup m m' a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (st : LevelState m m' a lv w i s) (o8 : o % 8 = 0) (oLo : a.branch + 24 ≤ o)
    (oHi : o + 32 ≤ a.branch + branchSize m a.branch) (hm2 : (levelAt m' lv).mixin = 2) :
    Ssz.Contract.ActiveFieldsWord.entry m' (afArgs a m' lv o) ∧
    (∀ st' m'', Ssz.Contract.ActiveFieldsWord.result m' (afArgs a m' lv o) st' m'' →
      st' = Status.OK ∧
      rootAt m'' o = walkMixinWord (descriptorAt m a.type) (valueLevel (descriptorAt m a.type) m i s)) ∧
    (∀ p, Ssz.Contract.ActiveFieldsWord.readable m' (afArgs a m' lv o) p →
      Ssz.Contract.BuildProof.readable m a p ∨ Ssz.Contract.BuildProof.writable m a p) ∧
    (∀ p, Ssz.Contract.ActiveFieldsWord.writable m' (afArgs a m' lv o) p → Ssz.Contract.BuildProof.writable m a p) := by
  have F := facts he hs
  have hz := size_ge he big
  have hA := slotAgree he hs st.level.1 st.sub
  obtain ⟨_, _, _, ⟨b8, _, bF⟩, hBS, hapB, hapS, _, _, hsEnd⟩ := id he
  have hbF : a.branch + branchSize m a.branch ≤ 2 ^ 64 := bF
  have hoB : a.branch ≤ o ∧ o + 32 ≤ a.branch + branchSize m a.branch := ⟨by omega, oHi⟩
  obtain ⟨j, n, hn, ha, _, hk, hc⟩ := ProgressiveCall.levelOf_mixin_two (levelOf_frame hA st.level) hm2
  have hj := ProgressiveCall.nodeIdx_lt hn
  have hnode : nodeAt m' ((descriptorAt m' a.type).nodeAddr j) = n := by
    have := hn
    simp only [Descriptor.node?, if_pos hj] at this
    exact Option.some.inj this
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨F.context, ⟨j, hj, ha⟩, ?_, ?_, ⟨o8, ?_⟩, ?_, ?_⟩
    · show (nodeAt m' (levelAt m' lv).a).kind = kindContainer
      rw [ha]
      change (nodeAt m' ((descriptorAt m' a.type).nodeAddr j)).kind = kindContainer
      rw [hnode]; exact hk
    · show (nodeAt m' (levelAt m' lv).a).chunks = chunksSpine
      rw [ha]
      change (nodeAt m' ((descriptorAt m' a.type).nodeAddr j)).chunks = chunksSpine
      rw [hnode]; exact hc
    · show o + 32 ≤ 2 ^ 64
      omega
    · exact apart_mono2 hoB.1 hoB.2 (by simp only [afArgs, ctxOf, scrCtx]; omega) (by simp only [afArgs, ctxOf, scrCtx]; omega) hBS
    · have hD : Ssz.Contract.ActiveFieldsWord.D m' (afArgs a m' lv o) = descriptorAt m' a.type := rfl
      rw [hD, F.same.size]; exact apart_mono hoB.1 hoB.2 hapB.1
  · intro st' m'' hr
    obtain ⟨r1, r2⟩ := hr
    exact ⟨r1, r2.trans (activeWord_frame he hs st hm2)⟩
  · intro p hp
    rcases hp with hp | hp
    · have hp' : Within (a.scratch + scrCtx + 8) 8 p := hp
      unfold scrCtx at hp'
      exact Or.inr (Or.inr (within_mono (by omega) (by omega) hp'))
    · have hp' : descriptorBytes m a.type p := by rw [← F.descBytes]; exact hp
      exact Or.inl (Or.inl hp')
  · intro p hp
    exact Or.inl (within_mono hoB.1 hoB.2 hp)

end

end Ssz.Proofs.Reference.CallSite.BuildProofCall
