import SszProofs.Reference.CallSiteBuildProof2

/-!
Call-site lemmas, part 5c: `ssz_build_proof` → `ssz_subtree_root` (pass 1: the right turn
at a mixin level, label 33, and each turn down a tree, label 36).

The call is `ssz_subtree_root(ctx, lv, r, w, o)` at a level state `(lv, w, i, s)`, with the
`Range` `(lo, dp)` at the stack address `r` and the branch node `o` (`branch + 24 + 32 ×
(D − used)`). Its result is `subtreeRoot` of the level of node `i` in slot `s` at `m`: the
`sib lo dp` of `treeLoop` and the right-turn node of `proofLevels`.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

/-- `subtreeRoot` does not read the walk fields. -/
theorem subtreeRoot_walkOf (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (L : Level) (f lo d : Nat)
    (hw : WalkOf m (valueLevel D m i s) L) :
    subtreeRoot D m f L lo d = subtreeRoot D m f (valueLevel D m i s) lo d := by
  unfold subtreeRoot
  have hc := (SubtreeContract.walkOf_same m _ _ hw).2.1
  have hl : leafRoot D m f L = leafRoot D m f (valueLevel D m i s) :=
    funext fun k => SubtreeContract.leafRoot_walkOf D m i s L f k hw
  rw [hc, hl]

end Ssz.Proofs.Reference.CallSite

namespace Ssz.Proofs.Reference.CallSite.BuildProofCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

/-- The arguments of a call of `ssz_subtree_root`. -/
def stArgs (a : BArgs) (lv w r o i : Nat) (s : SlotRef) : Ssz.Contract.SubtreeRoot.Args :=
  ⟨ctxOf a, lv, r, w, o, a.type, i, s⟩

/-- The range at `r` and the branch node `o` of a subtree call. -/
structure RangeOut (m m' : Memory) (a : BArgs) (lv r o lo dp : Nat) : Prop where
  r8 : r % 8 = 0
  rFits : Fits r 16
  rScratch : Apart r 16 a.scratch (scratchSize m a.scratch)
  rBranch : Apart r 16 a.branch (branchSize m a.branch)
  loH : HoldsU64 m' r lo
  dpH : HoldsU64 m' (r + 8) dp
  dpLe : dp ≤ (levelAt m' lv).depth
  /-- Aligned to `dp`, or inside one spine level of a level of depth `SSZ_DEPTH_SPINE`. -/
  rangeStart : RangeStart (levelAt m' lv).depth lo dp
  o8 : o % 8 = 0
  oLo : a.branch + 24 ≤ o
  oHi : o + 32 ≤ a.branch + branchSize m a.branch

section
variable {m m' : Memory} {a : BArgs}

/-- The call of `ssz_subtree_root`: (a) its entry at `m'`; (b) its result puts the subtree
root of the level of node `i` at `m` into the branch node `o` and keeps the level a level of
its value; (c) its readable bytes are the caller's readable or writable bytes, the range and
the zero roots; its writable bytes the caller's. -/
theorem subtreeRoot_call {lv w i r o lo dp : Nat} {s : SlotRef} (he : Ssz.Contract.BuildProof.entry m a)
    (hs : Setup m m' a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (st : LevelState m m' a lv w i s) (ro : RangeOut m m' a lv r o lo dp)
    (zeroAligned : ctxZero m' (ctxOf a) % 8 = 0) :
    Ssz.Contract.SubtreeRoot.entry m' (stArgs a lv w r o i s) ∧
    (∀ st' m'', Ssz.Contract.SubtreeRoot.result m' (stArgs a lv w r o i s) st' m'' →
      st' = Status.OK ∧
      rootAt m'' o = subtreeRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type))
        (valueLevel (descriptorAt m a.type) m i s) lo dp ∧
      WalkOf m (valueLevel (descriptorAt m a.type) m i s) (levelAt m'' lv) ∧
      workSize m'' w = workSize m' w) ∧
    (∀ p, Ssz.Contract.SubtreeRoot.readable m' (stArgs a lv w r o i s) p →
      Ssz.Contract.BuildProof.readable m a p ∨ Ssz.Contract.BuildProof.writable m a p ∨ Within r 16 p ∨
        Within (ctxZero m' (ctxOf a)) (65 * 32) p) ∧
    (∀ p, Ssz.Contract.SubtreeRoot.writable m' (stArgs a lv w r o i s) p → Ssz.Contract.BuildProof.writable m a p) := by
  have F := facts he hs
  have hz := size_ge he big
  have hA := slotAgree he hs st.level.1 st.sub
  obtain ⟨_, _, _, ⟨b8, _, bF⟩, hBS, hapB, hapS, _, _, hsEnd⟩ := id he
  have hbF : a.branch + branchSize m a.branch ≤ 2 ^ 64 := bF
  have hlv : a.scratch + scrLevel ≤ lv ∧ lv + levelSize ≤ a.scratch + scratchSize m a.scratch := by
    have := st.wEq; have := st.wEnd; have := st.lvLo; omega
  have hwR : a.scratch + scrLevel ≤ w ∧ w + workSize m' w ≤ a.scratch + scratchSize m a.scratch := by
    have := st.wEq; have := st.wEnd; have := st.lvLo; unfold levelSize at *; omega
  have hsc : a.scratch ≤ a.scratch + scrLevel := by unfold scrLevel; omega
  obtain ⟨sL, vL⟩ := scratch_apart he hs st.sub hA lv levelSize hlv.1 hlv.2
  obtain ⟨sW, vW⟩ := scratch_apart he hs st.sub hA w (workSize m' w) hwR.1 hwR.2
  have hoB : a.branch ≤ o ∧ o + 32 ≤ a.branch + branchSize m a.branch := ⟨by have := ro.oLo; omega, ro.oHi⟩
  have hD : Ssz.Contract.SubtreeRoot.D m' (stArgs a lv w r o i s) = descriptorAt m' a.type := rfl
  have hL : Ssz.Contract.SubtreeRoot.L m' (stArgs a lv w r o i s) = levelAt m' lv := rfl
  have hlo : Ssz.Contract.SubtreeRoot.lo m' (stArgs a lv w r o i s) = lo := ro.loH.2
  have hdp : Ssz.Contract.SubtreeRoot.depth m' (stArgs a lv w r o i s) = dp := ro.dpH.2
  have fc : (stArgs a lv w r o i s).ctx = ctxOf a := rfl
  have fl : (stArgs a lv w r o i s).level = lv := rfl
  have fr : (stArgs a lv w r o i s).range = r := rfl
  have fw : (stArgs a lv w r o i s).work = w := rfl
  have fo : (stArgs a lv w r o i s).out = o := rfl
  have fd : (stArgs a lv w r o i s).desc = a.type := rfl
  have fn : (stArgs a lv w r o i s).node = i := rfl
  have fs : (stArgs a lv w r o i s).slot = s := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Ssz.Contract.SubtreeRoot.entry
    rw [hD, hL, hlo, hdp, fc, fl, fr, fw, fo, fd, fn, fs]
    refine ⟨F.context, levelOf_frame hA st.level, ?_, ?_, ro.r8, ro.rFits, ro.dpLe, ro.rangeStart, ?_, ⟨ro.o8, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, sW, ?_, sL, vW, ?_, vL, ?_, zeroAligned, ?_, ?_, ?_, ?_, ?_⟩
    · have := st.wEq; have := st.w8; unfold levelSize at *; omega
    · show lv + levelSize ≤ 2 ^ 64
      omega
    · refine ⟨st.w8, ?_, ?_⟩
      · rw [workNeed_same F.same]; exact st.need
      · show w + workSize m' w ≤ 2 ^ 64
        omega
    · show o + 32 ≤ 2 ^ 64
      omega
    · exact apart_mono2 (by unfold scrLevel at hwR; omega) hwR.2 hoB.1 hoB.2 (apart_comm hBS)
    · exact Or.inr (Nat.le_of_eq st.wEq.symm)
    · exact apart_mono2 hoB.1 hoB.2 (by unfold scrLevel at hlv; omega) hlv.2 hBS
    · exact apart_comm (apart_mono2 (Nat.le_refl r) (Nat.le_refl _) (by unfold scrLevel at hwR; omega) hwR.2 ro.rScratch)
    · exact apart_comm (apart_mono2 (Nat.le_refl r) (Nat.le_refl _) hoB.1 hoB.2 ro.rBranch)
    · refine apartFromShared_mk ?_ ?_ ?_ (apart_comm (apart_mono2 (Nat.le_refl _) (Nat.le_refl _) hoB.1 hoB.2 hs.zeroBranch))
      · rw [F.same.size]; exact apart_mono hoB.1 hoB.2 hapB.1
      · exact apart_mono2 hoB.1 hoB.2 (by unfold ctxOf scrCtx; omega) (by unfold ctxOf scrCtx; omega) hBS
      · rw [hs.sha]; exact apart_mono2 hoB.1 hoB.2 (by unfold scrSha; omega) (by unfold scrSha; omega) hBS
    · unfold ApartFromValue
      rw [hA.slotSame.span]
      intro p hp hw
      exact hapB.2 p (st.sub p hp) (within_mono hoB.1 hoB.2 hw)
    · rw [hs.sha]; unfold Apart ctxOf scrCtx scrSha; omega
    · rw [hs.sha]
      exact apart_mono2 (Nat.le_refl _) (Nat.le_refl _) (by unfold scrSha; omega) (by unfold scrSha; omega)
        hs.zeroScratch
    · rw [fuel_same F.same, info_same F.same]; exact st.lev
    · rw [F.same.size, hs.sha]
      exact apart_comm (apart_mono (by unfold scrSha; omega) (by unfold scrSha; omega) hapS.1)
    · unfold ApartFromValue
      rw [hA.slotSame.span, hs.sha]
      intro p hp hw
      exact hapS.2 p (st.sub p hp) (within_mono (by unfold scrSha; omega) (by unfold scrSha; omega) hw)
    · have := st.wEnd; omega
  · intro st' m'' hr
    obtain ⟨r1, r2, r3, r4⟩ := hr
    rw [hD, hL, hlo, hdp, fo, valueFuel_same F.same, subtreeRoot_frame hA st.level _ (Nat.le_of_succ_le (valueFuel_ge _)),
      subtreeRoot_walkOf _ m i s _ _ _ _ st.level.2] at r2
    rw [fl, fn, fs] at r3
    rw [fw] at r4
    exact ⟨r1, r2, walkOf_back hA r3, r4⟩
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · rw [fc, fd] at hp
      rcases shared_in he hs big p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · rw [fl] at hp
      exact Or.inr (Or.inl (Or.inr (within_mono (by omega) hlv.2 hp)))
    · rw [fr] at hp; exact Or.inr (Or.inr (Or.inl hp))
    · rw [hD, fn, fs, hA.slotSame.span] at hp
      have hv := st.sub
      exact Or.inl (Or.inr (Or.inl (hv p hp)))
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · rw [fo] at hp; exact Or.inl (within_mono hoB.1 hoB.2 hp)
    · rw [fw] at hp; exact Or.inr (within_mono (by omega) hwR.2 hp)
    · have hp' : Within (lv + 64) 16 p := hp
      exact Or.inr (within_mono (by omega) (by unfold levelSize at hlv; omega) hp')
    · have hp' : Within (ctxSha m' (ctxOf a) + 24) 64 p := hp
      rw [hs.sha] at hp'
      exact Or.inr (within_mono (by unfold scrSha; omega) (by unfold scrSha; omega) hp')

end

end Ssz.Proofs.Reference.CallSite.BuildProofCall
