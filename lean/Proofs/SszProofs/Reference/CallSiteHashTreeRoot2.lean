import SszProofs.Reference.CallSiteHashTreeRoot

/-!
Call-site lemmas, part 1b: `ssz_hash_tree_root` → `ssz_level_root`.

At the second call the memory `m'` meets `Setup m m' a slot`, the `Level` at
`scratch + 160` holds what `ssz_value_level` wrote (`hlev`), and the work's size field
holds `scratch.size − 256` (`hwork`, step 6).
-/
set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.HashTreeRootCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

section
variable {m m' : Memory} {a : HArgs} {slot : Nat}

/-- The reference `Level` of the caller's value. -/
abbrev topLevel (m : Memory) (a : HArgs) : Level :=
  valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value)

/-- The call of `ssz_level_root`: (a) its entry at `m'`; (b) its result gives `root` as the
reference root at `m` and the caller's contract result with status 0; (c) its readable bytes
are the caller's, its `Ctx`, `sha` and zero roots, and its writable bytes the caller's. -/
theorem levelRoot_call (he : Ssz.Contract.HashTreeRoot.entry m a) (hs : Setup m m' a slot)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hlev : HoldsLevel m' (scrLevelAt a.scratch) (topLevel m a))
    (hwork : HoldsU64 m' (scrWorkAt a.scratch) (scrWorkSize (scratchSize m a.scratch)))
    (zeroAligned : ctxZero m' (ctxOf a) % 8 = 0) :
    Ssz.Contract.LevelRoot.entry m' (lrArgs m a) ∧
    (∀ st m'', Ssz.Contract.LevelRoot.result m' (lrArgs m a) st m'' →
      st = Status.OK ∧
        rootAt m'' a.root = levelRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (topLevel m a) ∧
        Ssz.Contract.HashTreeRoot.result m a Status.OK m'') ∧
    (∀ p, Ssz.Contract.LevelRoot.readable m' (lrArgs m a) p →
      Ssz.Contract.HashTreeRoot.readable m a p ∨ Ssz.Contract.HashTreeRoot.writable m a p ∨
        Within (ctxZero m' (ctxOf a)) (65 * 32) p) ∧
    (∀ p, Ssz.Contract.LevelRoot.writable m' (lrArgs m a) p → Ssz.Contract.HashTreeRoot.writable m a p) := by
  have F := facts he hs
  obtain ⟨w8, l8, e3, e4, e5, e6, hneed, hfit⟩ := layout he big
  obtain ⟨_, hsb, hrb, hRS, hapR, hapS, hsEnd⟩ := id he
  have hws : workSize m' (scrWorkAt a.scratch) = scratchSize m a.scratch - 256 := by
    rw [show workSize m' (scrWorkAt a.scratch) = u64At m' (scrWorkAt a.scratch) from rfl, hwork.2]; rfl
  have hL : levelAt m' (scrLevelAt a.scratch) = topLevel m a := levelAt_of_holds hlev
  have hLv : LevelOf (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value)
      (topLevel m a) := ⟨F.agreeTop.slot, Or.inl rfl⟩
  have hlevR : a.scratch ≤ scrLevelAt a.scratch ∧ scrLevelAt a.scratch + levelSize ≤ a.scratch + scratchSize m a.scratch := by
    rw [e4]; unfold levelSize; omega
  have hwR : a.scratch ≤ scrWorkAt a.scratch ∧
      scrWorkAt a.scratch + workSize m' (scrWorkAt a.scratch) ≤ a.scratch + scratchSize m a.scratch := by
    rw [hws, e5]; omega
  have hsha : ctxSha m' (ctxOf a) = a.scratch + 8 := hs.sha
  -- The three buffers against the shared reads.
  have shW : ApartFromShared m' (ctxOf a) a.type (scrWorkAt a.scratch) (workSize m' (scrWorkAt a.scratch)) := by
    refine apartFromShared_mk ?_ ?_ ?_ ?_
    · rw [F.same.size]; exact apart_mono hwR.1 hwR.2 hapS.1
    · rw [hws, e5, e6]; unfold Apart; omega
    · rw [hws, hsha, e5]; unfold Apart; omega
    · exact apart_mono hwR.1 hwR.2 (apart_comm hs.zeroScratch)
  have shO : ApartFromShared m' (ctxOf a) a.type a.root 32 := by
    refine apartFromShared_mk ?_ ?_ ?_ (apart_comm hs.zeroRoot)
    · rw [F.same.size]; exact hapR.1
    · rw [e6]; exact apart_comm (apart_mono (by omega) (by omega) (apart_comm hRS))
    · rw [hsha]; exact apart_comm (apart_mono (by omega) (by omega) (apart_comm hRS))
  have shL : ApartFromShared m' (ctxOf a) a.type (scrLevelAt a.scratch) levelSize := by
    refine apartFromShared_mk ?_ ?_ ?_ ?_
    · rw [F.same.size]; exact apart_mono hlevR.1 hlevR.2 hapS.1
    · rw [e4, e6]; unfold Apart levelSize; omega
    · rw [hsha, e4]; unfold Apart levelSize; omega
    · exact apart_mono hlevR.1 hlevR.2 (apart_comm hs.zeroScratch)
  have avOf : ∀ w n, a.scratch ≤ w → w + n ≤ a.scratch + scratchSize m a.scratch →
      ApartFromValue (descriptorAt m' a.type) m' (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value) w n := by
    intro w n h1 h2
    unfold ApartFromValue
    rw [F.span]
    intro p hp hw
    exact hapS.2 p hp (within_mono h1 h2 hw)
  have avO : ApartFromValue (descriptorAt m' a.type) m' (descriptorAt m a.type).root
      (MerkleLinks.topSlot m a.type a.value) a.root 32 := by
    unfold ApartFromValue
    rw [F.span]
    intro p hp hw
    exact hapR.2 p hp hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨descriptorValid_frame F.valid (hs.agree.mono fun p hp => Or.inl hp), hs.ctx⟩, ?_, l8, ?_, ?_, hrb,
      ?_, ?_, ?_, shW, shO, shL, avOf _ _ hwR.1 hwR.2, avO, avOf _ _ hlevR.1 hlevR.2, ?_,
      zeroAligned, ?_, ?_, ?_, ?_, ?_⟩
    · show LevelOf (descriptorAt m' a.type) m' (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value)
        (levelAt m' (scrLevelAt a.scratch))
      rw [hL]
      exact ⟨F.slotValid, Or.inl (valueLevel_frame F.agreeTop).symm⟩
    · show scrLevelAt a.scratch + levelSize ≤ 2 ^ 64
      omega
    · show WorkFor m' (scrWorkAt a.scratch) (workNeed (descriptorAt m' a.type) (descriptorAt m a.type).root)
      rw [workNeed_same F.same]
      refine ⟨w8, ?_, ?_⟩
      · rw [hws]; exact hneed
      · show scrWorkAt a.scratch + workSize m' (scrWorkAt a.scratch) ≤ 2 ^ 64
        omega
    · show Apart (scrWorkAt a.scratch) (workSize m' (scrWorkAt a.scratch)) a.root 32
      exact apart_mono hwR.1 hwR.2 (apart_comm hRS)
    · show Apart (scrWorkAt a.scratch) (workSize m' (scrWorkAt a.scratch)) (scrLevelAt a.scratch) levelSize
      rw [e4, e5]; unfold Apart levelSize; omega
    · show Apart a.root 32 (scrLevelAt a.scratch) levelSize
      exact apart_comm (apart_mono hlevR.1 hlevR.2 (apart_comm hRS))
    · show Apart (ctxOf a) 64 (ctxSha m' (ctxOf a)) 88
      rw [hsha]; unfold Apart ctxOf scrCtx; omega
    · show Apart (ctxZero m' (ctxOf a)) (65 * 32) (ctxSha m' (ctxOf a)) 88
      have h2 := hlevR.2
      rw [e4] at h2; unfold levelSize at h2
      rw [hsha]; exact apart_mono2 (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) hs.zeroScratch
    · show ((Builder.info (descriptorAt m' a.type) (descriptorAt m' a.type).fuel (descriptorAt m a.type).root).map
        (·.levels)).getD 0 ≤ Builder.maxLevels
      rw [fuel_same F.same, info_same F.same]; exact root_levels_le m a.type F.valid
    · show Apart a.type (descriptorAt m' a.type).size (ctxSha m' (ctxOf a)) 88
      rw [F.same.size, hsha]; exact apart_comm (apart_mono (by omega) (by omega) hapS.1)
    · show ApartFromValue (descriptorAt m' a.type) m' (descriptorAt m a.type).root
        (MerkleLinks.topSlot m a.type a.value) (ctxSha m' (ctxOf a)) 88
      rw [hsha]; exact avOf _ _ (by omega) (by omega)
    · show scrWorkAt a.scratch + workSize m' (scrWorkAt a.scratch) < 2 ^ 64
      rw [hws, e5]; omega
  · intro st m'' hr
    obtain ⟨h1, h2, _⟩ := hr
    have h2' : rootAt m'' a.root = levelRoot (descriptorAt m' a.type) m' (valueFuel (descriptorAt m' a.type))
        (levelAt m' (scrLevelAt a.scratch)) := h2
    rw [hL, valueFuel_same F.same, levelRoot_frame F.agreeTop hLv _ (valueFuel_ge _)] at h2'
    refine ⟨h1, h2', ?_⟩
    have hres := (HashTreeRootWalk.HashTreeRoot.result_iff_walk m a Status.OK m'' he).mpr
    apply hres
    unfold hashTreeRootWalk
    rw [if_neg big]
    dsimp only
    rw [ValueLevelWalk.valueLevelWalk_eq _ (ValueLevelWalk.kind_ne_zero m a.type F.valid) (ValueLevelWalk.spineOk m a.type F.valid)]
    exact ⟨rfl, h2'⟩
  · intro p hp
    rcases hp with hp | hp | hp
    · exact shared_in he hs big p hp
    · have hp' : Within (scrLevelAt a.scratch) levelSize p := hp
      exact Or.inr (Or.inl (Or.inr (within_mono hlevR.1 hlevR.2 hp')))
    · have hD : Ssz.Contract.LevelRoot.D m' (lrArgs m a) = descriptorAt m' a.type := rfl
      have hN : (lrArgs m a).node = (descriptorAt m a.type).root := rfl
      have hS : (lrArgs m a).slot = MerkleLinks.topSlot m a.type a.value := rfl
      rw [hD, hN, hS, F.span] at hp
      exact Or.inl (Or.inr (Or.inl hp))
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · exact Or.inl hp
    · have hp' : Within (scrWorkAt a.scratch) (workSize m' (scrWorkAt a.scratch)) p := hp
      exact Or.inr (within_mono hwR.1 hwR.2 hp')
    · have hp' : Within (scrLevelAt a.scratch + 64) 16 p := hp
      exact Or.inr (within_mono (by omega) (by rw [e4] at hp' ⊢; unfold levelSize at hlevR; omega) hp')
    · have hp' : Within (ctxSha m' (ctxOf a) + 24) 64 p := hp
      rw [hsha] at hp'
      exact Or.inr (within_mono (by omega) (by unfold levelSize at hlevR; omega) hp')

end

end Ssz.Proofs.Reference.CallSite.HashTreeRootCall
