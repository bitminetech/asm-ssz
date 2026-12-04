import SszProofs.Reference.CallSiteBuildProof

/-!
Call-site lemmas, part 5b: `ssz_build_proof` → `ssz_value_level` (label 30, each pass),
and the level state it starts.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.BuildProofCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

section
variable {m m' : Memory} {a : BArgs} {slot : Nat}

/-- The arguments of the call of `ssz_value_level`. -/
def vlArgs (m : Memory) (a : BArgs) (slot : Nat) : Ssz.Contract.ValueLevel.Args :=
  ⟨ctxOf a, (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root, slot, a.scratch + scrLevel, a.type⟩

theorem top_sub (he : Ssz.Contract.BuildProof.entry m a) :
    ∀ p, slotSpan (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value) p →
      valueBytes m a.type a.value p := by
  intro p hp
  rw [topSpan_eq m a.type a.value he.1.1.2.2.2.2.2.2.2.1] at hp; exact hp

theorem top_valid (he : Ssz.Contract.BuildProof.entry m a) :
    SlotValid (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value) := by
  obtain ⟨⟨hv, x, hx⟩, _⟩ := he
  exact MerkleLinks.slotValid_root m a.type a.value x hv hx

/-- The call of `ssz_value_level` at label 30: (a) its entry at `m'`; (b) its result is the
`Level` of the caller's value at `m`; (c) its readable bytes are the caller's, its `Ctx`,
`sha` and zero roots, and the slot; its writable bytes are in `scratch`. -/
theorem valueLevel_call (he : Ssz.Contract.BuildProof.entry m a) (hs : Setup m m' a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (slot8 : slot % 8 = 0) (slotFits : Fits slot 32) (slotScratch : Apart slot 32 a.scratch (scratchSize m a.scratch))
    (hslot : slotAt m' slot = topSlotRef m a.type a.value) :
    Ssz.Contract.ValueLevel.entry m' (vlArgs m a slot) ∧
    (∀ st m'', Ssz.Contract.ValueLevel.result m' (vlArgs m a slot) st m'' →
      st = Status.OK ∧ HoldsLevel m'' (a.scratch + scrLevel)
        (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value))) ∧
    (∀ p, Ssz.Contract.ValueLevel.readable m' (vlArgs m a slot) p →
      Ssz.Contract.BuildProof.readable m a p ∨ Ssz.Contract.BuildProof.writable m a p ∨
        Within slot 32 p ∨ Within (ctxZero m' (ctxOf a)) (65 * 32) p) ∧
    (∀ p, Ssz.Contract.ValueLevel.writable m' (vlArgs m a slot) p → Ssz.Contract.BuildProof.writable m a p) := by
  have F := facts he hs
  have hz := size_ge he big
  have hA := slotAgree he hs (top_valid he) (top_sub he)
  have hroot := F.valid.2.2.2.2.2.2.2.1
  obtain ⟨hAS, hAV⟩ := scratch_apart he hs (top_sub he) hA (a.scratch + scrLevel) levelSize (Nat.le_refl _)
    (by unfold scrLevel levelSize; omega)
  have hni : Ssz.Contract.ValueLevel.nodeIndex m' (vlArgs m a slot) = (descriptorAt m a.type).root := by
    show (descriptorAt m' a.type).nodeIndex ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root) = _
    rw [nodeIndex_same F.same, MerkleLevels.nodeIndex_nodeAddr]
  have hsr : Ssz.Contract.ValueLevel.slotRef m' (vlArgs m a slot) = MerkleLinks.topSlot m a.type a.value := hslot
  have hD : Ssz.Contract.ValueLevel.D m' (vlArgs m a slot) = descriptorAt m' a.type := rfl
  have fl : (vlArgs m a slot).level = a.scratch + scrLevel := rfl
  have fc : (vlArgs m a slot).ctx = ctxOf a := rfl
  have fs : (vlArgs m a slot).slot = slot := rfl
  have fd : (vlArgs m a slot).desc = a.type := rfl
  have hlR : a.scratch ≤ a.scratch + scrLevel ∧ a.scratch + scrLevel + levelSize ≤ a.scratch + scratchSize m a.scratch := by
    unfold scrLevel levelSize; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Ssz.Contract.ValueLevel.entry
    rw [hni, hsr, hD, fl, fc, fs, fd]
    refine ⟨F.context, ?_, slot8, slotFits, slotValid_frame_at hA.valid hA.desc hA.slot hA.span, ?_, ?_, hAS,
      apart_mono hlR.1 hlR.2 (apart_comm slotScratch), hAV⟩
    · show (descriptorAt m' a.type).IsNodeAddr _
      rw [isNodeAddr_same F.same]; exact ⟨_, hroot, rfl⟩
    · unfold scrLevel; have := he.2.2.1.1; omega
    · show a.scratch + scrLevel + levelSize ≤ 2 ^ 64
      omega
  · intro st m'' hr
    obtain ⟨h1, h2⟩ := hr
    rw [hni, hsr, hD, fl, valueLevel_frame hA] at h2
    exact ⟨h1, h2⟩
  · intro p hp
    rcases hp with hp | hp | hp
    · rw [fc, fd] at hp
      rcases shared_in he hs big p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl hp))
    · have hspan : slotSpan (descriptorAt m' a.type) m' (descriptorAt m a.type).root
          (MerkleLinks.topSlot m a.type a.value) = valueBytes m a.type a.value := by
        rw [hA.slotSame.span]; exact topSpan_eq m a.type a.value hroot
      rw [hni, hsr, hD, hspan] at hp
      exact Or.inl (Or.inr (Or.inl hp))
  · intro p hp
    have hp' : Within (a.scratch + scrLevel) levelSize p := hp
    exact Or.inr (within_mono hlR.1 hlR.2 hp')

/-- After the call of `ssz_value_level` and the work's size field (`scratch.size − 256`),
the level state of a pass holds for the caller's value. -/
theorem initState {m'' : Memory} (he : Ssz.Contract.BuildProof.entry m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hlev : HoldsLevel m'' (a.scratch + scrLevel)
      (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value)))
    (hwork : HoldsU64 m'' (a.scratch + scrWork) (scratchSize m a.scratch - scrWork)) :
    LevelState m m'' a (a.scratch + scrLevel) (a.scratch + scrWork) (descriptorAt m a.type).root
      (MerkleLinks.topSlot m a.type a.value) := by
  have hz := size_ge he big
  have hws : workSize m'' (a.scratch + scrWork) = scratchSize m a.scratch - 256 := hwork.2
  refine ⟨Nat.le_refl _, by unfold scrWork scrLevel levelSize; omega, ?_, ?_, ?_, ?_, top_sub he,
    root_levels_le m a.type he.1.1⟩
  · unfold scrWork; have := he.2.2.1.1; omega
  · rw [hws]; unfold scrWork; omega
  · rw [hws]; exact hz.2.2
  · rw [levelAt_of_holds hlev]; exact ⟨top_valid he, Or.inl rfl⟩

end

end Ssz.Proofs.Reference.CallSite.BuildProofCall
