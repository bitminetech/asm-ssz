import SszProofs.Reference.CallSiteBase
import SszProofs.Reference.FrameWalk
import SszProofs.Reference.HashTreeRootWalk
import SszReference.Contract.ssz_hash_tree_root

/-!
Call-site lemmas, part 1: the two calls of `ssz_hash_tree_root` (asm/core/arm64/ssz.s).

At entry memory `m` the contract `HashTreeRoot.entry m a` holds and the size check has
passed (`big`). Before its calls the function has written, in `scratch`, the `sha`
ByteList (`scratch + 8`) and the `Ctx` (`scratch + 96`), and on its stack the slot of the
caller's value. `Setup m m' a slot` states what the call memory `m'` must meet: it agrees
with `m` on the caller's `readable` bytes, it holds a `Ctx` filled from `type` whose `sha`
field is `scratch + 8`, the zero roots it names are apart from `scratch` and `root`, and
the slot's 32 stack bytes are apart from `scratch`.

- `valueLevel_call`: the call `ssz_value_level(ctx, node, slot, scratch + 160)` with the
  slot holding `topSlotRef`;
- `levelRoot_call`: the call `ssz_level_root(ctx, scratch + 160, scratch + 256, root)` with
  the level as `ssz_value_level` wrote it and the work size as step 6 writes it; its
  result is the caller's contract result with status 0.
-/
namespace Ssz.Proofs.Reference.CallSite.HashTreeRootCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

abbrev HArgs := Ssz.Contract.HashTreeRoot.Args

/-- The `Ctx` address of the call. -/
def ctxOf (a : HArgs) : Nat := a.scratch + scrCtx

/-- What the call memory `m'` meets at both calls. -/
structure Setup (m m' : Memory) (a : HArgs) (slot : Nat) : Prop where
  agree : AgreeOn (Ssz.Contract.HashTreeRoot.readable m a) m m'
  ctx : CtxFor m' (ctxOf a) a.type
  sha : ctxSha m' (ctxOf a) = a.scratch + scrSha
  zeroScratch : Apart (ctxZero m' (ctxOf a)) (65 * 32) a.scratch (scratchSize m a.scratch)
  zeroRoot : Apart (ctxZero m' (ctxOf a)) (65 * 32) a.root 32
  slot8 : slot % 8 = 0
  slotFits : Fits slot 32
  slotScratch : Apart slot 32 a.scratch (scratchSize m a.scratch)

/-- The arguments of the call of `ssz_value_level`. -/
def vlArgs (m : Memory) (a : HArgs) (slot : Nat) : Ssz.Contract.ValueLevel.Args :=
  ⟨ctxOf a, (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root, slot, scrLevelAt a.scratch, a.type⟩

/-- The arguments of the call of `ssz_level_root`. -/
def lrArgs (m : Memory) (a : HArgs) : Ssz.Contract.LevelRoot.Args :=
  ⟨ctxOf a, scrLevelAt a.scratch, scrWorkAt a.scratch, a.root, a.type, (descriptorAt m a.type).root,
    MerkleLinks.topSlot m a.type a.value⟩

section
variable {m m' : Memory} {a : HArgs} {slot : Nat}

/-- The facts at `m` that both calls use. -/
structure Facts (m m' : Memory) (a : HArgs) : Prop where
  valid : DescriptorValid m a.type
  agreeTop : SlotAgree m m' a.type (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value)
  same : DescSame (descriptorAt m a.type) (descriptorAt m' a.type)
  slotValid : SlotValid (descriptorAt m' a.type) m' (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value)
  span : slotSpan (descriptorAt m' a.type) m' (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value) =
    valueBytes m a.type a.value
  descBytes : descriptorBytes m' a.type = descriptorBytes m a.type

theorem facts (he : Ssz.Contract.HashTreeRoot.entry m a) (hs : Setup m m' a slot) : Facts m m' a := by
  obtain ⟨⟨hv, x, hx⟩, _⟩ := he
  have hda : AgreeOn (descriptorBytes m a.type) m m' := hs.agree.mono fun p hp => Or.inl hp
  have hA := topAgree hv hx hda (hs.agree.mono fun p hp => Or.inr (Or.inl hp))
  refine ⟨hv, hA, hA.same, slotValid_frame_at hA.valid hA.desc hA.slot hA.span, ?_,
    descriptorBytes_frame hv hda⟩
  rw [hA.slotSame.span]; exact topSpan_eq m a.type a.value hv.2.2.2.2.2.2.2.1

/-- The scratch layout once the size check passes. -/
theorem layout (he : Ssz.Contract.HashTreeRoot.entry m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    scrWorkAt a.scratch % 8 = 0 ∧ scrLevelAt a.scratch % 8 = 0 ∧
      a.scratch + 256 + (scratchSize m a.scratch - 256) = a.scratch + scratchSize m a.scratch ∧
      scrLevelAt a.scratch = a.scratch + 160 ∧ scrWorkAt a.scratch = a.scratch + 256 ∧ ctxOf a = a.scratch + 96 ∧
      workNeed (descriptorAt m a.type) (descriptorAt m a.type).root ≤ scratchSize m a.scratch - 256 ∧
      a.scratch + scratchSize m a.scratch ≤ 2 ^ 64 := by
  have h := HashTreeRootWalk.scratch_work m a.type a.scratch he.1.1 he.2.1.1 big
  have hf := he.2.1.2.2
  unfold scrWorkAt scrLevelAt scrWorkSize scrWork scrLevel at h
  unfold scrWorkAt scrLevelAt ctxOf scrCtx scrLevel scrWork
  unfold Fits at hf
  omega

/-- The shared reads of the call memory lie in the caller's readable or writable bytes, or
in the zero roots. -/
theorem shared_in (he : Ssz.Contract.HashTreeRoot.entry m a) (hs : Setup m m' a slot)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) (p : Address)
    (hp : sharedReads m' (ctxOf a) a.type p) :
    Ssz.Contract.HashTreeRoot.readable m a p ∨ Ssz.Contract.HashTreeRoot.writable m a p ∨
      Within (ctxZero m' (ctxOf a)) (65 * 32) p := by
  have F := facts he hs
  obtain ⟨_, _, e3, _, e5, e6, _, _⟩ := layout he big
  rcases hp with hp | hp | hp | hp
  · left; left; rw [F.descBytes] at hp; exact hp
  · right; left; right
    exact within_mono (by rw [e6]; omega) (by rw [e6]; omega) hp
  · right; left; right
    rw [hs.sha] at hp
    exact within_mono (by unfold scrSha; omega) (by unfold scrSha; omega) hp
  · right; right; exact hp

/-! ## `ssz_hash_tree_root` → `ssz_value_level` -/

/-- The call of `ssz_value_level`: (a) its entry at `m'`, (b) its result is the `Level` of the
caller's value at `m`, (c) its readable bytes are the caller's, its `Ctx`, `sha` and zero
roots, and the slot; its writable bytes are in `scratch`. -/
theorem valueLevel_call (he : Ssz.Contract.HashTreeRoot.entry m a) (hs : Setup m m' a slot)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hslot : slotAt m' slot = topSlotRef m a.type a.value) :
    Ssz.Contract.ValueLevel.entry m' (vlArgs m a slot) ∧
    (∀ st m'', Ssz.Contract.ValueLevel.result m' (vlArgs m a slot) st m'' →
      st = Status.OK ∧ HoldsLevel m'' (scrLevelAt a.scratch)
        (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value))) ∧
    (∀ p, Ssz.Contract.ValueLevel.readable m' (vlArgs m a slot) p →
      Ssz.Contract.HashTreeRoot.readable m a p ∨ Ssz.Contract.HashTreeRoot.writable m a p ∨
        Within slot 32 p ∨ Within (ctxZero m' (ctxOf a)) (65 * 32) p) ∧
    (∀ p, Ssz.Contract.ValueLevel.writable m' (vlArgs m a slot) p → Ssz.Contract.HashTreeRoot.writable m a p) := by
  have F := facts he hs
  have L := layout he big
  obtain ⟨_, e2, e3, e4, _, e6, _, hfit⟩ := L
  obtain ⟨_, hsb, _, _, hapR, hapS, _⟩ := id he
  have hroot := F.valid.2.2.2.2.2.2.2.1
  have hni : Ssz.Contract.ValueLevel.nodeIndex m' (vlArgs m a slot) = (descriptorAt m a.type).root := by
    show (descriptorAt m' a.type).nodeIndex ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root) = _
    rw [nodeIndex_same F.same, MerkleLevels.nodeIndex_nodeAddr]
  have hsr : Ssz.Contract.ValueLevel.slotRef m' (vlArgs m a slot) = MerkleLinks.topSlot m a.type a.value := hslot
  have hD : Ssz.Contract.ValueLevel.D m' (vlArgs m a slot) = descriptorAt m' a.type := rfl
  have hsz : ScratchBuffer m a.scratch := hsb
  have hlev : a.scratch ≤ scrLevelAt a.scratch ∧ scrLevelAt a.scratch + levelSize ≤ a.scratch + scratchSize m a.scratch := by
    rw [e4]; unfold levelSize; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨descriptorValid_frame F.valid (hs.agree.mono fun p hp => Or.inl hp), hs.ctx⟩, ?_, hs.slot8,
      hs.slotFits, ?_, e2, ?_, ?_, ?_, ?_⟩
    · show (descriptorAt m' a.type).IsNodeAddr _
      rw [isNodeAddr_same F.same]; exact ⟨_, hroot, rfl⟩
    · rw [hni, hsr, hD]; exact F.slotValid
    · show scrLevelAt a.scratch + levelSize ≤ 2 ^ 64
      omega
    · refine apartFromShared_mk ?_ ?_ ?_ ?_
      · show Apart (scrLevelAt a.scratch) levelSize a.type (descriptorAt m' a.type).size
        rw [F.same.size]; exact apart_mono hlev.1 hlev.2 hapS.1
      · show Apart (scrLevelAt a.scratch) levelSize (ctxOf a) 64
        rw [e4, e6]; unfold Apart levelSize; omega
      · show Apart (scrLevelAt a.scratch) levelSize (ctxSha m' (ctxOf a)) 88
        rw [hs.sha, e4]; unfold Apart levelSize scrSha; omega
      · show Apart (scrLevelAt a.scratch) levelSize (ctxZero m' (ctxOf a)) (65 * 32)
        exact apart_mono hlev.1 hlev.2 (apart_comm hs.zeroScratch)
    · exact apart_mono hlev.1 hlev.2 (apart_comm hs.slotScratch)
    · rw [hni, hsr, hD]
      unfold ApartFromValue
      rw [F.span]
      intro p hp hw
      have hw' : Within (scrLevelAt a.scratch) levelSize p := hw
      exact hapS.2 p hp (within_mono hlev.1 hlev.2 hw')
  · intro st m'' hr
    obtain ⟨h1, h2⟩ := hr
    rw [hni, hsr, hD, valueLevel_frame F.agreeTop] at h2
    exact ⟨h1, h2⟩
  · intro p hp
    rcases hp with hp | hp | hp
    · rcases shared_in he hs big p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl hp))
    · rw [hni, hsr, hD, F.span] at hp
      exact Or.inl (Or.inr (Or.inl hp))
  · intro p hp
    exact Or.inr (within_mono hlev.1 hlev.2 hp)

end

end Ssz.Proofs.Reference.CallSite.HashTreeRootCall
