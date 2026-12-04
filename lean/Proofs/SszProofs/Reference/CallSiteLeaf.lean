import SszProofs.Reference.CallSiteShared
import SszProofs.Reference.LevelWalk
import SszProofs.Reference.ChildShape
import SszProofs.Reference.CallSiteMeasure

/-!
Call-site lemmas, part 4: the two calls of `ssz_level_leaf(ctx, level, index, work, out)`
for a level that is not packed (the packed leaf calls nothing).

- `childLevel_call`: `ssz_child_level(ctx, level, index, work + 8)`. Before it the function
  has written only its stack, so the call memory agrees with `m` on the caller's readable
  bytes and on `work.size`.
- `levelRoot_call`: `ssz_level_root(ctx, work + 8, work + 104, out)` with the child `Level`
  that `ssz_child_level` wrote at `work + 8` and the child work's size field
  `work.size − 104` (`LevelWalk.LevelLeaf.leaf_work` places them). Its ghost node and slot
  are the child's, `childSlot`.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace Ssz.Proofs.Reference.CallSite.LeafCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

abbrev LArgs := Ssz.Contract.LevelLeaf.Args
local notation "LD" => Ssz.Contract.LevelLeaf.D
local notation "LL" => Ssz.Contract.LevelLeaf.L
local notation "Lidx" => Ssz.Contract.LevelLeaf.idx

/-- The arguments of the call of `ssz_child_level`. -/
def clArgs (a : LArgs) : Ssz.Contract.ChildLevel.Args :=
  ⟨a.ctx, a.level, a.index, leafChildLevelAt a.work, a.desc, a.node, a.slot⟩

/-- The child's node number and slot. -/
def childOf (m : Memory) (a : LArgs) : Nat × SlotRef := ChildSlot.childSlot (LD m a) m (LL m a) (Lidx m a)

/-- The arguments of the call of `ssz_level_root`, with the child's node number `cn` and slot `cs`
(the ghosts; `childOf` gives them). -/
def lrArgs (a : LArgs) (cn : Nat) (cs : SlotRef) : Ssz.Contract.LevelRoot.Args :=
  ⟨a.ctx, leafChildLevelAt a.work, leafChildWorkAt a.work, a.out, a.desc, cn, cs⟩

section
variable {m m' : Memory} {a : LArgs}

/-- The work facts of a leaf that is a value (the level is not packed; a gap included): the child
`Level` and the child work lie in the work area. -/
theorem work_facts (he : Ssz.Contract.LevelLeaf.entry m a) (hmode : (LL m a).mode ≠ modePacked) :
    a.work ≤ leafChildLevelAt a.work ∧ leafChildLevelAt a.work + levelSize = leafChildWorkAt a.work ∧
    leafChildLevelAt a.work % 8 = 0 ∧ leafChildWorkAt a.work % 8 = 0 ∧
    leafChildWorkAt a.work + leafChildWorkSize (workSize m a.work) = a.work + workSize m a.work ∧
    a.work + workSize m a.work ≤ 2 ^ 64 := by
  obtain ⟨e1, e2, e3, e4⟩ := LevelWalk.LevelLeaf.leaf_work_room m a he hmode
  have hf := ((he.2.2.2.2.2.2.2.1 hmode).1).2.2
  exact ⟨by unfold leafChildLevelAt; omega, e2, e1, e3, e4, hf⟩

/-- The child's work area fits in the child work (the leaf is not a gap). -/
theorem work_need (he : Ssz.Contract.LevelLeaf.entry m a) (hmode : (LL m a).mode ≠ modePacked)
    (hgap : childGap (LD m a) (LL m a) (Lidx m a) = false) :
    workNeed (LD m a) (childOf m a).1 ≤ leafChildWorkSize (workSize m a.work) := by
  obtain ⟨_, _, _, _, e5⟩ := LevelWalk.LevelLeaf.leaf_work m a he hmode hgap
  exact e5

/-- The entry of `ssz_child_level` at `m` itself. -/
theorem childEntry (he : Ssz.Contract.LevelLeaf.entry m a) (hmode : (LL m a).mode ≠ modePacked) :
    Ssz.Contract.ChildLevel.entry m (clArgs a) := by
  obtain ⟨c0, e2, c8, w8, wE, wF⟩ := work_facts he hmode
  obtain ⟨hx, hL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hE⟩ := id he
  obtain ⟨_, _, wL, wI, wS, wV⟩ := h6 hmode
  have hc : leafChildLevelAt a.work + levelSize ≤ a.work + workSize m a.work := by
    unfold levelSize at e2 ⊢; omega
  refine ⟨hx, hL, h1, h2, h3, h4, hmode, h5, c8, ?_, ?_, ?_, apartFromShared_mono c0 hc wS, h11,
    apartFromValue_mono c0 hc wV, h13⟩
  · show leafChildLevelAt a.work + levelSize ≤ 2 ^ 64
    omega
  · exact apart_mono c0 hc wL
  · exact apart_mono c0 hc wI

/-! ## `ssz_level_leaf` → `ssz_child_level` -/

/-- The call of `ssz_child_level`: (a) its entry at `m'`; (b) its result is the child `Level` and walk
fields computed at `m`; at a gap of a progressive container (`childGap`) the status is
`SSZ_PATH_INTO_GAP`, the child buffer is as at `m'` and the walk fields are as `childLevel` gives them;
(c) its readable bytes are the caller's, its writable bytes the caller's. -/
theorem childLevel_call (he : Ssz.Contract.LevelLeaf.entry m a) (hmode : (LL m a).mode ≠ modePacked)
    (ha : AgreeOn (Ssz.Contract.LevelLeaf.readable m a) m m') :
    Ssz.Contract.ChildLevel.entry m' (clArgs a) ∧
    (∀ st m'', Ssz.Contract.ChildLevel.result m' (clArgs a) st m'' →
      let r := childLevel (LD m a) m (LL m a) (Lidx m a)
      (childGap (LD m a) (LL m a) (Lidx m a) = true →
        st = Status.PATH_INTO_GAP ∧ (∀ p, Within (leafChildLevelAt a.work) levelSize p → m'' p = m' p) ∧
          HoldsU64 m'' (a.level + 64) r.2.1 ∧ HoldsU64 m'' (a.level + 72) r.2.2) ∧
      (childGap (LD m a) (LL m a) (Lidx m a) = false →
        st = Status.OK ∧ HoldsLevel m'' (leafChildLevelAt a.work) r.1 ∧
          HoldsU64 m'' (a.level + 64) r.2.1 ∧ HoldsU64 m'' (a.level + 72) r.2.2)) ∧
    (∀ p, Ssz.Contract.ChildLevel.readable m' (clArgs a) p → Ssz.Contract.LevelLeaf.readable m a p) ∧
    (∀ p, Ssz.Contract.ChildLevel.writable m' (clArgs a) p → Ssz.Contract.LevelLeaf.writable m a p) := by
  have hc := childEntry he hmode
  have hr : AgreeOn (Ssz.Contract.ChildLevel.readable m (clArgs a)) m m' := ha.mono fun p hp => hp
  obtain ⟨c0, e2, _, _, _, _⟩ := work_facts he hmode
  have hcw : leafChildLevelAt a.work + levelSize ≤ a.work + workSize m a.work := by
    obtain ⟨_, _, _, _, wE, _⟩ := work_facts he hmode
    unfold levelSize at e2 ⊢; omega
  refine ⟨ChildLevelFrame.entry_frame hc hr, ?_, ?_, ?_⟩
  · intro st m'' h
    have h' := ChildLevelFrame.result_frame_both hc hr h
    have hD : Ssz.Contract.ChildLevel.D m (clArgs a) = LD m a := rfl
    have hL : Ssz.Contract.ChildLevel.L m (clArgs a) = LL m a := rfl
    have hI : Ssz.Contract.ChildLevel.idx m (clArgs a) = Lidx m a := rfl
    have hC : (clArgs a).child = leafChildLevelAt a.work := rfl
    have hl : (clArgs a).level = a.level := rfl
    dsimp only at h' ⊢
    rw [hD, hL, hI, hC, hl] at h'
    exact h'
  · intro p hp
    rw [ChildLevelFrame.readable_frame hc hr] at hp
    exact hp
  · intro p hp
    rcases hp with hp | hp
    · exact Or.inr (Or.inl ⟨hmode, within_mono c0 hcw hp⟩)
    · exact Or.inr (Or.inr (Or.inl hp))

/-! ## `ssz_level_leaf` → `ssz_level_root` -/

/-- The call memory of the second call. -/
structure RootSetup (m m' : Memory) (a : LArgs) : Prop where
  agree : L0Agree m m' a.ctx a.desc
  span : AgreeOn (slotSpan (LD m a) m a.node a.slot) m m'
  child : HoldsLevel m' (leafChildLevelAt a.work) (childLevel (LD m a) m (LL m a) (Lidx m a)).1
  childWork : HoldsU64 m' (leafChildWorkAt a.work) (leafChildWorkSize (workSize m a.work))

/-- The call of `ssz_level_root` on the child (the leaf is not a gap: at a gap `ssz_child_level`
returns `SSZ_PATH_INTO_GAP` and the leaf is 32 zero bytes, `leafRoot_of_gap`): (a) its entry at `m'`;
(b) its result is the caller's leaf root at `m`; (c) its readable bytes are the caller's readable or
writable bytes, its writable bytes the caller's. -/
theorem levelRoot_call (he : Ssz.Contract.LevelLeaf.entry m a) (hmode : (LL m a).mode ≠ modePacked)
    (hgap : childGap (LD m a) (LL m a) (Lidx m a) = false) (hs : RootSetup m m' a) :
    Ssz.Contract.LevelRoot.entry m' (lrArgs a (childOf m a).1 (childOf m a).2) ∧
    (∀ st m'', Ssz.Contract.LevelRoot.result m' (lrArgs a (childOf m a).1 (childOf m a).2) st m'' →
      st = Status.OK ∧ rootAt m'' a.out = leafRoot (LD m a) m (valueFuel (LD m a)) (LL m a) (Lidx m a)) ∧
    (∀ p, Ssz.Contract.LevelRoot.readable m' (lrArgs a (childOf m a).1 (childOf m a).2) p →
      Ssz.Contract.LevelLeaf.readable m a p ∨ Ssz.Contract.LevelLeaf.writable m a p) ∧
    (∀ p, Ssz.Contract.LevelRoot.writable m' (lrArgs a (childOf m a).1 (childOf m a).2) p → Ssz.Contract.LevelLeaf.writable m a p) := by
  obtain ⟨c0, e2, c8, w8, wE, wF⟩ := work_facts he hmode
  have wN := work_need he hmode hgap
  obtain ⟨hx, hL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, x1, x2, x3, x4, c1, c2, hW⟩ := id he
  obtain ⟨_, wO, wL, wI, wS, wV⟩ := h6 hmode
  have hDm : LD m a = descriptorAt m a.desc := rfl
  have hco : childOf m a = ChildSlot.childSlot (descriptorAt m a.desc) m (LL m a) (Lidx m a) := rfl
  rw [hDm] at hL h12 wV
  obtain ⟨hcl, hcv, hcs⟩ := ChildPositions.child_slot_any m a.desc a.node a.slot (LL m a) (Lidx m a) hx.1 hL hmode h5 hgap
  rw [← hco] at hcl hcv hcs
  have hcap := ChildPositions.child_apart_any m a.desc a.node a.slot (LL m a) (Lidx m a) hx.1 hL hmode h5 hgap
  have hlt := Measure.child_levels_lt m a.desc a.node a.slot (LL m a) (Lidx m a) hx.1 hL hmode h5 hgap
  unfold Measure.levelsOf at hlt
  rw [← hco] at hlt
  generalize hcn : (childOf m a).1 = cn at hcl hcv hcs wN hlt ⊢
  generalize hcs' : (childOf m a).2 = cs at hcl hcv hcs ⊢
  have hA : SlotAgree m m' a.desc a.node a.slot := ⟨hx.1, hL.1, hs.agree.desc, hs.span⟩
  obtain ⟨f1, f2, f3, f4⟩ := merkleExtra_agree hx hs.agree (i := a.node) (j := cn) ⟨x1, x2, x3, x4⟩
    (Nat.le_of_succ_le hlt)
  have g1 := (shaApart_agree hx hs.agree hA ⟨c1, c2⟩).1
  have hC : SlotAgree m m' a.desc cn cs := hA.sub _ _ hcv hcs
  have hLc : LevelOf (descriptorAt m a.desc) m cn cs
      (valueLevel (descriptorAt m a.desc) m cn cs) := ⟨hcv, Or.inl rfl⟩
  have hlev : levelAt m' (leafChildLevelAt a.work) =
      valueLevel (descriptorAt m a.desc) m cn cs := by
    rw [levelAt_of_holds hs.child]; exact hcl
  have hws : workSize m' (leafChildWorkAt a.work) = leafChildWorkSize (workSize m a.work) := hs.childWork.2
  have hAS := apartFromShared_agree hx hs.agree
  have hCA := hC.apart
  have hcL : a.work ≤ leafChildLevelAt a.work ∧ leafChildLevelAt a.work + levelSize ≤ a.work + workSize m a.work := by
    unfold levelSize at e2 ⊢; omega
  have hcW : a.work ≤ leafChildWorkAt a.work ∧
      leafChildWorkAt a.work + leafChildWorkSize (workSize m a.work) ≤ a.work + workSize m a.work := by
    unfold levelSize at e2; omega
  have avC : ∀ w n, ApartFromValue (descriptorAt m a.desc) m a.node a.slot w n →
      ApartFromValue (descriptorAt m' a.desc) m' cn cs w n := fun w n h =>
    (hCA w n).mpr (by have := hcap w n h; rw [← hco, hcn, hcs'] at this; exact this)
  have fc : (lrArgs a cn cs).ctx = a.ctx := rfl
  have fl : (lrArgs a cn cs).level = leafChildLevelAt a.work := rfl
  have fw : (lrArgs a cn cs).work = leafChildWorkAt a.work := rfl
  have fo : (lrArgs a cn cs).out = a.out := rfl
  have fd : (lrArgs a cn cs).desc = a.desc := rfl
  have fn : (lrArgs a cn cs).node = cn := rfl
  have fs : (lrArgs a cn cs).slot = cs := rfl
  have fD : Ssz.Contract.LevelRoot.D m' (lrArgs a cn cs) = descriptorAt m' a.desc := rfl
  have fL : Ssz.Contract.LevelRoot.L m' (lrArgs a cn cs) = levelAt m' (leafChildLevelAt a.work) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Ssz.Contract.LevelRoot.entry
    rw [fD, fL, fc, fl, fw, fo, fd, fn, fs, hws]
    refine ⟨context_agree hx hs.agree, ?_, c8, ?_, ⟨w8, ?_, ?_⟩, h7, ?_, ?_, ?_, ?_, (hAS _ _).mpr h10, ?_, ?_, ?_, ?_,
      f1, f2, f3, f4, g1, ?_, ?_⟩
    · rw [hlev]; exact levelOf_frame hC hLc
    · show leafChildLevelAt a.work + levelSize ≤ 2 ^ 64
      omega
    · show workNeed (descriptorAt m' a.desc) cn ≤ workSize m' (leafChildWorkAt a.work)
      rw [workNeed_same hC.same, hws]; exact wN
    · show leafChildWorkAt a.work + workSize m' (leafChildWorkAt a.work) ≤ 2 ^ 64
      rw [hws]; omega
    · exact apart_mono hcW.1 hcW.2 wO
    · exact Or.inr (Nat.le_of_eq e2)
    · exact apart_comm (apart_mono hcL.1 hcL.2 wO)
    · exact (hAS _ _).mpr (apartFromShared_mono hcW.1 hcW.2 wS)
    · exact (hAS _ _).mpr (apartFromShared_mono hcL.1 hcL.2 wS)
    · exact avC _ _ (apartFromValue_mono hcW.1 hcW.2 wV)
    · exact avC _ _ h12
    · exact avC _ _ (apartFromValue_mono hcL.1 hcL.2 wV)
    · rw [hs.agree.shaEq]; exact avC _ _ c2
    · have := hW hmode; omega
  · intro st m'' hr
    obtain ⟨r1, r2, _⟩ := hr
    rw [fD, fL, fo, hlev, valueFuel_same hC.same, levelRoot_frame hC hLc _ (valueFuel_ge _), ← hcl] at r2
    refine ⟨r1, ?_⟩
    rw [r2]
    show _ = leafRoot (descriptorAt m a.desc) m (valueFuel (descriptorAt m a.desc)) (LL m a) (Lidx m a)
    rw [leafRoot_of_not_gap (descriptorAt m a.desc) m _ (LL m a) (Lidx m a) hmode hgap]
  · intro p hp
    rcases hp with hp | hp | hp
    · left; left
      have hp' : sharedReads m' a.ctx a.desc p := hp
      rw [sharedReads_agree hx hs.agree] at hp'; exact hp'
    · rw [fl] at hp
      exact Or.inr (Or.inr (Or.inl ⟨hmode, within_mono hcL.1 hcL.2 hp⟩))
    · rw [fD, fn, fs, hC.slotSame.span] at hp
      exact Or.inl (Or.inr (Or.inr (Or.inr (hcs p hp))))
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · exact Or.inl hp
    · rw [fw, hws] at hp
      exact Or.inr (Or.inl ⟨hmode, within_mono hcW.1 hcW.2 hp⟩)
    · have hp' : Within (leafChildLevelAt a.work + 64) 16 p := hp
      exact Or.inr (Or.inl ⟨hmode, within_mono (by omega) (by unfold levelSize at hcL; omega) hp'⟩)
    · have hp' : shaInput m' a.ctx p := hp
      rw [shaInput_agree hs.agree] at hp'
      exact Or.inr (Or.inr (Or.inr hp'))

end

end Ssz.Proofs.Reference.CallSite.LeafCall
