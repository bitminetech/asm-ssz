import SszProofs.Reference.CallSiteBuildProof3
import SszProofs.Reference.CallSiteMeasure

/-!
Call-site lemmas, part 5d: `ssz_build_proof` → `ssz_child_level` (label 38, both passes),
and the level state of the next level.

The call is `ssz_child_level(ctx, lv, x, w + 8)` at a level state `(lv, w, i, s)`, with `q`
(the leaf of `treeLoop`/`qLoop`) at the stack address `x`. After it the function writes the
child work's size `workSize w − 104` at `w + 104`; `nextState` gives the level state
`(w + 8, w + 104)` of the child, whose node and slot are `childSlot`.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.BuildProofCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

/-- The arguments of a call of `ssz_child_level`. -/
def clArgs (a : BArgs) (lv w x i : Nat) (s : SlotRef) : Ssz.Contract.ChildLevel.Args :=
  ⟨ctxOf a, lv, x, w + 8, a.type, i, s⟩

theorem findPosition_same {D D' : Descriptor} (h : DescSame D D') (idx : Nat) :
    ∀ r e, D'.findPosition idx e r = D.findPosition idx e r := by
  intro r
  induction r with
  | zero => intro e; simp [Descriptor.findPosition]
  | succ r ih => intro e; simp only [Descriptor.findPosition, h.field, ih]

/-- A gap of a `POSITIONS` level reads only the descriptor's nodes and field records. -/
theorem childGap_same {D D' : Descriptor} (h : DescSame D D') (L : Level) (k : Nat) :
    childGap D' L k = childGap D L k := by
  unfold childGap Descriptor.positionField
  simp only [h.node, nodeIndex_same h, findPosition_same h]

section
variable {m m' : Memory} {a : BArgs}

/-- The work of a level whose leaves are values holds the child `Level` and the child work. -/
theorem work_child {lv w i q : Nat} {s : SlotRef} (he : Ssz.Contract.BuildProof.entry m a)
    (st : LevelState m m' a lv w i s) (hmode : (levelAt m' lv).mode ≠ modePacked) (hq : q < (levelAt m' lv).count) :
    workNeed (descriptorAt m a.type) (ChildSlot.childSlot (descriptorAt m a.type) m (levelAt m' lv) q).1 + 104 ≤ workSize m' w := by
  have hcw := ChildShape.child_work m a.type i s _ q he.1.1 st.level hmode hq
  have hn := st.need
  unfold leafWorkNeed at hcw
  unfold levelSize at hcw
  omega

/-- The call of `ssz_child_level`: (a) its entry at `m'`; (b) its result at a gap of a `POSITIONS`
level (`childGap` at `m`) is `SSZ_PATH_INTO_GAP` with `child` not written, else the child `Level`
of leaf `q` and the walk fields at `m`; (c) its readable bytes are the caller's readable or
writable bytes, the index word and the zero roots; its writable bytes the caller's. -/
theorem childLevel_call {lv w i x q : Nat} {s : SlotRef} (he : Ssz.Contract.BuildProof.entry m a)
    (hs : Setup m m' a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (st : LevelState m m' a lv w i s) (x8 : x % 8 = 0) (xFits : Fits x 8)
    (xScratch : Apart x 8 a.scratch (scratchSize m a.scratch)) (hx : HoldsU64 m' x q)
    (hmode : (levelAt m' lv).mode ≠ modePacked) (hq : q < (levelAt m' lv).count) :
    Ssz.Contract.ChildLevel.entry m' (clArgs a lv w x i s) ∧
    (∀ st' m'', Ssz.Contract.ChildLevel.result m' (clArgs a lv w x i s) st' m'' →
      let r := childLevel (descriptorAt m a.type) m (levelAt m' lv) q
      (childGap (descriptorAt m a.type) (levelAt m' lv) q = true →
        st' = Status.PATH_INTO_GAP ∧ (∀ p, Within (w + 8) levelSize p → m'' p = m' p) ∧
          HoldsU64 m'' (lv + 64) r.2.1 ∧ HoldsU64 m'' (lv + 72) r.2.2) ∧
      (childGap (descriptorAt m a.type) (levelAt m' lv) q = false →
        st' = Status.OK ∧ HoldsLevel m'' (w + 8) r.1 ∧ HoldsU64 m'' (lv + 64) r.2.1 ∧
          HoldsU64 m'' (lv + 72) r.2.2)) ∧
    (∀ p, Ssz.Contract.ChildLevel.readable m' (clArgs a lv w x i s) p →
      Ssz.Contract.BuildProof.readable m a p ∨ Ssz.Contract.BuildProof.writable m a p ∨ Within x 8 p ∨
        Within (ctxZero m' (ctxOf a)) (65 * 32) p) ∧
    (∀ p, Ssz.Contract.ChildLevel.writable m' (clArgs a lv w x i s) p → Ssz.Contract.BuildProof.writable m a p) := by
  have F := facts he hs
  have hz := size_ge he big
  have hA := slotAgree he hs st.level.1 st.sub
  have hwc := work_child he st hmode hq
  have hlv : a.scratch + scrLevel ≤ lv ∧ lv + levelSize ≤ a.scratch + scratchSize m a.scratch := by
    have := st.wEq; have := st.wEnd; have := st.lvLo; omega
  have hcR : a.scratch + scrLevel ≤ w + 8 ∧ w + 8 + levelSize ≤ a.scratch + scratchSize m a.scratch := by
    have := st.wEq; have := st.wEnd; have := st.lvLo; unfold levelSize at *; omega
  obtain ⟨sL, vL⟩ := scratch_apart he hs st.sub hA lv levelSize hlv.1 hlv.2
  obtain ⟨sC, vC⟩ := scratch_apart he hs st.sub hA (w + 8) levelSize hcR.1 hcR.2
  have hsc : a.scratch ≤ a.scratch + scrLevel := by unfold scrLevel; omega
  have hD : Ssz.Contract.ChildLevel.D m' (clArgs a lv w x i s) = descriptorAt m' a.type := rfl
  have hL : Ssz.Contract.ChildLevel.L m' (clArgs a lv w x i s) = levelAt m' lv := rfl
  have hI : Ssz.Contract.ChildLevel.idx m' (clArgs a lv w x i s) = q := hx.2
  have fc : (clArgs a lv w x i s).ctx = ctxOf a := rfl
  have fl : (clArgs a lv w x i s).level = lv := rfl
  have fi : (clArgs a lv w x i s).index = x := rfl
  have fch : (clArgs a lv w x i s).child = w + 8 := rfl
  have fd : (clArgs a lv w x i s).desc = a.type := rfl
  have fn : (clArgs a lv w x i s).node = i := rfl
  have fs : (clArgs a lv w x i s).slot = s := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Ssz.Contract.ChildLevel.entry
    rw [hD, hL, hI, fc, fl, fi, fch, fd, fn, fs]
    refine ⟨F.context, levelOf_frame hA st.level, ?_, ?_, x8, xFits, hmode, hq, ?_, ?_, ?_, ?_, sC, sL, vC, vL⟩
    · have := st.wEq; have := st.w8; unfold levelSize at *; omega
    · show lv + levelSize ≤ 2 ^ 64
      omega
    · have := st.w8; omega
    · show w + 8 + levelSize ≤ 2 ^ 64
      omega
    · have := st.wEq; unfold Apart levelSize at *; omega
    · exact apart_mono2 (by unfold scrLevel at hcR; omega) hcR.2 (Nat.le_refl x) (Nat.le_refl _) (apart_comm xScratch)
  · intro st' m'' hr
    unfold Ssz.Contract.ChildLevel.result at hr
    rw [hD, hL, hI, fch, fl, childLevel_frame hA st.level hmode hq, childGap_same F.same] at hr
    exact hr
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · rw [fc, fd] at hp
      rcases shared_in he hs big p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · rw [fl] at hp
      exact Or.inr (Or.inl (Or.inr (within_mono (by omega) hlv.2 hp)))
    · rw [fi] at hp; exact Or.inr (Or.inr (Or.inl hp))
    · rw [hD, fn, fs, hA.slotSame.span] at hp
      have hv := st.sub
      exact Or.inl (Or.inr (Or.inl (hv p hp)))
  · intro p hp
    rcases hp with hp | hp
    · rw [fch] at hp; exact Or.inr (within_mono (by omega) hcR.2 hp)
    · have hp' : Within (lv + 64) 16 p := hp
      exact Or.inr (within_mono (by omega) (by unfold levelSize at hlv; omega) hp')

/-- The level state of the child level: after the call wrote the child `Level` at `w + 8`
and the function wrote the child work's size `workSize w − 104` at `w + 104`. -/
theorem nextState {m'' : Memory} {lv w i q : Nat} {s : SlotRef} (he : Ssz.Contract.BuildProof.entry m a)
    (st : LevelState m m' a lv w i s) (hmode : (levelAt m' lv).mode ≠ modePacked) (hq : q < (levelAt m' lv).count)
    (hchild : HoldsLevel m'' (w + 8) (childLevel (descriptorAt m a.type) m (levelAt m' lv) q).1)
    (hwork : HoldsU64 m'' (w + 104) (workSize m' w - 104)) :
    LevelState m m'' a (w + 8) (w + 104) (ChildSlot.childSlot (descriptorAt m a.type) m (levelAt m' lv) q).1
      (ChildSlot.childSlot (descriptorAt m a.type) m (levelAt m' lv) q).2 := by
  have hwc := work_child he st hmode hq
  obtain ⟨hcl, hcv, hcs⟩ := ChildMain.child_slot m a.type i s _ q he.1.1 st.level hmode hq
  have hws : workSize m'' (w + 104) = workSize m' w - 104 := hwork.2
  have hsub := st.sub
  have hlt := Measure.child_levels_lt m a.type i s _ q he.1.1 st.level hmode hq
  have hlv := st.lev
  unfold Measure.levelsOf at hlt
  generalize ChildSlot.childSlot (descriptorAt m a.type) m (levelAt m' lv) q = c at hwc hcl hcv hcs hlt ⊢
  refine ⟨?_, by unfold levelSize; omega, ?_, ?_, ?_, ?_, fun p hp => hsub p (hcs p hp), by omega⟩
  · have := st.wEq; have := st.lvLo; unfold levelSize at *; omega
  · have := st.w8; omega
  · rw [hws]; have := st.wEnd; omega
  · rw [hws]; omega
  · rw [levelAt_of_holds hchild, hcl]; exact ⟨hcv, Or.inl rfl⟩

end

end Ssz.Proofs.Reference.CallSite.BuildProofCall
