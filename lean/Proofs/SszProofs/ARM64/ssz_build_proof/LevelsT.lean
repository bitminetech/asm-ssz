import SszProofs.ARM64.ssz_build_proof.Goal
import SszProofs.ARM64.ssz_build_proof.MixL2

/-!
`ssz_build_proof`: the tree part of a level. `tree_goal`: from label 34 (3828) with the tree
depth `TD` at SP + 184 and its first leaf `base` at SP + 192, a pass reaches what `proofTree`
gives (`Goal`), given the induction hypothesis for the child levels. Also the bounds `treeB`,
`spineB` and `levelB`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.L0 Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000


/-- The events of the tree part of a level outside the child level. -/
def treeB : Nat := 4 + (64 * (35 + subB) + 7) + 19 + (1 + clB) + 1 + 7

/-- The events of one turn of the spine loop outside the tree. -/
def spIter : Nat := 40 + subB + progB

/-- The events of the data part of a level on a spine. -/
def spineB : Nat := 70 + 64 * spIter + treeB

/-- The events of one level outside its child. -/
def levelB : Nat := 200 + afS + subB + progB + spineB

theorem cslot_walk {D : Descriptor} {m : Bytes} {W L : Level} {k : Nat} (h : WalkOf m W L) :
    Ssz.Proofs.Reference.ChildSlot.childSlot D m L k = Ssz.Proofs.Reference.ChildSlot.childSlot D m W k := by
  rcases h with rfl | ⟨_, _, _, rfl⟩
  · rfl
  · unfold Ssz.Proofs.Reference.ChildSlot.childSlot; rfl

theorem gap_walk {D : Descriptor} {m : Bytes} {W L : Level} (h : WalkOf m W L) (k : Nat) :
    Ssz.Reference.childGap D L k = Ssz.Reference.childGap D W k := by
  obtain ⟨hm, _, ha, _⟩ := Ssz.Proofs.Reference.SubtreeContract.walkOf_same m W L h
  unfold Ssz.Reference.childGap; rw [hm, ha]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The child level of the reference is the `valueLevel` of the child slot. -/
theorem child_eq (he : entry m a) {i : Nat} {s : SlotRef} {L : Level} {q : Nat}
    (hL : LevelOf (descriptorAt m a.type) m i s L) (hmode : L.mode ≠ modePacked) (hq : q < L.count)
    (hgap : Ssz.Reference.childGap (descriptorAt m a.type) (refL m a i s) q = false) :
    (Ssz.Reference.childLevelWalk (descriptorAt m a.type) m (refL m a i s) q).1 =
      refL m a (cSlot m a L q).1 (cSlot m a L q).2 := by
  have hk := Ssz.Proofs.Reference.ValueLevelWalk.kind_ne_zero m a.type he.1.1
  rw [Ssz.Proofs.Reference.ValueLevelWalk.childLevelWalk_eq _ hk (Ssz.Proofs.Reference.ValueLevelWalk.spineOk m a.type he.1.1)]
  obtain ⟨hm0, hc0, _⟩ := Ssz.Proofs.Reference.SubtreeContract.walkOf_same _ _ _ hL.2
  have hLr : LevelOf (descriptorAt m a.type) m i s (refL m a i s) := ⟨hL.1, Or.inl rfl⟩
  rw [(Ssz.Proofs.Reference.ChildPositions.child_slot_any m a.type i s (refL m a i s) q he.1.1 hLr
    (by rw [← hm0]; exact hmode) (by rw [← hc0]; exact hq) hgap).1, ← cslot_walk hL.2]

/-- The tree part of a level from label 34. -/
theorem tree_goal (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P f : Nat}
    (IH : ∀ lv w i s used acc t, At31 e m a P lv w i s used acc t →
      levelsOf (descriptorAt m a.type) i ≤ f →
      Goal e m a P (f * levelB) t acc
        (Ssz.Reference.proofLevels (descriptorAt m a.type) m f (refL m a i s) (index m a) (dN m a - used)))
    {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : State} {TD base : Nat}
    (c : Cr e m a P lv w i s used acc u) (pc : u.pc = e.base + BitVec.ofNat 64 3828)
    (wD : u.mem.read64 (S0 e.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 TD)
    (wF : u.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 base)
    (hb : TreeBase (refL m a i s).depth TD base)
    (hlev : levelsOf (descriptorAt m a.type) i ≤ f + 1) :
    Goal e m a P (treeB + f * levelB) u acc
      (Ssz.Reference.proofTree (descriptorAt m a.type) m (f + 1) (refL m a i s) (index m a)
        (dN m a - used) base TD) := by
  have dD := refL_depth m a i s
  obtain ⟨g1, p1, h36⟩ := tree35 he A big h0 c pc wD wF hb
  obtain ⟨step', q', accT', g2, p2, h38⟩ := tree_loop he A big b8 h0 _ 0 0 [] g1 rfl h36
  have hTD := hb.le64 dD
  have p2' : Piece e m a (64 * (35 + subB) + 7) g1 g2 := p2.mono (by
    have := Nat.mul_le_mul_right (35 + subB) (show TD - 0 ≤ 64 by omega)
    omega)
  have hL := h38.loop
  rw [Ssz.Reference.proofTree]
  try dsimp only
  rw [hL]
  try dsimp only
  have tb : 4 + (64 * (35 + subB) + 7) + 19 + (1 + clB) + 1 + 7 = treeB := rfl
  rcases seg38 he A big h0 h38 with ⟨hTD', hus, g3, p3, c3, pc3⟩ | ⟨hTD', hm, g3, p3, c3, pc3⟩ |
    ⟨hTD', hm, hc, g3, p3, c3, pc3⟩ | ⟨hTD', hst, t0, g3, p3, hC⟩
  · rw [if_pos hTD']
    rw [hus] at c3
    exact (Goal.ok (p1.trans (p2'.trans p3)) c3 pc3).mono (by rw [← tb]; omega)
  · rw [if_neg (by omega)]
    rw [if_pos hm]
    exact (Goal.err (p1.trans (p2'.trans p3)) c3 (Or.inr (Or.inl ⟨rfl, pc3⟩))).mono (by rw [← tb]; omega)
  · rw [if_neg (by omega)]
    rw [if_neg hm, if_pos hc]
    exact (Goal.err (p1.trans (p2'.trans p3)) c3 (Or.inr (Or.inr (Or.inl ⟨rfl, pc3⟩)))).mono (by rw [← tb]; omega)
  · rw [if_neg (by omega)]
    rw [if_neg hC.hmode, if_neg (by have := hC.hq; omega)]
    obtain ⟨g4, p4, cg4, pc4, gregs, hgT, hgF, unch⟩ := call_child he A big hC
    have hmb : (fun p => g3.mem.read8 p) = (fun p => t0.mem.read8 p) := by rw [hC.mem]
    have hLv : LevelOf (descriptorAt m a.type) m i s (levelAt (fun p => g3.mem.read8 p) lv) := by
      rw [hmb]; exact hC.cr.st.level
    have lf := lv_fields hC.cr.st
    rw [← hmb] at lf
    have hmode : (levelAt (fun p => g3.mem.read8 p) lv).mode ≠ modePacked := by
      show u64At _ lv ≠ _; rw [lf.1]; exact hC.hmode
    have hq : base + q' < (levelAt (fun p => g3.mem.read8 p) lv).count := by
      show base + q' < u64At _ (lv + 8); rw [lf.2.1]; exact hC.hq
    have hgapEq : Ssz.Reference.childGap (descriptorAt m a.type) (refL m a i s) (base + q') =
        Ssz.Reference.childGap (descriptorAt m a.type) (levelAt (fun p => g3.mem.read8 p) lv) (base + q') :=
      (gap_walk hLv.2 _).symm
    by_cases hg : Ssz.Reference.childGap (descriptorAt m a.type) (refL m a i s) (base + q') = true
    · rw [if_pos hg]
      have x0 := hgT (by rw [← hgapEq]; exact hg)
      obtain ⟨g5, p5, cg5, pc5, x05⟩ := child_gap_exit A cg4 pc4 x0
      exact (Goal.err (((p1.trans (p2'.trans p3)).trans p4).trans p5) cg5 (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, pc5, x05⟩))))).mono (by have := tb; generalize clB = c1 at *; generalize subB = s1 at *; omega)
    · rw [if_neg hg]
      have hgf : Ssz.Reference.childGap (descriptorAt m a.type) (refL m a i s) (base + q') = false := by
        simpa using hg
      have hgf' : Ssz.Reference.childGap (descriptorAt m a.type)
          (levelAt (fun p => g3.mem.read8 p) lv) (base + q') = false := by rw [← hgapEq]; exact hgf
      obtain ⟨x0, hchild⟩ := hgF hgf'
      obtain ⟨g4', p4', cg4', pc4', m4', r4'⟩ := child_nz A cg4 pc4 x0
      have gregs' : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g4'.readReg64 (.gpr j) = g3.readReg64 (.gpr j) :=
        fun j h1 h2 => by rw [r4' j]; exact gregs j h1 h2
      have unch' : ∀ p, ¬(Ssz.Layout.Within (w + 8) 96 p ∨ Ssz.Layout.Within (lv + 64) 16 p) →
          (¬stack e p ∨ (S0 e.state).toNat ≤ p.toNat) → g4'.mem.read8 p = g3.mem.read8 p := fun p h1 h2 => by
        rw [m4']; exact unch p h1 h2
      have hchild' : HoldsLevel (fun p => g4'.mem.read8 p) (w + 8)
          (Ssz.Reference.childLevel (descriptorAt m a.type) m (levelAt (fun p => g3.mem.read8 p) lv) (base + q')).1 := by
        rw [m4']; exact hchild
      obtain ⟨g5, p5, h31⟩ := child_next he A big hC hgf' cg4' pc4' gregs' hchild' unch'
      have lf2 := lv_fields hC.cr.st
      have hlt := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.type i s _ (base + q') he.1.1 hLv hmode hq
        hgf'
      have ih := IH _ _ _ _ _ _ g5 h31 (by unfold cSlot; omega)
      rw [child_eq he hLv hmode hq hgf, show dN m a - used - TD = dN m a - (used + step') by
        have := h38.hT; omega]
      exact ((Goal.mapL ih).pre (p1.trans (p2'.trans (p3.trans (p4.trans (p4'.trans p5)))))).mono (by
        have := tb; generalize clB = c1 at *; generalize subB = s1 at *; omega)

end

end Ssz.ARM64.ssz_build_proof
