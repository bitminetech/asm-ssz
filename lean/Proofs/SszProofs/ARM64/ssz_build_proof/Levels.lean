import SszProofs.ARM64.ssz_build_proof.Goal

/-!
`ssz_build_proof`: the level induction. `levels`: from label 31 of a level with `used` turns
taken, a pass reaches what `proofLevels` gives for the other `D − used` bits (`Goal`), in at
most `fuel × levelB` events. `tree_goal`: the tree part of a level (`treePart`) from label 35.
Pass 0 is the same run with no node written (`checkLevels` is `proofLevels` with the nodes
dropped, `BuildProofWalk.check_eq`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.L0 Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The events of the tree part of a level outside the child level. -/
def treeB : Nat := 6 + (64 * (32 + subB) + 7) + 16 + (1 + clB) + 7

/-- The events of one level. -/
def levelB : Nat := 20 + subB + treeB

theorem cslot_walk {D : Descriptor} {m : Bytes} {W L : Level} {k : Nat} (h : WalkOf m W L) :
    Ssz.Proofs.Reference.ChildSlot.childSlot D m L k = Ssz.Proofs.Reference.ChildSlot.childSlot D m W k := by
  rcases h with rfl | ⟨_, _, _, rfl⟩
  · rfl
  · unfold Ssz.Proofs.Reference.ChildSlot.childSlot; rfl

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The child level of the reference is the `valueLevel` of the child slot. -/
theorem child_eq (he : entry m a) {i : Nat} {s : SlotRef} {L : Level} {q : Nat}
    (hL : LevelOf (descriptorAt m a.type) m i s L) (hmode : L.mode ≠ modePacked) (hq : q < L.count) :
    (Ssz.Reference.childLevelWalk (descriptorAt m a.type) m (refL m a i s) q).1 =
      refL m a (cSlot m a L q).1 (cSlot m a L q).2 := by
  have hk := Ssz.Proofs.Reference.ValueLevelWalk.kind_ne_zero m a.type he.1.1
  rw [Ssz.Proofs.Reference.ValueLevelWalk.childLevelWalk_eq _ hk]
  obtain ⟨hm0, hc0, _⟩ := Ssz.Proofs.Reference.SubtreeContract.walkOf_same _ _ _ hL.2
  have hLr : LevelOf (descriptorAt m a.type) m i s (refL m a i s) := ⟨hL.1, Or.inl rfl⟩
  rw [(Ssz.Proofs.Reference.ChildMain.child_slot m a.type i s (refL m a i s) q he.1.1 hLr
    (by rw [← hm0]; exact hmode) (by rw [← hc0]; exact hq)).1, ← cslot_walk hL.2]

/-- The tree part of a level from label 35. -/
theorem tree_goal (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P f : Nat}
    (IH : ∀ lv w i s used acc t, At31 e m a P lv w i s used acc t →
      levelsOf (descriptorAt m a.type) i ≤ f →
      Goal e m a P (f * levelB) t acc
        (Ssz.Reference.proofLevels (descriptorAt m a.type) m f (refL m a i s) (index m a) (dN m a - used)))
    {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : State}
    (c : Cr e m a P lv w i s used acc u) (pc : u.pc = e.base + BitVec.ofNat 64 2880)
    (hlev : levelsOf (descriptorAt m a.type) i ≤ f + 1) :
    Goal e m a P (treeB + f * levelB) u acc
      (Ssz.Proofs.Reference.BuildProofWalk.treePart (descriptorAt m a.type) m (f + 1) (refL m a i s) (index m a)
        (dN m a - used)) := by
  have dD := refL_depth m a i s
  obtain ⟨g1, p1, h36⟩ := tree35 he A big h0 c pc
  obtain ⟨step', q', accT', g2, p2, h38⟩ := tree_loop he A big b8 h0 _ 0 0 [] g1 rfl h36
  have p2' : Piece e m a (64 * (32 + subB) + 7) g1 g2 := p2.mono (by
    have := Nat.mul_le_mul_right (32 + subB) (show (refL m a i s).depth - 0 ≤ 64 by omega)
    omega)
  have hL := h38.loop
  unfold Ssz.Proofs.Reference.BuildProofWalk.treePart
  dsimp only
  rw [hL]
  dsimp only
  have tb : 6 + (64 * (32 + subB) + 7) + 16 + (1 + clB) + 7 = treeB := rfl
  rcases seg38 he A big h0 h38 with ⟨hTD, hus, g3, p3, c3, pc3⟩ | ⟨hTD, hm, g3, p3, c3, pc3⟩ |
    ⟨hTD, hm, hc, g3, p3, c3, pc3⟩ | ⟨hTD, hst, t0, g3, p3, hC⟩
  · rw [if_pos hTD]
    rw [hus] at c3
    exact (Goal.ok (p1.trans (p2'.trans p3)) c3 pc3).mono (by rw [← tb]; omega)
  · rw [if_neg (by omega)]
    rw [if_pos hm]
    exact (Goal.err (p1.trans (p2'.trans p3)) c3 (Or.inr (Or.inl ⟨rfl, pc3⟩))).mono (by rw [← tb]; omega)
  · rw [if_neg (by omega)]
    rw [if_neg hm, if_pos hc]
    exact (Goal.err (p1.trans (p2'.trans p3)) c3 (Or.inr (Or.inr ⟨rfl, pc3⟩))).mono (by rw [← tb]; omega)
  · rw [if_neg (by omega)]
    rw [if_neg hC.hmode, if_neg (by have := hC.hq; omega)]
    obtain ⟨g4, p4, cg4, pc4, gregs, hchild, unch⟩ := call_child he A big hC
    obtain ⟨g5, p5, h31⟩ := child_next he A big hC cg4 pc4 gregs hchild unch
    have hmb : (fun p => g3.mem.read8 p) = (fun p => t0.mem.read8 p) := by rw [hC.mem]
    have hLv : LevelOf (descriptorAt m a.type) m i s (levelAt (fun p => g3.mem.read8 p) lv) := by
      rw [hmb]; exact hC.cr.st.level
    have lf := lv_fields hC.cr.st
    rw [← hmb] at lf
    have hmode : (levelAt (fun p => g3.mem.read8 p) lv).mode ≠ modePacked := by
      show u64At _ lv ≠ _; rw [lf.1]; exact hC.hmode
    have hq : q' < (levelAt (fun p => g3.mem.read8 p) lv).count := by
      show q' < u64At _ (lv + 8); rw [lf.2.1]; exact hC.hq
    have hlt := Measure.child_levels_lt m a.type i s _ q' he.1.1 hLv hmode hq
    have ih := IH _ _ _ _ _ _ g5 h31 (by unfold cSlot; omega)
    rw [child_eq he hLv hmode hq, show dN m a - used - (refL m a i s).depth = dN m a - (used + step') by
      have := h38.hT; omega]
    exact ((Goal.mapL ih).pre (p1.trans (p2'.trans (p3.trans (p4.trans p5))))).mono (by
      have := tb; generalize clB = c1 at *; generalize subB = s1 at *; omega)

/-- The level induction. -/
theorem levels (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P : Nat} :
    ∀ f lv w i s used acc t, At31 e m a P lv w i s used acc t →
      levelsOf (descriptorAt m a.type) i ≤ f →
      Goal e m a P (f * levelB) t acc
        (Ssz.Reference.proofLevels (descriptorAt m a.type) m f (refL m a i s) (index m a) (dN m a - used))
  | 0, lv, w, i, s, used, acc, t, h, hlev => by
    have := Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_pos he.1.1 h.cr.st.level
    omega
  | f + 1, lv, w, i, s, used, acc, t, h, hlev => by
    have IH := levels (P := P) he A big b8 h0 f
    have tb : treeB + f * levelB + (20 + subB) ≤ (f + 1) * levelB := by
      rw [Nat.add_mul, Nat.one_mul]; unfold levelB; omega
    have tB : 37 ≤ treeB := by unfold treeB; omega
    rw [Ssz.Proofs.Reference.BuildProofWalk.proofLevels_unfold]
    rcases seg31 he A h0 h with ⟨hu, g, p, c, pc⟩ | ⟨hlt, hm, g, p, c, pc⟩ | ⟨hlt, hm, g, p, c, pc, x9⟩
    · rw [if_pos (by omega)]
      rw [hu] at c
      exact (Goal.ok p (by rw [List.append_nil]; exact c) pc).mono (by omega)
    · rw [if_neg (by omega), if_neg (by simpa using hm)]
      exact ((tree_goal he A big b8 h0 IH c pc hlev).pre p).mono (by omega)
    · rw [if_neg (by omega), if_pos hm]
      obtain ⟨g1, p1, mx, hb⟩ := mix_head he A h0 c pc x9 hlt
      rcases hb with ⟨hbit, pc1⟩ | ⟨hbit, pc1⟩
      · rw [if_pos hbit]
        rcases mix_right he A big b8 h0 mx pc1 with ⟨ht, g2, p2, c2, pc2⟩ | ⟨ht, g2, p2, c2, pc2⟩
        · rw [if_pos (by omega)]
          exact (Goal.err (p.trans (p1.trans p2)) c2 (Or.inl ⟨rfl, pc2⟩)).mono (by omega)
        · rw [if_neg (by omega)]
          rw [show used + 1 = dN m a by omega] at c2
          exact (Goal.ok (p.trans (p1.trans p2)) c2 pc2).mono (by omega)
      · rw [if_neg (by omega)]
        obtain ⟨g2, p2, c2, pc2⟩ := mix_left he A big mx pc1
        have tg := tree_goal he A big b8 h0 IH c2 pc2 hlev
        rw [show dN m a - used - 1 = dN m a - (used + 1) by omega]
        exact ((Goal.mapL (xs := [EthLib.Serialization.Ssz.lengthWord (refL m a i s).length]) tg).pre
          (p.trans (p1.trans p2))).mono (by omega)

end

end Ssz.ARM64.ssz_build_proof
