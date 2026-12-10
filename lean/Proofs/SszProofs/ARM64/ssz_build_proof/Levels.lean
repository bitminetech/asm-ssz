import SszProofs.ARM64.ssz_build_proof.LevelsS

/-!
`ssz_build_proof`: the level induction. `levels`: from label 31 of a level with `used` turns
taken, a pass reaches what `proofLevels` gives for the other `D − used` bits (`Goal`), in at
most `fuel × levelB` events. `data_goal`: the data part of a level from label 35 (3808): the
tree, or the spine when the depth is 64. Pass 0 is the same run with no node written
(`checkLevels` is `proofLevels` with the nodes dropped, `BuildProofWalk.check_eq`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.L0 Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.Measure
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c flags_z)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The data part of a level from label 35 (3808). -/
theorem data_goal (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P f : Nat}
    (IH : ∀ lv w i s used acc t, At31 e m a P lv w i s used acc t →
      levelsOf (descriptorAt m a.type) i ≤ f →
      Goal e m a P (f * levelB) t acc
        (Ssz.Reference.proofLevels (descriptorAt m a.type) m f (refL m a i s) (index m a) (dN m a - used)))
    {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : State}
    (c : Cr e m a P lv w i s used acc u) (pc : u.pc = e.base + BitVec.ofNat 64 3808)
    (hlev : levelsOf (descriptorAt m a.type) i ≤ f + 1) :
    Goal e m a P (5 + spineB + f * levelB) u acc
      (Ssz.Reference.proofData (descriptorAt m a.type) m (f + 1) (refL m a i s) (index m a) (dN m a - used)) := by
  have dl := dN_lt h0
  have ul := c.usedLe
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  have x20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := c.x20
  obtain ⟨pr, okr⟩ := lv_perm he A c (k := 40) (by omega)
  obtain ⟨u1, s1, c1, r1⟩ := hstep_ldr (ret := ret e) c.ctx pc (by decide) i3808 (by decide) (by decide)
    (by rw [x20, ofNat_add64]; exact pr)
  rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl] at s1 r1
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  have v10 : u1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).depth := by
    rw [r1.val, lv_read, (lv_fields c.st).2.2.1]
  have dlt : (refL m a i s).depth < 2 ^ 64 := by
    rw [← (lv_fields c.st).2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨u2, s2, c2, f2⟩ := hstep_cmpi (ret := ret e) c1 r1.pc (by decide) i3812
  have cr2 := Cr.flag he A cr1 c2 f2
  have p2 : Piece e m a 2 u u2 := (Piece.one s1 (by rw [ofNat_add64]; exact okr _ _)).trans (Piece.one s2 (ok_pev A))
  have m2 : u2.mem = u.mem := by rw [f2.mem, r1.mem]
  rw [Ssz.Reference.proofData]
  by_cases hdep : (refL m a i s).depth = Ssz.Layout.depthSpine
  · rw [if_pos hdep]
    obtain ⟨u3, s3, c3, j3⟩ := hstep_bcond_taken (ret := ret e) (d := 4124) c2 f2.pc (by decide) i3816 (by decide)
      (by rw [f2.pstate, v10, show ((0x040#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 64 from rfl,
        eq_iff _ _ dlt (by decide)]; exact decide_eq_true hdep)
    have cr3 := Cr.jump he A cr2 c3 j3
    obtain ⟨u4, p4, cr4, pc4, m4, g4⟩ := fstore he A big cr3 (k := 192) (by decide) i4124 rfl j3.pc (by omega)
      (by omega) (by omega)
    obtain ⟨u5, p5, cr5, pc5, m5, g5⟩ := fstore he A big cr4 (k := 200) (by decide) i4128 rfl pc4 (by omega)
      (by omega) (by omega)
    rw [xzr0] at m4 m5
    have p5' : Piece e m a 5 u u5 := (((p2.trans (Piece.one s3 (ok_pev A))).trans p4).trans p5)
    have hin : SpIn e m a P lv w i s used acc 0 0 0 u5 := by
      refine ⟨cr5, pc5, ?_, ?_, hdep, by omega, by omega, Or.inl ⟨rfl, 0, by omega, rfl, by simp [Ssz.Reference.spineLo]⟩⟩
      · rw [m5, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m4, read64_write64_same]
      · rw [m5, read64_write64_same]
    have sg := spine_goal he A big b8 h0 IH (dN m a - used) hin rfl hlev
    have hn : dN m a - used ≤ 64 := by omega
    have hm := Nat.mul_le_mul_right spIter hn
    exact (Goal.pre p5' sg).mono (by unfold spineB; omega)
  · rw [if_neg hdep]
    obtain ⟨u3, s3, c3, j3⟩ := hstep_bcond_next (ret := ret e) c2 f2.pc (by decide) i3816
      (by rw [f2.pstate, v10, show ((0x040#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 64 from rfl,
        eq_iff _ _ dlt (by decide)]; exact decide_eq_false hdep)
    have cr3 := Cr.jump he A cr2 c3 j3
    obtain ⟨u4, p4, cr4, pc4, m4, g4⟩ := fstore he A big cr3 (k := 184) (by decide) i3820 rfl j3.pc (by omega)
      (by omega) (by omega)
    obtain ⟨u5, p5, cr5, pc5, m5, g5⟩ := fstore he A big cr4 (k := 192) (by decide) i3824 rfl pc4 (by omega)
      (by omega) (by omega)
    rw [j3.regs, f2.regs, v10] at m4
    rw [xzr0] at m5
    have p5' : Piece e m a 5 u u5 := (((p2.trans (Piece.one s3 (ok_pev A))).trans p4).trans p5)
    have tg := tree_goal he A big b8 h0 IH cr5 pc5
      (by rw [m5, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m4, read64_write64_same])
      (by rw [m5, read64_write64_same]) (Or.inl ⟨rfl, rfl⟩) hlev
    exact (Goal.pre p5' tg).mono (by unfold spineB; omega)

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
    have tb : 20 + spineB + f * levelB ≤ (f + 1) * levelB := by
      rw [Nat.add_mul, Nat.one_mul]; unfold levelB; omega
    have sB : 30 + subB + progB ≤ levelB := by unfold levelB; omega
    have aB : 15 + afS + spineB ≤ levelB := by unfold levelB; omega
    rw [Ssz.Reference.proofLevels]
    rcases seg31 he A h0 h with ⟨hu, g, p, c, pc⟩ | ⟨hlt, hm, g, p, c, pc⟩ | ⟨hlt, hm, g, p, c, pc, x9, x10⟩
    · rw [if_pos (by omega)]
      rw [hu] at c
      exact (Goal.ok (nodes := []) p (by rw [List.append_nil]; exact c) pc).mono (by
        have : 2 ≤ levelB := by unfold levelB; omega
        rw [Nat.add_mul, Nat.one_mul]; omega)
    · rw [if_neg (by omega), if_neg (fun h => h (by rw [hm]; rfl))]
      exact ((data_goal he A big b8 h0 IH c pc hlev).pre p).mono (by omega)
    · rw [if_neg (by omega), if_pos (show (refL m a i s).mixin ≠ mixinNone from hm)]
      obtain ⟨g1, p1, mx, hb⟩ := mix_head he A h0 c pc x9 hlt x10
      rcases hb with ⟨hbit, pc1⟩ | ⟨hbit, pc1⟩
      · rw [if_pos hbit]
        rcases mix_right he A big b8 h0 mx pc1 with ⟨ht, g2, p2, c2, pc2⟩ | ⟨ht, g2, p2, c2, pc2⟩
        · rw [if_pos (by omega)]
          exact (Goal.err (p.trans (p1.trans p2)) c2 (Or.inl ⟨rfl, pc2⟩)).mono (by
            rw [Nat.add_mul, Nat.one_mul]; omega)
        · rw [if_neg (by omega)]
          rw [show used + 1 = dN m a by omega] at c2
          exact (Goal.ok (p.trans (p1.trans p2)) c2 pc2).mono (by
            rw [Nat.add_mul, Nat.one_mul]; omega)
      · rw [if_neg (by omega)]
        have hmx : (refL m a i s).mixin = 1 ∨ (refL m a i s).mixin = 2 := by
          have : (refL m a i s).mixin ≤ 2 := (Ssz.Proofs.Reference.LevelWalk.valueLevel_mixin (descriptorAt m a.type) m i s).1
          omega
        obtain ⟨g2, p2, c2, pc2⟩ := mix_leftN he A big mx hmx pc1
        have dg := data_goal he A big b8 h0 IH c2 pc2 hlev
        rw [show dN m a - used - 1 = dN m a - (used + 1) by omega]
        exact ((Goal.mapL (xs := [Ssz.Reference.walkMixinWord (descriptorAt m a.type) (refL m a i s)]) dg).pre
          (p.trans (p1.trans p2))).mono (by
            rw [Nat.add_mul, Nat.one_mul]; unfold levelB; omega)

end

end Ssz.ARM64.ssz_build_proof
