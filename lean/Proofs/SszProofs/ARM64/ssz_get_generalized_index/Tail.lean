import SszProofs.ARM64.ssz_get_generalized_index.Lands

/-!
The blocks `50:` to `53:` of `ssz_get_generalized_index` on the machine:
`tail_lands`.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {C : Ctx} {r : BitVec 5 → BitVec 64} {p : PState} {s : State}

theorem blk50 (h : St C 7044 r p s) (L : Linked C.base C.sha C.mem) {x5 : BitVec 64} (h5 : r 5#5 = x5) :
    ∃ t p', Seg C.base C.sha C.ret s t (evs C (t50 x5).1) ∧
      St C (if (t50 x5).2 then 7068 else 7076) r p' t := by
  unfold t50
  obtain ⟨t1, g1, h1⟩ := step_cmpImm h L c7044 (by decide)
  by_cases e8 : x5 = 8#64
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 7068) h1 L c7048 (by rw [cond_eq, h5, e8]; decide) (by decide)
    simp only [e8, ite_true]
    exact ⟨t2, _, g1.trans g2, h2⟩
  obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c7048 (by rw [cond_eq, h5]; simpa using e8)
  obtain ⟨t3, g3, h3⟩ := step_cmpImm h2 L c7052 (by decide)
  by_cases e4 : x5 = 4#64
  · obtain ⟨t4, g4, h4⟩ := step_bcond_yes (o' := 7068) h3 L c7056 (by rw [cond_eq, h5, e4]; decide) (by decide)
    simp only [e8, e4, ite_true, ite_false]
    exact ⟨t4, _, g1.trans (g2.trans (g3.trans g4)), h4⟩
  obtain ⟨t4, g4, h4⟩ := step_bcond_no h3 L c7056 (by rw [cond_eq, h5]; simpa using e4)
  obtain ⟨t5, g5, h5'⟩ := step_cmpImm h4 L c7060 (by decide)
  by_cases e6 : x5 = 6#64
  · obtain ⟨t6, g6, h6⟩ := step_bcond_no h5' L c7064 (by rw [cond_ne, h5, e6]; decide)
    simp only [e8, e4, e6, ite_true, ite_false, decide_true]
    exact ⟨t6, _, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6)))), h6⟩
  obtain ⟨t6, g6, h6⟩ := step_bcond_yes (o' := 7076) h5' L c7064 (by rw [cond_ne, h5]; simpa using e6) (by decide)
  simp only [e8, e4, e6, ite_false, decide_false]
  exact ⟨t6, _, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6)))), h6⟩

theorem blk51 (h : St C 7068 r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (Ps [7068, 7072])) ∧ St C 7076 r' p' t ∧
      Keeps [1, 15] r r' ∧ r' 1#5 = r 1#5 ||| shift64 (r 15#5) .LSR 63 ∧ r' 15#5 = r 15#5 <<< 1 := by
  obtain ⟨t1, g1, h1⟩ := step_orr h L c7068 (by decide) (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_ubfm h1 L c7072 (by decide) (by decide)
  refine ⟨t2, _, _, g1.trans g2, h2, ((Keeps.refl _ r).upd 1#5 (by decide) _).upd 15#5 (by decide) _, ?_, ?_⟩
  · rv
  · rv; rw [ubfm_lsl1]

theorem blk52 (h : St C 7076 r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (t52 (r 6#5) (r 8#5) (r 1#5) (r 15#5)).1) ∧
      St C 7112 r' p' t ∧ Keeps [1, 7, 15, 17] r r' ∧
      r' 1#5 = (t52 (r 6#5) (r 8#5) (r 1#5) (r 15#5)).2.1 ∧ r' 15#5 = (t52 (r 6#5) (r 8#5) (r 1#5) (r 15#5)).2.2 := by
  unfold t52
  by_cases e : r 6#5 = 0#64
  · obtain ⟨t1, g1, h1⟩ := step_cbz_yes (o' := 7112) h L c7076 (by decide) (by simp [e]) (by decide)
    simp only [e, ite_true]
    exact ⟨t1, r, _, g1, h1, Keeps.refl _ r, rfl, rfl⟩
  obtain ⟨t1, g1, h1⟩ := step_cbz_no h L c7076 (by decide) (by simp [e])
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c7080 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_subReg h2 L c7084 (by decide) (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_lsrv h3 L c7088 (by decide) (by decide) (by decide)
  obtain ⟨t5, g5, h5⟩ := step_cmpImm h4 L c7092 (by decide)
  obtain ⟨t6, g6, h6⟩ := step_cset h5 L c7096 (by decide)
  obtain ⟨t7, g7, h7⟩ := step_orr h6 L c7100 (by decide) (by decide) (by decide)
  obtain ⟨t8, g8, h8⟩ := step_lslv h7 L c7104 (by decide) (by decide) (by decide)
  obtain ⟨t9, g9, h9⟩ := step_orr h8 L c7108 (by decide) (by decide) (by decide)
  simp only [e, ite_false]
  refine ⟨t9, _, _, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans g9))))))),
    h9, ?_, ?_, ?_⟩
  · exact (((((((Keeps.refl _ r).upd 7#5 (by decide) _).upd 7#5 (by decide) _).upd 17#5 (by decide) _).upd 17#5
      (by decide) _).upd 1#5 (by decide) _).upd 15#5 (by decide) _).upd 15#5 (by decide) _
  · rv
    rw [awc_sub_fst, imm16_ext 64 (by decide), cond_eq, imm_ext 0 (by decide), shift64_lsl0]
    by_cases z : shift64 (r 15#5) .LSR (64#64 - r 6#5).toNat = 0#64
    · simp [z]
    · simp [z]
  · rv
    rw [shift64_lsl0]

theorem blk53 (h : St C 7112 r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (Ps [7112, 7116, 7120])) ∧ St C 6760 r' p' t ∧
      Keeps [11, 14] r r' ∧ r' 11#5 = r 16#5 ∧ r' 14#5 = r 14#5 + 1#64 := by
  obtain ⟨t1, g1, h1⟩ := step_mov h L c7112 (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_addImm h1 L c7116 (by decide) (by decide)
  obtain ⟨t3, g3, h3⟩ := step_b (o' := 6760) h2 L c7120 (by decide)
  refine ⟨t3, _, _, g1.trans (g2.trans g3), h3, ((Keeps.refl _ r).upd 11#5 (by decide) _).upd 14#5 (by decide) _,
    ?_, ?_⟩
  · rv
  · rv; rw [imm_ext 1 (by decide)]

theorem blk51x {b : Bool} (h : St C (if b then 7068 else 7076) r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (t51 b (r 1#5) (r 15#5)).1) ∧ St C 7076 r' p' t ∧
      Keeps [1, 15] r r' ∧ r' 1#5 = (t51 b (r 1#5) (r 15#5)).2.1 ∧ r' 15#5 = (t51 b (r 1#5) (r 15#5)).2.2 := by
  cases b
  · exact ⟨s, r, p, Seg.nil s, h, Keeps.refl _ r, rfl, rfl⟩
  · obtain ⟨t, r', p', g, h', k, e1, e15⟩ := blk51 h L
    exact ⟨t, r', p', g, h', k, e1, e15⟩

theorem tail_lands (h : St C 7044 r p s) (L : Linked C.base C.sha C.mem) {l : Lp} (hl : Live r l) :
    Lands C r s (tail (r 5#5) (r 6#5) (r 8#5) (r 16#5) l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t1, p1, g1, h1⟩ := blk50 h L rfl
  obtain ⟨t2, r2, p2, g2, h2, k2, e21, e215⟩ := blk51x h1 L
  obtain ⟨t3, r3, p3, g3, h3, k3, e31, e315⟩ := blk52 h2 L
  obtain ⟨t4, r4, p4, g4, h4, k4, e411, e414⟩ := blk53 h3 L
  have k : Keep r r4 := ((k2.mono (by decide)).trans (k3.mono (by decide))).trans (k4.mono (by decide))
  refine ⟨t4, r4, p4, ?_, k, h4, ?_⟩
  · simp only [tail, evs_append, List.append_assoc]
    rw [k2.read 6#5 (by decide), k2.read 8#5 (by decide), e21, e215] at g3
    rw [l1, l15] at g2 g3
    exact g1.trans (g2.trans (g3.trans g4))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [tail]
      rw [k4.read 1#5 (by decide), e31, k2.read 6#5 (by decide), k2.read 8#5 (by decide), e21, e215, l1, l15]
    · simp only [tail]
      rw [k4.read 3#5 (by decide), k3.read 3#5 (by decide), k2.read 3#5 (by decide), l3]
    · simp only [tail]
      rw [e411, k3.read 16#5 (by decide), k2.read 16#5 (by decide)]
    · simp only [tail]
      rw [e414, k3.read 14#5 (by decide), k2.read 14#5 (by decide), l14]
    · simp only [tail]
      rw [k4.read 15#5 (by decide), e315, k2.read 6#5 (by decide), k2.read 8#5 (by decide), e21, e215, l1, l15]

end Ssz.ARM64.ssz_get_generalized_index


