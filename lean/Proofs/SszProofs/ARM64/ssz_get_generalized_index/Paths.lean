import SszProofs.ARM64.ssz_get_generalized_index.Spine

/-!
The paths of one loop pass of `ssz_get_generalized_index` on the machine: the
length step, a container field, a byte or bit position, a vector or list
element, and the position step that chooses among them.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {C : Ctx} {r : BitVec 5 → BitVec 64} {p : PState} {s : State}

/-! ## The length step -/

theorem blkLenK (h : St C 2636 r p s) (L : Linked C.base C.sha C.mem) {x5 : BitVec 64} (h5 : r 5#5 = x5) :
    ∃ t p', Seg C.base C.sha C.ret s t (evs C (lenK x5).1) ∧
      St C (if (lenK x5).2 then 2660 else 3328) r p' t := by
  unfold lenK
  obtain ⟨t1, g1, h1⟩ := step_cmpImm h L c2636 (by decide)
  by_cases e4 : x5 = 4#64
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 2660) h1 L c2640 (by rw [cond_eq, h5, e4]; decide) (by decide)
    simp only [e4, ite_true]
    exact ⟨t2, _, g1.trans g2, h2⟩
  obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c2640 (by rw [cond_eq, h5]; simpa using e4)
  obtain ⟨t3, g3, h3⟩ := step_cmpImm h2 L c2644 (by decide)
  by_cases e6 : x5 = 6#64
  · obtain ⟨t4, g4, h4⟩ := step_bcond_yes (o' := 2660) h3 L c2648 (by rw [cond_eq, h5, e6]; decide) (by decide)
    simp only [e4, e6, ite_true, ite_false]
    exact ⟨t4, _, g1.trans (g2.trans (g3.trans g4)), h4⟩
  obtain ⟨t4, g4, h4⟩ := step_bcond_no h3 L c2648 (by rw [cond_eq, h5]; simpa using e6)
  obtain ⟨t5, g5, h5'⟩ := step_cmpImm h4 L c2652 (by decide)
  by_cases e8 : x5 = 8#64
  · obtain ⟨t6, g6, h6⟩ := step_bcond_no h5' L c2656 (by rw [cond_ne, h5, e8]; decide)
    simp only [e4, e6, e8, ite_true, ite_false, decide_true]
    exact ⟨t6, _, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6)))), h6⟩
  obtain ⟨t6, g6, h6⟩ := step_bcond_yes (o' := 3328) h5' L c2656 (by rw [cond_ne, h5]; simpa using e8) (by decide)
  simp only [e4, e6, e8, ite_false, decide_false]
  exact ⟨t6, _, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6)))), h6⟩

theorem lenTail_lands (h : St C 2660 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    (hl : Live r l) (hk : KOk r K) : Lands C r s (lenTail K l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t2, g2, h2⟩ := step_addImm h L c2660 (by decide) (by decide)
  obtain ⟨t3, g3, h3⟩ := step_cmpReg h2 L c2664 (by decide) (by decide)
  have v6 : upd r 6#5 (r 14#5 + (0x001#12 : BitVec 12).zeroExtend 64) 6#5 = l.x14 + 1#64 := by
    rv; rw [l14, imm_ext 1 (by decide)]
  have v13 : upd r 6#5 (r 14#5 + (0x001#12 : BitVec 12).zeroExtend 64) 13#5 = K.x13 := by rv; exact hk.2.2.2
  unfold lenTail
  by_cases last : l.x14 + 1#64 = K.x13
  · obtain ⟨t4, g4, h4⟩ := step_bcond_no h3 L c2668 (by rw [cond_ne, v6, v13, last]; simp)
    obtain ⟨t5, g5, h5'⟩ := step_orr h4 L c2672 (by decide) (by decide) (by decide)
    obtain ⟨t6, g6, h6⟩ := step_ubfm h5' L c2676 (by decide) (by decide)
    obtain ⟨t7, g7, h7⟩ := step_addImm h6 L c2680 (by decide) (by decide)
    obtain ⟨t8, g8, h8⟩ := step_b (o' := 3304) h7 L c2684 (by decide)
    simp only [last, ite_true]
    refine ⟨t8, _, _, ?_, ?_, h8, ?_⟩
    · exact g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8)))))
    · exact (((Keeps.refl _ r).upd 6#5 (by decide) _).upd 1#5 (by decide) _).upd 15#5 (by decide) _ |>.upd 15#5
        (by decide) _
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rv; rw [l1, l15]
      · rv; exact l3
      · rv; exact l11
      · rv; exact l14
      · rv; rw [ubfm_lsl1, l15, imm_ext 1 (by decide)]
  · obtain ⟨t4, g4, h4⟩ := step_bcond_yes (o' := 3336) h3 L c2668
      (by rw [cond_ne, v6, v13]; simpa using last) (by decide)
    simp only [last, ite_false]
    refine Lands.fail ?_ ((Keeps.refl _ r).upd 6#5 (by decide) _) h4
    exact g2.trans (g3.trans g4)

theorem lenPath_lands (h : St C 2636 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp} {x5 : BitVec 64}
    (h5 : r 5#5 = x5) (hl : Live r l) (hk : KOk r K) : Lands C r s (lenPath K x5 l) := by
  obtain ⟨t1, p1, g1, h1⟩ := blkLenK h L h5
  simp only [lenPath]
  cases ek : (lenK x5).2
  · rw [ek] at h1
    simp only [ite_false, Bool.false_eq_true] at h1 ⊢
    exact Lands.fail g1 (Keeps.refl _ r) h1
  rw [ek] at h1
  simp only [ite_true] at h1 ⊢
  exact Lands.pre g1 (Keeps.refl _ r) (lenTail_lands h1 L hl hk)

/-! ## The step `SSZ_STEP_ACTIVE_FIELDS` -/

theorem actPath_lands (h : St C 2696 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (actPath K rd (r 5#5) l).1) : Lands C r s (actPath K rd (r 5#5) l) := by
  have hl' := hl
  have hk' := hk
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t1, g1, h1⟩ := step_cmpImm h L c2696 (by decide)
  unfold actPath at ok ⊢
  by_cases e9 : r 5#5 = 9#64
  · obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c2700 (by rw [cond_ne, e9]; decide)
    simp only [e9, ite_true] at ok ⊢
    have a56 := ok.at 2704 (l.x11 + 56#64) (by split <;> simp [pre, R])
    obtain ⟨t3, g3, h3⟩ := step_ldrOff h2 L c2704 (by decide) (by decide) (by rw [l11]; exact a56.2)
    simp only [l11, ← a56.1] at g3 h3
    obtain ⟨t4, g4, h4⟩ := step_cmnImm h3 L c2708 (by decide)
    rva at h4
    by_cases ch : (rd (l.x11 + 56#64)).toNat = 2 ^ 64 - 1
    · obtain ⟨t5, g5, h5⟩ := step_bcond_no h4 L c2712
        (by rw [imm_ext 1 (by decide), cond_ne_add1]; simpa using ch)
      obtain ⟨t6, g6, h6⟩ := step_b (o' := 2660) h5 L c2716 (by decide)
      simp only [ch, ite_true] at ok ⊢
      obtain ⟨r6, h6, er⟩ := h6.gen
      have hl6 : Live r6 l := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [er]; rv; assumption)
      have hk6 : KOk r6 K := hk'.keep (by rw [er]; exact (Keeps.refl _ r).upd 6#5 (by decide) _)
      have lt := lenTail_lands h6 L hl6 hk6
      exact Lands.pre (e := [P 2696, P 2700, R 2704 (l.x11 + 56#64), P 2708, P 2712, P 2716])
        (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6))))) (by rw [er]; exact (Keeps.refl _ r).upd 6#5 (by decide) _) lt
    · obtain ⟨t5, g5, h5⟩ := step_bcond_yes (o' := 3328) h4 L c2712
        (by rw [imm_ext 1 (by decide), cond_ne_add1]; simpa using ch) (by decide)
      simp only [ch, ite_false]
      exact Lands.fail (g1.trans (g2.trans (g3.trans (g4.trans g5)))) ((Keeps.refl _ r).upd 6#5 (by decide) _) h5
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 3328) h1 L c2700 (by rw [cond_ne]; simpa using e9) (by decide)
    simp only [e9, ite_false]
    exact Lands.fail (g1.trans g2) (Keeps.refl _ r) h2

/-! ## A container field -/

theorem fieldPath_lands (h : St C 2764 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (fieldPath K rd (r 4#5) (r 5#5) (r 6#5) (r 7#5) l).1) :
    Lands C r s (fieldPath K rd (r 4#5) (r 5#5) (r 6#5) (r 7#5) l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨k9, k10, k12, k13⟩ := hk
  obtain ⟨t1, g1, h1⟩ := step_cmpReg h L c2764 (by decide) (by decide)
  unfold fieldPath at ok ⊢
  by_cases out : (r 7#5).toNat ≤ (r 4#5).toNat
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 3344) h1 L c2768 (by rw [cond_cs]; simpa using out) (by decide)
    simp only [out, ite_true]
    exact Lands.fail (g1.trans g2) (Keeps.refl _ r) h2
  simp only [out, ite_false] at ok ⊢
  have a16 := ok.at 2776 (l.x11 + 16#64) (by simp [pre, R])
  have afa := ok.at 2788 (K.x10 + ((rd (l.x11 + 16#64) + r 4#5) <<< 5)) (by simp [pre, R])
  obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c2768 (by rw [cond_cs]; simpa using out)
  obtain ⟨t3, g3, h3⟩ := step_mov h2 L c2772 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_ldrOff h3 L c2776 (by decide) (by decide)
    (by rv; rw [l11]; exact a16.2)
  rva at g4 h4; simp only [l11, ← a16.1] at g4 h4
  obtain ⟨t5, g5, h5⟩ := step_addReg h4 L c2780 (by decide) (by decide) (by decide)
  rva at h5
  obtain ⟨t6, g6, h6⟩ := step_addReg h5 L c2784 (by decide) (by decide) (by decide)
  rva at h6; rw [k10] at h6
  obtain ⟨t7, g7, h7⟩ := step_ldrOff (off := 0#64) h6 L c2788 (by decide) (by decide)
    (by rv; rw [BitVec.add_zero]; exact afa.2)
  rva at g7 h7; simp only [BitVec.add_zero, ← afa.1] at g7 h7
  obtain ⟨t8, g8, h8⟩ := step_movz h7 L c2792 (by decide)
  obtain ⟨t9, g9, h9⟩ := step_madd h8 L c2796 (by decide) (by decide) (by decide) (by decide)
  rva at h9; rw [k9, imm16_ext 72 (by decide)] at h9
  obtain ⟨t10, g10, h10⟩ := step_b (o' := 2924) h9 L c2800 (by decide)
  have tl := tail_lands h10 L (l := l) (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rv; assumption))
  rva at tl
  refine Lands.pre ?_ ?_ tl
  · exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans g10))))))))
  · exact (((((((Keeps.refl _ r).upd 8#5 (by decide) _).upd 16#5 (by decide) _).upd 16#5 (by decide) _).upd 16#5
      (by decide) _).upd 16#5 (by decide) _).upd 17#5 (by decide) _).upd 16#5 (by decide) _

/-! ## Byte and bit positions -/

/-- `21:` (offset 2828): a byte of a byte vector or byte list. -/
theorem bytes_lands (h : St C 2828 r p s) (L : Linked C.base C.sha C.mem) {l : Lp} (hl : Live r l) :
    Lands C r s (pre (Ps [2828, 2832, 2836, 2840]) (tail (r 5#5) (r 6#5) (r 4#5 >>> 5) l.x11 { l with x3 := 1#64 })) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t1, g1, h1⟩ := step_ubfm h L c2828 (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c2832 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_mov h2 L c2836 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_b (o' := 2924) h3 L c2840 (by decide)
  have tl := tail_lands h4 L (l := { l with x3 := 1#64 })
    (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rv; first | assumption | rfl))
  rva at tl
  rw [ubfm_lsr5, l11] at tl
  refine Lands.pre (g1.trans (g2.trans (g3.trans g4))) ?_ tl
  exact (((Keeps.refl _ r).upd 8#5 (by decide) _).upd 3#5 (by decide) _).upd 16#5 (by decide) _

/-- `23:` (offset 2860): a bit of a bit vector or bit list. -/
theorem bits_lands (h : St C 2860 r p s) (L : Linked C.base C.sha C.mem) {l : Lp} (hl : Live r l) :
    Lands C r s (pre (Ps [2860, 2864, 2868, 2872]) (tail (r 5#5) (r 6#5) (r 4#5 >>> 8) l.x11 { l with x3 := 1#64 })) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t1, g1, h1⟩ := step_ubfm h L c2860 (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c2864 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_mov h2 L c2868 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_b (o' := 2924) h3 L c2872 (by decide)
  have tl := tail_lands h4 L (l := { l with x3 := 1#64 })
    (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rv; first | assumption | rfl))
  rva at tl
  rw [ubfm_lsr8, l11] at tl
  refine Lands.pre (g1.trans (g2.trans (g3.trans g4))) ?_ tl
  exact (((Keeps.refl _ r).upd 8#5 (by decide) _).upd 3#5 (by decide) _).upd 16#5 (by decide) _

/-! ## A vector or list element -/

/-- `25:` (offset 2908): the chunk of a packed or composite element. -/
theorem blk25 (h : St C 2908 r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (Ps [2908, 2912, 2916, 2920])) ∧ St C 2924 r' p' t ∧
      Keeps [8, 17] r r' ∧ r' 8#5 = packed (r 4#5) (r 7#5) := by
  obtain ⟨t1, g1, h1⟩ := step_mul h L c2908 (by decide) (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_umulh h1 L c2912 (by decide) (by decide) (by decide)
  obtain ⟨t3, g3, h3⟩ := step_ubfm h2 L c2916 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_orr h3 L c2920 (by decide) (by decide) (by decide)
  refine ⟨t4, _, _, g1.trans (g2.trans (g3.trans g4)), h4,
    ((((Keeps.refl _ r).upd 8#5 (by decide) _).upd 17#5 (by decide) _).upd 8#5 (by decide) _).upd 8#5 (by decide) _, ?_⟩
  rv; rw [ubfm_lsr5]; rfl

theorem vecPath_lands (h : St C 2876 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (vecPath K rd (r 4#5) (r 5#5) (r 6#5) l).1) :
    Lands C r s (vecPath K rd (r 4#5) (r 5#5) (r 6#5) l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨k9, k10, k12, k13⟩ := hk
  have a16 := ok.at 2876 (l.x11 + 16#64) (by simp [vecPath, pre, R])
  have aen := ok.at 2888 (vecEn K rd l) (by simp [vecPath, pre, R])
  obtain ⟨t1, g1, h1⟩ := step_ldrOff h L c2876 (by decide) (by decide) (by rw [l11]; exact a16.2)
  simp only [l11, ← a16.1] at g1 h1
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c2880 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_madd h2 L c2884 (by decide) (by decide) (by decide) (by decide)
  rva at h3; rw [k9, imm16_ext 72 (by decide)] at h3
  rw [show K.x9 + rd (l.x11 + 16#64) * 72#64 = vecEn K rd l from rfl] at h3
  obtain ⟨t4, g4, h4⟩ := step_ldrOff (off := 0#64) h3 L c2888 (by decide) (by decide)
    (by rv; rw [BitVec.add_zero]; exact aen.2)
  rva at g4 h4; simp only [BitVec.add_zero, ← aen.1] at g4 h4
  obtain ⟨t5, g5, h5⟩ := step_movz h4 L c2892 (by decide)
  obtain ⟨t6, g6, h6⟩ := step_cmpImm h5 L c2896 (by decide)
  rva at h6
  have k6 : Keeps temps r (upd (upd (upd (upd (upd r 16#5 (rd (l.x11 + 16#64))) 17#5 ((0x0048#16 : BitVec 16).zeroExtend 64))
      16#5 (vecEn K rd l)) 17#5 (rd (vecEn K rd l))) 7#5 ((0x0020#16 : BitVec 16).zeroExtend 64)) :=
    ((((((Keeps.refl _ r).upd 16#5 (by decide) _).upd 17#5 (by decide) _).upd 16#5 (by decide) _).upd 17#5
      (by decide) _).upd 7#5 (by decide) _)
  simp only [vecPath]
  by_cases basic : (rd (vecEn K rd l)).toNat ≤ 2
  · have asz := ok.at 2904 (vecEn K rd l + 24#64) (by simp [vecPath, vecSz, basic, pre, R])
    obtain ⟨t7, g7, h7⟩ := step_bcond_no h6 L c2900 (by rw [cond_hi, imm_ext 2 (by decide)]; simpa using basic)
    obtain ⟨t8, g8, h8⟩ := step_ldrOff h7 L c2904 (by decide) (by decide) (by rv; exact asz.2)
    rva at g8 h8; simp only [← asz.1] at g8 h8
    obtain ⟨t9, r9, p9, g9, h9, k9', e8⟩ := blk25 h8 L
    have tl := tail_lands h9 L (l := l) (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [k9'.read _ (by decide)]; rv; assumption))
    rw [k9'.read 5#5 (by decide), k9'.read 6#5 (by decide), k9'.read 16#5 (by decide), e8] at tl
    rva at tl
    simp only [vecSz, basic, ite_true]
    refine Lands.pre ?_ (((k6.upd 7#5 (by decide) _)).trans (k9'.mono (T := temps) (by decide))) tl
    simp only [evs_append]
    exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans g9)))))))
  · obtain ⟨t7, g7, h7⟩ := step_bcond_yes (o' := 2908) h6 L c2900
      (by rw [cond_hi, imm_ext 2 (by decide)]; simp only [decide_eq_true_eq]; have : (2#64 : BitVec 64).toNat = 2 := rfl; omega) (by decide)
    obtain ⟨t9, r9, p9, g9, h9, k9', e8⟩ := blk25 h7 L
    have tl := tail_lands h9 L (l := l) (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [k9'.read _ (by decide)]; rv; assumption))
    rw [k9'.read 5#5 (by decide), k9'.read 6#5 (by decide), k9'.read 16#5 (by decide), e8] at tl
    rva at tl
    rw [imm16_ext 32 (by decide)] at tl
    simp only [vecSz, basic, ite_false]
    refine Lands.pre ?_ (k6.trans (k9'.mono (T := temps) (by decide))) tl
    simp only [evs_append, List.append_nil]
    exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g9))))))

/-! ## A position that is not a container field -/

theorem elemPath_lands (h : St C 2804 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (elemPath K rd (r 4#5) (r 5#5) (r 6#5) (r 7#5) l).1) :
    Lands C r s (elemPath K rd (r 4#5) (r 5#5) (r 6#5) (r 7#5) l) := by
  unfold elemPath at ok ⊢
  obtain ⟨t1, g1, h1⟩ := step_cmpReg h L c2804 (by decide) (by decide)
  by_cases out : (r 7#5).toNat ≤ (r 4#5).toNat
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 3352) h1 L c2808 (by rw [cond_cs]; simpa using out) (by decide)
    simp only [out, ite_true]
    exact Lands.fail (g1.trans g2) (Keeps.refl _ r) h2
  simp only [out, ite_false] at ok ⊢
  obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c2808 (by rw [cond_cs]; simpa using out)
  obtain ⟨t3, g3, h3⟩ := step_cmpImm h2 L c2812 (by decide)
  by_cases e3 : r 5#5 = 3#64
  · obtain ⟨t4, g4, h4⟩ := step_bcond_yes (o' := 2828) h3 L c2816 (by rw [cond_eq, e3]; decide) (by decide)
    simp only [e3, ite_true]
    have b := bytes_lands h4 L hl
    rw [e3] at b
    have := Lands.pre (e := Ps [2804, 2808, 2812, 2816]) (g1.trans (g2.trans (g3.trans g4))) (Keeps.refl _ r) b
    rw [pre_pre] at this; exact this
  obtain ⟨t4, g4, h4⟩ := step_bcond_no h3 L c2816 (by rw [cond_eq]; simpa using e3)
  obtain ⟨t5, g5, h5⟩ := step_cmpImm h4 L c2820 (by decide)
  by_cases e4 : r 5#5 = 4#64
  · obtain ⟨t6, g6, h6⟩ := step_bcond_no h5 L c2824 (by rw [cond_ne, e4]; decide)
    simp only [e3, e4, ite_true, ite_false]
    have b := bytes_lands h6 L hl
    rw [e4] at b
    have := Lands.pre (e := Ps [2804, 2808, 2812, 2816, 2820, 2824]) (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6))))) (Keeps.refl _ r) b
    rw [pre_pre] at this; exact this
  obtain ⟨t6, g6, h6⟩ := step_bcond_yes (o' := 2844) h5 L c2824 (by rw [cond_ne]; simpa using e4) (by decide)
  obtain ⟨t7, g7, h7⟩ := step_cmpImm h6 L c2844 (by decide)
  by_cases e5 : r 5#5 = 5#64
  · obtain ⟨t8, g8, h8⟩ := step_bcond_yes (o' := 2860) h7 L c2848 (by rw [cond_eq, e5]; decide) (by decide)
    simp only [e3, e4, e5, ite_true, ite_false]
    have b := bits_lands h8 L hl
    rw [e5] at b
    have := Lands.pre (e := Ps [2804, 2808, 2812, 2816, 2820, 2824, 2844, 2848]) (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8)))))))
      (Keeps.refl _ r) b
    rw [pre_pre] at this; exact this
  obtain ⟨t8, g8, h8⟩ := step_bcond_no h7 L c2848 (by rw [cond_eq]; simpa using e5)
  obtain ⟨t9, g9, h9⟩ := step_cmpImm h8 L c2852 (by decide)
  by_cases e6 : r 5#5 = 6#64
  · obtain ⟨t10, g10, h10⟩ := step_bcond_no h9 L c2856 (by rw [cond_ne, e6]; decide)
    simp only [e3, e4, e5, e6, ite_true, ite_false]
    have b := bits_lands h10 L hl
    rw [e6] at b
    have := Lands.pre (e := Ps [2804, 2808, 2812, 2816, 2820, 2824, 2844, 2848, 2852, 2856]) (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans
      (g9.trans g10))))))))) (Keeps.refl _ r) b
    rw [pre_pre] at this; exact this
  obtain ⟨t10, g10, h10⟩ := step_bcond_yes (o' := 2876) h9 L c2856 (by rw [cond_ne]; simpa using e6) (by decide)
  simp only [e3, e4, e5, e6, ite_false] at ok ⊢
  have v := vecPath_lands h10 L hl hk (by
    intro a ha; exact ok a (by simp only [pre, loads, List.filterMap_append, List.mem_append] at ha ⊢; exact Or.inr ha))
  exact Lands.pre (e := Ps [2804, 2808, 2812, 2816, 2820, 2824, 2844, 2848, 2852, 2856])
    (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans
      (g9.trans g10))))))))) (Keeps.refl _ r) v

end Ssz.ARM64.ssz_get_generalized_index

