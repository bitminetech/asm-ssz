import SszProofs.ARM64.ssz_get_generalized_index.Tail

/-!
The paths of one loop pass of `ssz_get_generalized_index` on the machine: the
length step, a container field, a byte or bit position, a vector or list
element, and the position step that chooses among them.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- A load the model makes reads the machine memory, with permission. -/
def Good (C : Ctx) (rd : BitVec 64 → BitVec 64) (a : BitVec 64) : Prop :=
  rd a = C.mem.read64 a ∧ C.mem.canRead a 8 = true

/-- Every load of the model steps `xs` is good. -/
def RdOk (C : Ctx) (rd : BitVec 64 → BitVec 64) (xs : List MEv) : Prop := ∀ a ∈ loads xs, Good C rd a

theorem RdOk.left {C : Ctx} {rd : BitVec 64 → BitVec 64} {a b : List MEv} (h : RdOk C rd (a ++ b)) : RdOk C rd a :=
  fun x hx => h x (by simp only [loads, List.filterMap_append, List.mem_append] at hx ⊢; exact Or.inl hx)

theorem RdOk.right {C : Ctx} {rd : BitVec 64 → BitVec 64} {a b : List MEv} (h : RdOk C rd (a ++ b)) : RdOk C rd b :=
  fun x hx => h x (by simp only [loads, List.filterMap_append, List.mem_append] at hx ⊢; exact Or.inr hx)

theorem RdOk.at {C : Ctx} {rd : BitVec 64 → BitVec 64} {xs : List MEv} (h : RdOk C rd xs) (o : Nat) (a : BitVec 64)
    (m : R o a ∈ xs) : Good C rd a :=
  h a (List.mem_filterMap.mpr ⟨R o a, m, rfl⟩)

variable {C : Ctx} {r : BitVec 5 → BitVec 64} {p : PState} {s : State}

/-! ## The length step -/

theorem blkLenK (h : St C 6796 r p s) (L : Linked C.base C.sha C.mem) {x5 : BitVec 64} (h5 : r 5#5 = x5) :
    ∃ t p', Seg C.base C.sha C.ret s t (evs C (lenK x5).1) ∧
      St C (if (lenK x5).2 then 6820 else 7148) r p' t := by
  unfold lenK
  obtain ⟨t1, g1, h1⟩ := step_cmpImm h L c6796 (by decide)
  by_cases e4 : x5 = 4#64
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 6820) h1 L c6800 (by rw [cond_eq, h5, e4]; decide) (by decide)
    simp only [e4, ite_true]
    exact ⟨t2, _, g1.trans g2, h2⟩
  obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c6800 (by rw [cond_eq, h5]; simpa using e4)
  obtain ⟨t3, g3, h3⟩ := step_cmpImm h2 L c6804 (by decide)
  by_cases e6 : x5 = 6#64
  · obtain ⟨t4, g4, h4⟩ := step_bcond_yes (o' := 6820) h3 L c6808 (by rw [cond_eq, h5, e6]; decide) (by decide)
    simp only [e4, e6, ite_true, ite_false]
    exact ⟨t4, _, g1.trans (g2.trans (g3.trans g4)), h4⟩
  obtain ⟨t4, g4, h4⟩ := step_bcond_no h3 L c6808 (by rw [cond_eq, h5]; simpa using e6)
  obtain ⟨t5, g5, h5'⟩ := step_cmpImm h4 L c6812 (by decide)
  by_cases e8 : x5 = 8#64
  · obtain ⟨t6, g6, h6⟩ := step_bcond_no h5' L c6816 (by rw [cond_ne, h5, e8]; decide)
    simp only [e4, e6, e8, ite_true, ite_false, decide_true]
    exact ⟨t6, _, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6)))), h6⟩
  obtain ⟨t6, g6, h6⟩ := step_bcond_yes (o' := 7148) h5' L c6816 (by rw [cond_ne, h5]; simpa using e8) (by decide)
  simp only [e4, e6, e8, ite_false, decide_false]
  exact ⟨t6, _, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6)))), h6⟩

theorem lenPath_lands (h : St C 6796 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp} {x5 : BitVec 64}
    (h5 : r 5#5 = x5) (hl : Live r l) (hk : KOk r K) : Lands C r s (lenPath K x5 l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t1, p1, g1, h1⟩ := blkLenK h L h5
  simp only [lenPath]
  cases ek : (lenK x5).2
  · rw [ek] at h1
    simp only [ite_false, Bool.false_eq_true] at h1 ⊢
    exact Lands.fail g1 (Keeps.refl _ r) h1
  rw [ek] at h1
  simp only [ite_true] at h1 ⊢
  obtain ⟨t2, g2, h2⟩ := step_addImm h1 L c6820 (by decide) (by decide)
  obtain ⟨t3, g3, h3⟩ := step_cmpReg h2 L c6824 (by decide) (by decide)
  have v6 : upd r 6#5 (r 14#5 + (0x001#12 : BitVec 12).zeroExtend 64) 6#5 = l.x14 + 1#64 := by
    rv; rw [l14, imm_ext 1 (by decide)]
  have v13 : upd r 6#5 (r 14#5 + (0x001#12 : BitVec 12).zeroExtend 64) 13#5 = K.x13 := by rv; exact hk.2.2.2
  by_cases last : l.x14 + 1#64 = K.x13
  · obtain ⟨t4, g4, h4⟩ := step_bcond_no h3 L c6828 (by rw [cond_ne, v6, v13, last]; simp)
    obtain ⟨t5, g5, h5'⟩ := step_orr h4 L c6832 (by decide) (by decide) (by decide)
    obtain ⟨t6, g6, h6⟩ := step_ubfm h5' L c6836 (by decide) (by decide)
    obtain ⟨t7, g7, h7⟩ := step_addImm h6 L c6840 (by decide) (by decide)
    obtain ⟨t8, g8, h8⟩ := step_b (o' := 7124) h7 L c6844 (by decide)
    simp only [last, ite_true]
    refine ⟨t8, _, _, ?_, ?_, h8, ?_⟩
    · simp only [evs_append]
      exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8))))))
    · exact ((((Keeps.refl _ r).upd 6#5 (by decide) _).upd 1#5 (by decide) _).upd 15#5 (by decide) _).upd 15#5
        (by decide) _
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rv; rw [l1, l15]
      · rv; exact l3
      · rv; exact l11
      · rv; exact l14
      · rv; rw [ubfm_lsl1, l15, imm_ext 1 (by decide)]
  · obtain ⟨t4, g4, h4⟩ := step_bcond_yes (o' := 7156) h3 L c6828
      (by rw [cond_ne, v6, v13]; simpa using last) (by decide)
    simp only [last, ite_false]
    refine Lands.fail ?_ ((Keeps.refl _ r).upd 6#5 (by decide) _) h4
    simp only [evs_append]
    exact g1.trans (g2.trans (g3.trans g4))

/-! ## A container field -/

theorem fieldPath_lands (h : St C 6884 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (fieldPath K rd (r 4#5) (r 5#5) (r 6#5) (r 7#5) l).1) :
    Lands C r s (fieldPath K rd (r 4#5) (r 5#5) (r 6#5) (r 7#5) l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨k9, k10, k12, k13⟩ := hk
  obtain ⟨t1, g1, h1⟩ := step_cmpReg h L c6884 (by decide) (by decide)
  unfold fieldPath at ok ⊢
  by_cases out : (r 7#5).toNat ≤ (r 4#5).toNat
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 7164) h1 L c6888 (by rw [cond_cs]; simpa using out) (by decide)
    simp only [out, ite_true]
    exact Lands.fail (g1.trans g2) (Keeps.refl _ r) h2
  simp only [out, ite_false] at ok ⊢
  have a16 := ok.at 6896 (l.x11 + 16#64) (by simp [pre, R])
  have afa := ok.at 6908 (K.x10 + ((rd (l.x11 + 16#64) + r 4#5) <<< 5)) (by simp [pre, R])
  obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c6888 (by rw [cond_cs]; simpa using out)
  obtain ⟨t3, g3, h3⟩ := step_mov h2 L c6892 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_ldrOff h3 L c6896 (by decide) (by decide)
    (by rv; rw [l11]; exact a16.2)
  rva at g4 h4; simp only [l11, ← a16.1] at g4 h4
  obtain ⟨t5, g5, h5⟩ := step_addReg h4 L c6900 (by decide) (by decide) (by decide)
  rva at h5
  obtain ⟨t6, g6, h6⟩ := step_addReg h5 L c6904 (by decide) (by decide) (by decide)
  rva at h6; rw [k10] at h6
  obtain ⟨t7, g7, h7⟩ := step_ldrOff (off := 0#64) h6 L c6908 (by decide) (by decide)
    (by rv; rw [BitVec.add_zero]; exact afa.2)
  rva at g7 h7; simp only [BitVec.add_zero, ← afa.1] at g7 h7
  obtain ⟨t8, g8, h8⟩ := step_movz h7 L c6912 (by decide)
  obtain ⟨t9, g9, h9⟩ := step_madd h8 L c6916 (by decide) (by decide) (by decide) (by decide)
  rva at h9; rw [k9, imm16_ext 72 (by decide)] at h9
  obtain ⟨t10, g10, h10⟩ := step_b (o' := 7044) h9 L c6920 (by decide)
  have tl := tail_lands h10 L (l := l) (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rv; assumption))
  rva at tl
  refine Lands.pre ?_ ?_ tl
  · exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans g10))))))))
  · exact (((((((Keeps.refl _ r).upd 8#5 (by decide) _).upd 16#5 (by decide) _).upd 16#5 (by decide) _).upd 16#5
      (by decide) _).upd 16#5 (by decide) _).upd 17#5 (by decide) _).upd 16#5 (by decide) _

/-! ## Byte and bit positions -/

/-- `21:` (offset 6948): a byte of a byte vector or byte list. -/
theorem bytes_lands (h : St C 6948 r p s) (L : Linked C.base C.sha C.mem) {l : Lp} (hl : Live r l) :
    Lands C r s (pre (Ps [6948, 6952, 6956, 6960]) (tail (r 5#5) (r 6#5) (r 4#5 >>> 5) l.x11 { l with x3 := 1#64 })) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t1, g1, h1⟩ := step_ubfm h L c6948 (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c6952 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_mov h2 L c6956 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_b (o' := 7044) h3 L c6960 (by decide)
  have tl := tail_lands h4 L (l := { l with x3 := 1#64 })
    (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rv; first | assumption | rfl))
  rva at tl
  rw [ubfm_lsr5, l11] at tl
  refine Lands.pre (g1.trans (g2.trans (g3.trans g4))) ?_ tl
  exact (((Keeps.refl _ r).upd 8#5 (by decide) _).upd 3#5 (by decide) _).upd 16#5 (by decide) _

/-- `23:` (offset 6980): a bit of a bit vector or bit list. -/
theorem bits_lands (h : St C 6980 r p s) (L : Linked C.base C.sha C.mem) {l : Lp} (hl : Live r l) :
    Lands C r s (pre (Ps [6980, 6984, 6988, 6992]) (tail (r 5#5) (r 6#5) (r 4#5 >>> 8) l.x11 { l with x3 := 1#64 })) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t1, g1, h1⟩ := step_ubfm h L c6980 (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c6984 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_mov h2 L c6988 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_b (o' := 7044) h3 L c6992 (by decide)
  have tl := tail_lands h4 L (l := { l with x3 := 1#64 })
    (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rv; first | assumption | rfl))
  rva at tl
  rw [ubfm_lsr8, l11] at tl
  refine Lands.pre (g1.trans (g2.trans (g3.trans g4))) ?_ tl
  exact (((Keeps.refl _ r).upd 8#5 (by decide) _).upd 3#5 (by decide) _).upd 16#5 (by decide) _

/-! ## A vector or list element -/

/-- `25:` (offset 7028): the chunk of a packed or composite element. -/
theorem blk25 (h : St C 7028 r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (Ps [7028, 7032, 7036, 7040])) ∧ St C 7044 r' p' t ∧
      Keeps [8, 17] r r' ∧ r' 8#5 = packed (r 4#5) (r 7#5) := by
  obtain ⟨t1, g1, h1⟩ := step_mul h L c7028 (by decide) (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_umulh h1 L c7032 (by decide) (by decide) (by decide)
  obtain ⟨t3, g3, h3⟩ := step_ubfm h2 L c7036 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_orr h3 L c7040 (by decide) (by decide) (by decide)
  refine ⟨t4, _, _, g1.trans (g2.trans (g3.trans g4)), h4,
    ((((Keeps.refl _ r).upd 8#5 (by decide) _).upd 17#5 (by decide) _).upd 8#5 (by decide) _).upd 8#5 (by decide) _, ?_⟩
  rv; rw [ubfm_lsr5]; rfl

theorem vecPath_lands (h : St C 6996 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (vecPath K rd (r 4#5) (r 5#5) (r 6#5) l).1) :
    Lands C r s (vecPath K rd (r 4#5) (r 5#5) (r 6#5) l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨k9, k10, k12, k13⟩ := hk
  have a16 := ok.at 6996 (l.x11 + 16#64) (by simp [vecPath, pre, R])
  have aen := ok.at 7008 (vecEn K rd l) (by simp [vecPath, pre, R])
  obtain ⟨t1, g1, h1⟩ := step_ldrOff h L c6996 (by decide) (by decide) (by rw [l11]; exact a16.2)
  simp only [l11, ← a16.1] at g1 h1
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c7000 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_madd h2 L c7004 (by decide) (by decide) (by decide) (by decide)
  rva at h3; rw [k9, imm16_ext 72 (by decide)] at h3
  rw [show K.x9 + rd (l.x11 + 16#64) * 72#64 = vecEn K rd l from rfl] at h3
  obtain ⟨t4, g4, h4⟩ := step_ldrOff (off := 0#64) h3 L c7008 (by decide) (by decide)
    (by rv; rw [BitVec.add_zero]; exact aen.2)
  rva at g4 h4; simp only [BitVec.add_zero, ← aen.1] at g4 h4
  obtain ⟨t5, g5, h5⟩ := step_movz h4 L c7012 (by decide)
  obtain ⟨t6, g6, h6⟩ := step_cmpImm h5 L c7016 (by decide)
  rva at h6
  have k6 : Keeps temps r (upd (upd (upd (upd (upd r 16#5 (rd (l.x11 + 16#64))) 17#5 ((0x0048#16 : BitVec 16).zeroExtend 64))
      16#5 (vecEn K rd l)) 17#5 (rd (vecEn K rd l))) 7#5 ((0x0020#16 : BitVec 16).zeroExtend 64)) :=
    ((((((Keeps.refl _ r).upd 16#5 (by decide) _).upd 17#5 (by decide) _).upd 16#5 (by decide) _).upd 17#5
      (by decide) _).upd 7#5 (by decide) _)
  simp only [vecPath]
  by_cases basic : (rd (vecEn K rd l)).toNat ≤ 2
  · have asz := ok.at 7024 (vecEn K rd l + 24#64) (by simp [vecPath, vecSz, basic, pre, R])
    obtain ⟨t7, g7, h7⟩ := step_bcond_no h6 L c7020 (by rw [cond_hi, imm_ext 2 (by decide)]; simpa using basic)
    obtain ⟨t8, g8, h8⟩ := step_ldrOff h7 L c7024 (by decide) (by decide) (by rv; exact asz.2)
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
  · obtain ⟨t7, g7, h7⟩ := step_bcond_yes (o' := 7028) h6 L c7020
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

theorem pre_pre (a b : List MEv) (x : List MEv × Out) : pre a (pre b x) = pre (a ++ b) x := by
  simp only [pre, List.append_assoc]

/-! ## A position that is not a container field -/

theorem elemPath_lands (h : St C 6924 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (elemPath K rd (r 4#5) (r 5#5) (r 6#5) (r 7#5) l).1) :
    Lands C r s (elemPath K rd (r 4#5) (r 5#5) (r 6#5) (r 7#5) l) := by
  unfold elemPath at ok ⊢
  obtain ⟨t1, g1, h1⟩ := step_cmpReg h L c6924 (by decide) (by decide)
  by_cases out : (r 7#5).toNat ≤ (r 4#5).toNat
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 7172) h1 L c6928 (by rw [cond_cs]; simpa using out) (by decide)
    simp only [out, ite_true]
    exact Lands.fail (g1.trans g2) (Keeps.refl _ r) h2
  simp only [out, ite_false] at ok ⊢
  obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c6928 (by rw [cond_cs]; simpa using out)
  obtain ⟨t3, g3, h3⟩ := step_cmpImm h2 L c6932 (by decide)
  by_cases e3 : r 5#5 = 3#64
  · obtain ⟨t4, g4, h4⟩ := step_bcond_yes (o' := 6948) h3 L c6936 (by rw [cond_eq, e3]; decide) (by decide)
    simp only [e3, ite_true]
    have b := bytes_lands h4 L hl
    rw [e3] at b
    have := Lands.pre (e := Ps [6924, 6928, 6932, 6936]) (g1.trans (g2.trans (g3.trans g4))) (Keeps.refl _ r) b
    rw [pre_pre] at this; exact this
  obtain ⟨t4, g4, h4⟩ := step_bcond_no h3 L c6936 (by rw [cond_eq]; simpa using e3)
  obtain ⟨t5, g5, h5⟩ := step_cmpImm h4 L c6940 (by decide)
  by_cases e4 : r 5#5 = 4#64
  · obtain ⟨t6, g6, h6⟩ := step_bcond_no h5 L c6944 (by rw [cond_ne, e4]; decide)
    simp only [e3, e4, ite_true, ite_false]
    have b := bytes_lands h6 L hl
    rw [e4] at b
    have := Lands.pre (e := Ps [6924, 6928, 6932, 6936, 6940, 6944]) (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6))))) (Keeps.refl _ r) b
    rw [pre_pre] at this; exact this
  obtain ⟨t6, g6, h6⟩ := step_bcond_yes (o' := 6964) h5 L c6944 (by rw [cond_ne]; simpa using e4) (by decide)
  obtain ⟨t7, g7, h7⟩ := step_cmpImm h6 L c6964 (by decide)
  by_cases e5 : r 5#5 = 5#64
  · obtain ⟨t8, g8, h8⟩ := step_bcond_yes (o' := 6980) h7 L c6968 (by rw [cond_eq, e5]; decide) (by decide)
    simp only [e3, e4, e5, ite_true, ite_false]
    have b := bits_lands h8 L hl
    rw [e5] at b
    have := Lands.pre (e := Ps [6924, 6928, 6932, 6936, 6940, 6944, 6964, 6968]) (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8)))))))
      (Keeps.refl _ r) b
    rw [pre_pre] at this; exact this
  obtain ⟨t8, g8, h8⟩ := step_bcond_no h7 L c6968 (by rw [cond_eq]; simpa using e5)
  obtain ⟨t9, g9, h9⟩ := step_cmpImm h8 L c6972 (by decide)
  by_cases e6 : r 5#5 = 6#64
  · obtain ⟨t10, g10, h10⟩ := step_bcond_no h9 L c6976 (by rw [cond_ne, e6]; decide)
    simp only [e3, e4, e5, e6, ite_true, ite_false]
    have b := bits_lands h10 L hl
    rw [e6] at b
    have := Lands.pre (e := Ps [6924, 6928, 6932, 6936, 6940, 6944, 6964, 6968, 6972, 6976]) (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans
      (g9.trans g10))))))))) (Keeps.refl _ r) b
    rw [pre_pre] at this; exact this
  obtain ⟨t10, g10, h10⟩ := step_bcond_yes (o' := 6996) h9 L c6976 (by rw [cond_ne]; simpa using e6) (by decide)
  simp only [e3, e4, e5, e6, ite_false] at ok ⊢
  have v := vecPath_lands h10 L hl hk (by
    intro a ha; exact ok a (by simp only [pre, loads, List.filterMap_append, List.mem_append] at ha ⊢; exact Or.inr ha))
  exact Lands.pre (e := Ps [6924, 6928, 6932, 6936, 6940, 6944, 6964, 6968, 6972, 6976])
    (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans
      (g9.trans g10))))))))) (Keeps.refl _ r) v

end Ssz.ARM64.ssz_get_generalized_index

