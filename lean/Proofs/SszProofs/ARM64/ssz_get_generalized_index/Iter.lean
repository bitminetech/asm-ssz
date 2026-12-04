import SszProofs.ARM64.ssz_get_generalized_index.Paths

/-!
One loop pass of `ssz_get_generalized_index` on the machine (`iter_lands`):
from `1:` with the loop state in the registers, the call runs the model steps
of `iter` and lands where `iter` says.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {C : Ctx} {r : BitVec 5 → BitVec 64} {p : PState} {s : State}

theorem posPath_lands (h : St C 6848 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K) {x4 x5 : BitVec 64} (h4 : r 4#5 = x4)
    (h5 : r 5#5 = x5) (ok : RdOk C rd (posPath K rd x4 x5 l).1) :
    Lands C r s (posPath K rd x4 x5 l) := by
  have hl' := hl
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  have a56 := ok.at 6848 (l.x11 + 56#64) (by simp [posPath, pre, R])
  have a8 := ok.at 6872 (l.x11 + 8#64) (by simp [posPath, pre, R])
  obtain ⟨t1, g1, h1⟩ := step_ldrOff h L c6848 (by decide) (by decide) (by rw [l11]; exact a56.2)
  simp only [l11, ← a56.1] at g1 h1
  obtain ⟨t2, g2, h2⟩ := step_subsImm h1 L c6852 (by decide) (by decide)
  rva at h2
  obtain ⟨t3, g3, h3⟩ := step_csel h2 L c6856 (by decide) (by decide)
  rva at h3
  obtain ⟨t4, g4, h4'⟩ := step_clz h3 L c6860 (by decide) (by decide)
  rva at h4'
  obtain ⟨t5, g5, h5'⟩ := step_movz h4' L c6864 (by decide)
  obtain ⟨t6, g6, h6⟩ := step_subReg h5' L c6868 (by decide) (by decide) (by decide)
  rva at h6
  obtain ⟨t7, g7, h7⟩ := step_ldrOff h6 L c6872 (by decide) (by decide) (by rv; rw [l11]; exact a8.2)
  rva at g7 h7; simp only [l11, ← a8.1] at g7 h7
  obtain ⟨t8, g8, h8⟩ := step_cmpImm h7 L c6876 (by decide)
  rva at h8
  obtain ⟨r8, h8, er⟩ := h8.gen
  have k8' : Keep r r8 := by
    rw [er]
    exact (((((((Keeps.refl _ r).upd 6#5 (by decide) _).upd 6#5 (by decide) _).upd 6#5 (by decide) _).upd 6#5
      (by decide) _).upd 7#5 (by decide) _).upd 6#5 (by decide) _).upd 7#5 (by decide) _
  have hl8 : Live r8 l := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [er]; rv; assumption)
  have hk8 := hk.keep k8'
  have e4 : r8 4#5 = x4 := by rw [er]; rv; exact h4
  have e5 : r8 5#5 = x5 := by rw [er]; rv; exact h5
  have e6 : r8 6#5 = dep (rd (l.x11 + 56#64)) := by
    rw [er]; rv
    rw [awc_sub_fst, awc_sub_fst, cond_cc, imm_ext 1 (by decide), imm16_ext 64 (by decide)]
    unfold dep
    by_cases z : (rd (l.x11 + 56#64)).toNat < (BitVec.ofNat 64 1).toNat
    · have z' : (rd (l.x11 + 56#64)).toNat < 1 := by simpa using z
      simp [z, z']
    · have z' : ¬(rd (l.x11 + 56#64)).toNat < 1 := by simpa using z
      simp [z, z']
  have e7 : r8 7#5 = rd (l.x11 + 8#64) := by rw [er]; rv
  have g8' := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8))))))
  simp only [posPath] at ok ⊢
  by_cases c9 : x5 = 9#64
  · obtain ⟨t9, g9, h9⟩ := step_bcond_no h8 L c6880 (by rw [cond_ne, h5, c9]; decide)
    rw [if_pos c9] at ok ⊢
    have f := fieldPath_lands h9 L hl8 hk8 (by rw [e4, e5, e6, e7]; exact ok.right)
    rw [e4, e5, e6, e7] at f
    exact Lands.pre (g8'.trans g9) k8' f
  · obtain ⟨t9, g9, h9⟩ := step_bcond_yes (o' := 6924) h8 L c6880 (by rw [cond_ne, h5]; simpa using c9)
      (by decide)
    rw [if_neg c9] at ok ⊢
    have f := elemPath_lands h9 L hl8 hk8 (by rw [e4, e5, e6, e7]; exact ok.right)
    rw [e4, e5, e6, e7] at f
    exact Lands.pre (g8'.trans g9) k8' f

theorem iter_lands (h : St C 6760 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K) (ok : RdOk C rd (iter K rd l).1) :
    Lands C r s (iter K rd l) := by
  have hl' := hl
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨k9, k10, k12, k13⟩ := hk
  obtain ⟨t1, g1, h1⟩ := step_cmpReg h L c6760 (by decide) (by decide)
  unfold iter at ok ⊢
  by_cases fin : K.x13.toNat ≤ l.x14.toNat
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 7124) h1 L c6764 (by rw [cond_cs, l14, k13]; simpa using fin)
      (by decide)
    simp only [fin, ite_true]
    exact ⟨t2, r, _, g1.trans g2, Keeps.refl _ r, h2, hl'⟩
  simp only [fin, ite_false] at ok ⊢
  obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c6764 (by rw [cond_cs, l14, k13]; simpa using fin)
  have a4 := ok.at 6768 (K.x12 + (l.x14 <<< 3)) (by split <;> (try split) <;> simp [pre, R, Ps, P])
  obtain ⟨t3, g3, h3⟩ := step_ldrReg h2 L c6768 (by decide) (by decide) (by decide)
    (by rw [k12, l14]; exact a4.2)
  simp only [k12, l14, ← a4.1] at g3 h3
  by_cases z3 : l.x3 = 0#64
  · simp only [z3, ite_true] at ok ⊢
    obtain ⟨t4, g4, h4⟩ := step_cbz_no h3 L c6772 (by decide) (by rv; rw [l3, z3]; decide)
    have a5 := ok.at 6776 l.x11 (by split <;> simp [pre, R, Ps, P])
    obtain ⟨t5, g5, h5⟩ := step_ldrOff (off := 0#64) h4 L c6776 (by decide) (by decide)
      (by rv; rw [l11, BitVec.add_zero]; exact a5.2)
    rva at g5 h5; simp only [l11, BitVec.add_zero, ← a5.1] at g5 h5
    obtain ⟨t6, g6, h6⟩ := step_cmpImm h5 L c6780 (by decide)
    rva at h6
    by_cases basic : (rd l.x11).toNat ≤ 2
    · obtain ⟨t7, g7, h7⟩ := step_bcond_yes (o' := 7140) h6 L c6784
        (by rw [cond_ls, imm_ext 2 (by decide)]; simpa using basic) (by decide)
      simp only [basic, ite_true]
      refine Lands.fail ?_ (((Keeps.refl _ r).upd 4#5 (by decide) _).upd 5#5 (by decide) _) h7
      exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans g7)))))
    simp only [basic, ite_false] at ok ⊢
    obtain ⟨t7, g7, h7⟩ := step_bcond_no h6 L c6784
      (by rw [cond_ls, imm_ext 2 (by decide)]; simp only [decide_eq_false_iff_not]; have : (2#64 : BitVec 64).toNat = 2 := rfl; omega)
    obtain ⟨t8, g8, h8⟩ := step_cmnImm h7 L c6788 (by decide)
    rva at h8
    obtain ⟨r8, h8, er⟩ := h8.gen
    have k8 : Keep r r8 := by rw [er]; exact ((Keeps.refl _ r).upd 4#5 (by decide) _).upd 5#5 (by decide) _
    have hl8 : Live r8 l := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [er]; rv; assumption)
    have hk8 : KOk r8 K := KOk.keep ⟨k9, k10, k12, k13⟩ k8
    have e4 : r8 4#5 = rd (K.x12 + (l.x14 <<< 3)) := by rw [er]; rv
    have e5 : r8 5#5 = rd l.x11 := by rw [er]; rv
    have g8' := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8))))))
    by_cases len : (rd (K.x12 + (l.x14 <<< 3))).toNat = 2 ^ 64 - 1
    · obtain ⟨t9, g9, h9⟩ := step_bcond_no h8 L c6792 (by rw [imm_ext 1 (by decide), cond_ne_add1]; simpa using len)
      rw [if_pos len] at ok ⊢
      exact Lands.pre (g8'.trans g9) k8 (lenPath_lands h9 L e5 hl8 hk8)
    · obtain ⟨t9, g9, h9⟩ := step_bcond_yes (o' := 6848) h8 L c6792 (by rw [imm_ext 1 (by decide), cond_ne_add1]; simpa using len)
        (by decide)
      rw [if_neg len] at ok ⊢
      exact Lands.pre (g8'.trans g9) k8 (posPath_lands h9 L hl8 hk8 e4 e5 ok.right)
  · simp only [z3, ite_false]
    obtain ⟨t4, g4, h4⟩ := step_cbz_yes (o' := 7140) h3 L c6772 (by decide) (by rv; rw [l3]; simpa using z3)
      (by decide)
    exact Lands.fail (g1.trans (g2.trans (g3.trans g4))) ((Keeps.refl _ r).upd 4#5 (by decide) _) h4

end Ssz.ARM64.ssz_get_generalized_index

