import SszProofs.ARM64.ssz_get_generalized_index.Tail

/-!
The spine placement of `ssz_get_generalized_index` on the machine (offsets 3004 to 3300): the
loop on `d` and `rem` (`spLoop_lands`), the spine bits (`blk68`, `blkD`), `sp65_lands`, and the
three progressive paths (container field, bit list, list) in `spinePath_lands`.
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

theorem add2_toNat (x : BitVec 64) (h : x.toNat < 64) : (x + 2#64).toNat = x.toNat + 2 := by
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## The loop on `d` and `rem` (label 66) -/

theorem spLoop_lands (L : Linked C.base C.sha C.mem) :
    ∀ (n : Nat) {r : BitVec 5 → BitVec 64} {p : PState} {s : State},
      St C 3144 r p s → (r 6#5).toNat ≤ 64 → (r 6#5).toNat % 2 = 0 → (64 - (r 6#5).toNat) / 2 + 1 ≤ n →
      ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (spLoop n (r 6#5) (r 8#5)).1) ∧ St C 3180 r' p' t ∧
        Keeps [6, 7, 8] r r' ∧ r' 6#5 = (spLoop n (r 6#5) (r 8#5)).2.1 ∧ r' 8#5 = (spLoop n (r 6#5) (r 8#5)).2.2
  | 0, r, p, s, _, _, _, h3 => absurd h3 (by omega)
  | n + 1, r, p, s, h, h1, h2, h3 => by
    obtain ⟨t1, g1, f1⟩ := step_cmpImm h L c3144 (by decide)
    by_cases big : 64 ≤ (r 6#5).toNat
    · obtain ⟨t2, g2, f2⟩ := step_bcond_yes (o' := 3180) f1 L c3148
        (by rw [cond_cs, imm_ext 64 (by decide)]; simpa using big) (by decide)
      have e : spLoop (n + 1) (r 6#5) (r 8#5) = (Ps [3144, 3148], r 6#5, r 8#5) := by
        rw [spLoop, if_neg (by omega)]
      rw [e]
      exact ⟨t2, r, _, g1.trans g2, f2, Keeps.refl _ r, rfl, rfl⟩
    · have hx6 : (r 6#5).toNat < 64 := by omega
      obtain ⟨t2, g2, f2⟩ := step_bcond_no f1 L c3148
        (by rw [cond_cs, imm_ext 64 (by decide)]; simpa using big)
      obtain ⟨t3, g3, f3⟩ := step_movz f2 L c3152 (by decide)
      obtain ⟨t4, g4, f4⟩ := step_lslv f3 L c3156 (by decide) (by decide) (by decide)
      obtain ⟨t5, g5, f5⟩ := step_cmpReg f4 L c3160 (by decide) (by decide)
      rva at f4 f5
      rw [imm16_ext 1 (by decide)] at f5
      by_cases lo : (r 8#5).toNat < (shift64 1#64 .LSL (r 6#5).toNat).toNat
      · obtain ⟨t6, g6, f6⟩ := step_bcond_yes (o' := 3180) f5 L c3164 (by rw [cond_cc]; simpa using lo)
          (by decide)
        have e : spLoop (n + 1) (r 6#5) (r 8#5) = (Ps [3144, 3148, 3152, 3156, 3160, 3164], r 6#5, r 8#5) := by
          rw [spLoop, if_pos hx6, if_neg (by omega)]
        rw [e]
        refine ⟨t6, _, _, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6)))), f6, ?_, ?_, ?_⟩
        · exact ((Keeps.refl _ r).upd 7#5 (by decide) _).upd 7#5 (by decide) _
        · rv
        · rv
      · obtain ⟨t6, g6, f6⟩ := step_bcond_no f5 L c3164 (by rw [cond_cc]; simpa using lo)
        obtain ⟨t7, g7, f7⟩ := step_subReg f6 L c3168 (by decide) (by decide) (by decide)
        obtain ⟨t8, g8, f8⟩ := step_addImm f7 L c3172 (by decide) (by decide)
        obtain ⟨t9, g9, f9⟩ := step_b (o' := 3144) f8 L c3176 (by decide)
        obtain ⟨r9, f9, er⟩ := f9.gen
        have e6 : r9 6#5 = r 6#5 + 2#64 := by
          rw [er]; rv; rw [imm_ext 2 (by decide)]
        have e8 : r9 8#5 = r 8#5 - shift64 1#64 .LSL (r 6#5).toNat := by
          rw [er]; rv; rw [awc_sub_fst, imm16_ext 1 (by decide)]
        have kk : Keeps [6, 7, 8] r r9 := by
          rw [er]
          exact ((((Keeps.refl _ r).upd 7#5 (by decide) _).upd 7#5 (by decide) _).upd 8#5 (by decide) _).upd 6#5
            (by decide) _
        have hl6 : (r9 6#5).toNat = (r 6#5).toNat + 2 := by rw [e6]; exact add2_toNat _ hx6
        obtain ⟨t, r', p', g, f, k, v6, v8⟩ := spLoop_lands L n f9 (by omega) (by omega) (by omega)
        rw [e6, e8] at g v6 v8
        have e : spLoop (n + 1) (r 6#5) (r 8#5) =
            (Ps [3144, 3148, 3152, 3156, 3160, 3164, 3168, 3172, 3176] ++
              (spLoop n (r 6#5 + 2#64) (r 8#5 - shift64 1#64 .LSL (r 6#5).toNat)).1,
              (spLoop n (r 6#5 + 2#64) (r 8#5 - shift64 1#64 .LSL (r 6#5).toNat)).2) := by
          rw [spLoop, if_pos hx6, if_pos (by omega)]
        rw [e]
        refine ⟨t, r', p', ?_, f, kk.trans k, v6, v8⟩
        simp only [evs_append]
        exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans g))))))))

/-! ## The spine bits (labels 68 and 67) -/

theorem blk68 (h : St C 3180 r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t
        (evs C (Ps [3180, 3184, 3188, 3192, 3196, 3200, 3204, 3208, 3212, 3216, 3220, 3224, 3228, 3232])) ∧
      St C 3236 r' p' t ∧ Keeps [0, 1, 4, 5, 7, 15] r r' ∧
      r' 1#5 = (spB (r 6#5) (r 1#5) (r 15#5)).1 ∧ r' 15#5 = (spB (r 6#5) (r 1#5) (r 15#5)).2 := by
  obtain ⟨t1, g1, h1⟩ := step_ubfm h L c3180 (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c3184 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_lslv h2 L c3188 (by decide) (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_subImm h3 L c3192 (by decide) (by decide)
  obtain ⟨t5, g5, h5⟩ := step_ubfm h4 L c3196 (by decide) (by decide)
  obtain ⟨t6, g6, h6⟩ := step_addImm h5 L c3200 (by decide) (by decide)
  obtain ⟨t7, g7, h7⟩ := step_movz h6 L c3204 (by decide)
  obtain ⟨t8, g8, h8⟩ := step_subReg h7 L c3208 (by decide) (by decide) (by decide)
  obtain ⟨t9, g9, h9⟩ := step_lsrv h8 L c3212 (by decide) (by decide) (by decide)
  obtain ⟨t10, g10, h10⟩ := step_cmpImm h9 L c3216 (by decide)
  obtain ⟨t11, g11, h11⟩ := step_cset h10 L c3220 (by decide)
  obtain ⟨t12, g12, h12⟩ := step_orr h11 L c3224 (by decide) (by decide) (by decide)
  obtain ⟨t13, g13, h13⟩ := step_lslv h12 L c3228 (by decide) (by decide) (by decide)
  obtain ⟨t14, g14, h14⟩ := step_orr h13 L c3232 (by decide) (by decide) (by decide)
  obtain ⟨r', h14, er⟩ := h14.gen
  refine ⟨t14, r', _, ?_, h14, ?_, ?_, ?_⟩
  · exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans (g10.trans
      (g11.trans (g12.trans (g13.trans g14))))))))))))
  · rw [er]
    exact ((((((((((((((Keeps.refl _ r).upd 7#5 (by decide) _).upd 4#5 (by decide) _).upd 4#5 (by decide) _).upd
      4#5 (by decide) _).upd 4#5 (by decide) _).upd 5#5 (by decide) _).upd 7#5 (by decide) _).upd 7#5
      (by decide) _).upd 0#5 (by decide) _).upd 0#5 (by decide) _).upd 1#5 (by decide) _).upd 15#5
      (by decide) _).upd 15#5 (by decide) _
  · rw [er]
    simp only [spB, spK, spl, upd, BitVec.reduceEq, ite_true, ite_false, awc_sub_fst, imm16_ext 64 (by decide),
      imm16_ext 1 (by decide), imm_ext 1 (by decide), imm_ext 0 (by decide), cond_eq, shift64_lsl0,
      ubfm_lsr1, ubfm_lsl1, decide_eq_true_eq, BitVec.zero_add]
    by_cases z : shift64 (r 15#5) .LSR (64#64 - (r 6#5 >>> 1 + 1#64)).toNat = 0#64
    · simp [z]
    · simp [z]
  · rw [er]
    simp only [spB, spK, spl, upd, BitVec.reduceEq, ite_true, ite_false, awc_sub_fst, imm16_ext 64 (by decide),
      imm16_ext 1 (by decide), imm_ext 1 (by decide), imm_ext 0 (by decide), cond_eq, shift64_lsl0,
      ubfm_lsr1, ubfm_lsl1, decide_eq_true_eq, BitVec.zero_add]

/-- Offsets 3236 to 3288: the `d` low bits of `rem`; a `d` of 64 only sets the overflow. -/
theorem blkD (h : St C 3236 r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (spD (r 6#5) (r 8#5) (r 1#5) (r 15#5)).1) ∧
      St C 3292 r' p' t ∧ Keeps [0, 1, 7, 15] r r' ∧
      r' 1#5 = (spD (r 6#5) (r 8#5) (r 1#5) (r 15#5)).2.1 ∧ r' 15#5 = (spD (r 6#5) (r 8#5) (r 1#5) (r 15#5)).2.2 := by
  unfold spD
  by_cases e : r 6#5 = 0#64
  · obtain ⟨t1, g1, h1⟩ := step_cbz_yes (o' := 3292) h L c3236 (by decide) (by simp [e]) (by decide)
    simp only [e, ite_true]
    exact ⟨t1, r, _, g1, h1, Keeps.refl _ r, rfl, rfl⟩
  obtain ⟨t1, g1, h1⟩ := step_cbz_no h L c3236 (by decide) (by simp [e])
  obtain ⟨t2, g2, h2⟩ := step_cmpImm h1 L c3240 (by decide)
  by_cases lt : (r 6#5).toNat < 64
  · obtain ⟨t3, g3, h3⟩ := step_bcond_yes (o' := 3260) h2 L c3244
      (by rw [cond_cc, imm_ext 64 (by decide)]; simpa using lt) (by decide)
    obtain ⟨t4, g4, h4⟩ := step_movz h3 L c3260 (by decide)
    obtain ⟨t5, g5, h5⟩ := step_subReg h4 L c3264 (by decide) (by decide) (by decide)
    obtain ⟨t6, g6, h6⟩ := step_lsrv h5 L c3268 (by decide) (by decide) (by decide)
    obtain ⟨t7, g7, h7⟩ := step_cmpImm h6 L c3272 (by decide)
    obtain ⟨t8, g8, h8⟩ := step_cset h7 L c3276 (by decide)
    obtain ⟨t9, g9, h9⟩ := step_orr h8 L c3280 (by decide) (by decide) (by decide)
    obtain ⟨t10, g10, h10⟩ := step_lslv h9 L c3284 (by decide) (by decide) (by decide)
    obtain ⟨t11, g11, h11⟩ := step_orr h10 L c3288 (by decide) (by decide) (by decide)
    simp only [e, lt, ite_false, ite_true]
    refine ⟨t11, _, _, ?_, h11, ?_, ?_, ?_⟩
    · exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans
        (g10.trans g11)))))))))
    · exact (((((((Keeps.refl _ r).upd 7#5 (by decide) _).upd 7#5 (by decide) _).upd 0#5 (by decide) _).upd 0#5
        (by decide) _).upd 1#5 (by decide) _).upd 15#5 (by decide) _).upd 15#5 (by decide) _
    · rv
      simp only [spl, awc_sub_fst, imm16_ext 64 (by decide), cond_eq, imm_ext 0 (by decide), shift64_lsl0,
        decide_eq_true_eq, BitVec.zero_add]
      by_cases z : shift64 (r 15#5) .LSR (64#64 - r 6#5).toNat = 0#64
      · simp [z]
      · simp [z]
    · rv
      simp only [spl, shift64_lsl0]
  · obtain ⟨t3, g3, h3⟩ := step_bcond_no h2 L c3244 (by rw [cond_cc, imm_ext 64 (by decide)]; simpa using lt)
    obtain ⟨t4, g4, h4⟩ := step_movz h3 L c3248 (by decide)
    obtain ⟨t5, g5, h5⟩ := step_orr h4 L c3252 (by decide) (by decide) (by decide)
    obtain ⟨t6, g6, h6⟩ := step_b (o' := 3292) h5 L c3256 (by decide)
    simp only [e, lt, ite_false]
    refine ⟨t6, _, _, ?_, h6, ?_, ?_, ?_⟩
    · exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6))))
    · exact (((Keeps.refl _ r).upd 0#5 (by decide) _).upd 1#5 (by decide) _)
    · rv
      rw [imm16_ext 1 (by decide), shift64_lsl0]
    · rv

theorem blk69 (h : St C 3292 r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (Ps [3292, 3296, 3300])) ∧ St C 2600 r' p' t ∧
      Keeps [11, 14] r r' ∧ r' 11#5 = r 16#5 ∧ r' 14#5 = r 14#5 + 1#64 := by
  obtain ⟨t1, g1, h1⟩ := step_mov h L c3292 (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_addImm h1 L c3296 (by decide) (by decide)
  obtain ⟨t3, g3, h3⟩ := step_b (o' := 2600) h2 L c3300 (by decide)
  refine ⟨t3, _, _, g1.trans (g2.trans g3), h3, ((Keeps.refl _ r).upd 11#5 (by decide) _).upd 14#5 (by decide) _,
    ?_, ?_⟩
  · rv
  · rv; rw [imm_ext 1 (by decide)]

/-- Label 65 to the branch back to `1:`: the chunk `x8` goes on the spine. -/
theorem sp65_lands (h : St C 3132 r p s) (L : Linked C.base C.sha C.mem) {l : Lp} (hl : Live r l) :
    Lands C r s (sp65 (r 8#5) (r 16#5) l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t1, g1, h1⟩ := step_orr h L c3132 (by decide) (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_ubfm h1 L c3136 (by decide) (by decide)
  obtain ⟨t3, g3, h3⟩ := step_movz h2 L c3140 (by decide)
  obtain ⟨r3, h3, er3⟩ := h3.gen
  have e31 : r3 1#5 = r 1#5 ||| shift64 (r 15#5) .LSR 63 := by rw [er3]; rv
  have e315 : r3 15#5 = r 15#5 <<< 1 := by rw [er3]; rv; rw [ubfm_lsl1]
  have e36 : r3 6#5 = 0#64 := by rw [er3]; rv; exact imm16_ext 0 (by decide)
  have e38 : r3 8#5 = r 8#5 := by rw [er3]; rv
  have e316 : r3 16#5 = r 16#5 := by rw [er3]; rv
  have e33 : r3 3#5 = r 3#5 := by rw [er3]; rv
  have e311 : r3 11#5 = r 11#5 := by rw [er3]; rv
  have e314 : r3 14#5 = r 14#5 := by rw [er3]; rv
  have k3 : Keep r r3 := by
    rw [er3]; exact (((Keeps.refl _ r).upd 1#5 (by decide) _).upd 15#5 (by decide) _).upd 6#5 (by decide) _
  obtain ⟨t4, r4, p4, g4, h4, k4, e46, e48⟩ := spLoop_lands L 33 h3 (by rw [e36]; decide) (by rw [e36]; decide)
    (by rw [e36]; decide)
  rw [e36, e38] at g4 e46 e48
  have e41 : r4 1#5 = r 1#5 ||| shift64 (r 15#5) .LSR 63 := by rw [k4.read 1#5 (by decide), e31]
  have e415 : r4 15#5 = r 15#5 <<< 1 := by rw [k4.read 15#5 (by decide), e315]
  obtain ⟨t5, r5, p5, g5, h5, k5, e51, e515⟩ := blk68 h4 L
  rw [e46, e41, e415] at e51 e515
  have e56 : r5 6#5 = (spLoop 33 0#64 (r 8#5)).2.1 := by rw [k5.read 6#5 (by decide), e46]
  have e58 : r5 8#5 = (spLoop 33 0#64 (r 8#5)).2.2 := by rw [k5.read 8#5 (by decide), e48]
  obtain ⟨t6, r6, p6, g6, h6, k6, e61, e615⟩ := blkD h5 L
  rw [e56, e58, e51, e515] at g6 e61 e615
  simp only [l1, l15] at g6 e61 e615
  obtain ⟨t7, r7, p7, g7, h7, k7, e711, e714⟩ := blk69 h6 L
  have kk : Keep r r7 := by
    have a := k3.trans (k4.mono (T := temps) (by decide))
    have b := a.trans (k5.mono (T := temps) (by decide))
    have c := b.trans (k6.mono (T := temps) (by decide))
    exact c.trans (k7.mono (T := temps) (by decide))
  refine ⟨t7, r7, p7, ?_, kk, h7, ?_⟩
  · simp only [sp65, evs_append, List.append_assoc]
    exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans g7)))))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [sp65, spVal]
      rw [k7.read 1#5 (by decide), e61]
    · simp only [sp65]
      rw [k7.read 3#5 (by decide), k6.read 3#5 (by decide), k5.read 3#5 (by decide), k4.read 3#5 (by decide), e33, l3]
    · simp only [sp65]
      rw [e711, k6.read 16#5 (by decide), k5.read 16#5 (by decide), k4.read 16#5 (by decide), e316]
    · simp only [sp65]
      rw [e714, k6.read 14#5 (by decide), k5.read 14#5 (by decide), k4.read 14#5 (by decide), e314, l14]
    · simp only [sp65, spVal]
      rw [k7.read 15#5 (by decide), e615]

/-! ## The three progressive paths -/

/-- `63:` (offset 3116): the chunk of a packed or composite element. -/
theorem blk63 (h : St C 3116 r p s) (L : Linked C.base C.sha C.mem) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (Ps [3116, 3120, 3124, 3128])) ∧ St C 3132 r' p' t ∧
      Keeps [8, 17] r r' ∧ r' 8#5 = packed (r 4#5) (r 7#5) := by
  obtain ⟨t1, g1, h1⟩ := step_mul h L c3116 (by decide) (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_umulh h1 L c3120 (by decide) (by decide) (by decide)
  obtain ⟨t3, g3, h3⟩ := step_ubfm h2 L c3124 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_orr h3 L c3128 (by decide) (by decide) (by decide)
  refine ⟨t4, _, _, g1.trans (g2.trans (g3.trans g4)), h4,
    ((((Keeps.refl _ r).upd 8#5 (by decide) _).upd 17#5 (by decide) _).upd 8#5 (by decide) _).upd 8#5 (by decide) _, ?_⟩
  rv; rw [ubfm_lsr5]; rfl

/-- A progressive container field, from the branch not taken at 3008. -/
theorem spCont_lands (h : St C 3012 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (spCont K rd (r 4#5) l).1) :
    Lands C r s (spCont K rd (r 4#5) l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨k9, k10, k12, k13⟩ := hk
  have a8 := ok.at 3012 (l.x11 + 8#64) (by unfold spCont; split <;> simp [pre, R])
  obtain ⟨t1, g1, h1⟩ := step_ldrOff h L c3012 (by decide) (by decide) (by rw [l11]; exact a8.2)
  simp only [l11, ← a8.1] at g1 h1
  obtain ⟨t2, g2, h2⟩ := step_cmpReg h1 L c3016 (by decide) (by decide)
  rva at h2
  by_cases out : (rd (l.x11 + 8#64)).toNat ≤ (r 4#5).toNat
  · obtain ⟨t3, g3, h3⟩ := step_bcond_yes (o' := 3344) h2 L c3020 (by rw [cond_cs]; simpa using out) (by decide)
    unfold spCont
    simp only [out, ite_true]
    exact Lands.fail (g1.trans (g2.trans g3)) ((Keeps.refl _ r).upd 7#5 (by decide) _) h3
  have a16 := ok.at 3024 (l.x11 + 16#64) (by unfold spCont; simp only [out, ite_false]; simp [pre, R])
  have afa := ok.at 3044 (K.x10 + ((rd (l.x11 + 16#64) + r 4#5) <<< 5)) (by unfold spCont; simp only [out, ite_false]; simp [pre, R])
  have af24 := ok.at 3036 (K.x10 + ((rd (l.x11 + 16#64) + r 4#5) <<< 5) + 24#64)
    (by unfold spCont; simp only [out, ite_false]; simp [pre, R])
  obtain ⟨t3, g3, h3⟩ := step_bcond_no h2 L c3020 (by rw [cond_cs]; simpa using out)
  obtain ⟨t4, g4, h4⟩ := step_ldrOff h3 L c3024 (by decide) (by decide) (by rv; rw [l11]; exact a16.2)
  rva at g4 h4; simp only [l11, ← a16.1] at g4 h4
  obtain ⟨t5, g5, h5⟩ := step_addReg h4 L c3028 (by decide) (by decide) (by decide)
  rva at h5
  obtain ⟨t6, g6, h6⟩ := step_addReg h5 L c3032 (by decide) (by decide) (by decide)
  rva at h6; rw [k10] at h6
  obtain ⟨t7, g7, h7⟩ := step_ldrOff (off := 24#64) h6 L c3036 (by decide) (by decide)
    (by rv; exact af24.2)
  rva at g7 h7; simp only [← af24.1] at g7 h7
  obtain ⟨t8, g8, h8⟩ := step_ubfm h7 L c3040 (by decide) (by decide)
  obtain ⟨t9, g9, h9⟩ := step_ldrOff (off := 0#64) h8 L c3044 (by decide) (by decide)
    (by rv; rw [BitVec.add_zero]; exact afa.2)
  rva at g9 h9; simp only [BitVec.add_zero, ← afa.1] at g9 h9
  obtain ⟨t10, g10, h10⟩ := step_movz h9 L c3048 (by decide)
  obtain ⟨t11, g11, h11⟩ := step_madd h10 L c3052 (by decide) (by decide) (by decide) (by decide)
  rva at h11; rw [k9, imm16_ext 72 (by decide)] at h11
  obtain ⟨t12, g12, h12⟩ := step_b (o' := 3132) h11 L c3056 (by decide)
  obtain ⟨r12, h12, er⟩ := h12.gen
  have e8 : r12 8#5 = rd (K.x10 + ((rd (l.x11 + 16#64) + r 4#5) <<< 5) + 24#64) >>> 8 := by
    rw [er]; rv; rw [ubfm_lsr8]
  have e16 : r12 16#5 = K.x9 + rd (K.x10 + ((rd (l.x11 + 16#64) + r 4#5) <<< 5)) * 72#64 := by
    rw [er]; rv
  have hl12 : Live r12 l := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [er]; rv; assumption)
  have sp := sp65_lands h12 L hl12
  rw [e8, e16] at sp
  have kk : Keep r r12 := by
    rw [er]
    exact ((((((((Keeps.refl _ r).upd 7#5 (by decide) _).upd 16#5 (by decide) _).upd 16#5 (by decide) _).upd 16#5
      (by decide) _).upd 8#5 (by decide) _).upd 8#5 (by decide) _).upd 16#5 (by decide) _).upd 17#5 (by decide) _).upd
      16#5 (by decide) _
  unfold spCont
  simp only [out, ite_false]
  refine Lands.pre ?_ kk sp
  exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans (g10.trans
    (g11.trans g12))))))))))

theorem pre_pre (a b : List MEv) (x : List MEv × Out) : pre a (pre b x) = pre (a ++ b) x := by
  simp only [pre, List.append_assoc]

/-- A progressive bit list: chunk `step / 256`, the path goes inside a bit. -/
theorem spBits_lands (h : St C 3068 r p s) (L : Linked C.base C.sha C.mem) {l : Lp} (hl : Live r l) :
    Lands C r s (spBits (r 4#5) l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨t1, g1, h1⟩ := step_ubfm h L c3068 (by decide) (by decide)
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c3072 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_mov h2 L c3076 (by decide) (by decide)
  obtain ⟨t4, g4, h4⟩ := step_b (o' := 3132) h3 L c3080 (by decide)
  have sp := sp65_lands h4 L (l := { l with x3 := 1#64 })
    (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rv; first | assumption | rfl))
  rva at sp
  rw [ubfm_lsr8, l11] at sp
  unfold spBits
  refine Lands.pre (g1.trans (g2.trans (g3.trans g4))) ?_ sp
  exact (((Keeps.refl _ r).upd 8#5 (by decide) _).upd 3#5 (by decide) _).upd 16#5 (by decide) _

/-- A progressive list: the packed chunk of a basic element, or the index of a composite one. -/
theorem spList_lands (h : St C 3084 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (spList K rd (r 4#5) l).1) :
    Lands C r s (spList K rd (r 4#5) l) := by
  obtain ⟨l1, l3, l11, l14, l15⟩ := hl
  obtain ⟨k9, k10, k12, k13⟩ := hk
  have a16 := ok.at 3084 (l.x11 + 16#64) (by simp [spList, pre, R])
  have aen := ok.at 3096 (vecEn K rd l) (by simp [spList, pre, R])
  obtain ⟨t1, g1, h1⟩ := step_ldrOff h L c3084 (by decide) (by decide) (by rw [l11]; exact a16.2)
  simp only [l11, ← a16.1] at g1 h1
  obtain ⟨t2, g2, h2⟩ := step_movz h1 L c3088 (by decide)
  obtain ⟨t3, g3, h3⟩ := step_madd h2 L c3092 (by decide) (by decide) (by decide) (by decide)
  rva at h3; rw [k9, imm16_ext 72 (by decide)] at h3
  rw [show K.x9 + rd (l.x11 + 16#64) * 72#64 = vecEn K rd l from rfl] at h3
  obtain ⟨t4, g4, h4⟩ := step_ldrOff (off := 0#64) h3 L c3096 (by decide) (by decide)
    (by rv; rw [BitVec.add_zero]; exact aen.2)
  rva at g4 h4; simp only [BitVec.add_zero, ← aen.1] at g4 h4
  obtain ⟨t5, g5, h5⟩ := step_movz h4 L c3100 (by decide)
  obtain ⟨t6, g6, h6⟩ := step_cmpImm h5 L c3104 (by decide)
  rva at h6
  have k6 : Keeps temps r (upd (upd (upd (upd (upd r 16#5 (rd (l.x11 + 16#64))) 17#5 ((0x0048#16 : BitVec 16).zeroExtend 64))
      16#5 (vecEn K rd l)) 17#5 (rd (vecEn K rd l))) 7#5 ((0x0020#16 : BitVec 16).zeroExtend 64)) :=
    ((((((Keeps.refl _ r).upd 16#5 (by decide) _).upd 17#5 (by decide) _).upd 16#5 (by decide) _).upd 17#5
      (by decide) _).upd 7#5 (by decide) _)
  simp only [spList]
  by_cases basic : (rd (vecEn K rd l)).toNat ≤ 2
  · have asz := ok.at 3112 (vecEn K rd l + 24#64) (by simp [spList, spSz, basic, pre, R])
    obtain ⟨t7, g7, h7⟩ := step_bcond_no h6 L c3108 (by rw [cond_hi, imm_ext 2 (by decide)]; simpa using basic)
    obtain ⟨t8, g8, h8⟩ := step_ldrOff h7 L c3112 (by decide) (by decide) (by rv; exact asz.2)
    rva at g8 h8; simp only [← asz.1] at g8 h8
    obtain ⟨t9, r9, p9, g9, h9, k9', e8⟩ := blk63 h8 L
    have sp := sp65_lands h9 L (l := l) (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [k9'.read _ (by decide)]; rv; assumption))
    rw [k9'.read 16#5 (by decide), e8] at sp
    rva at sp
    simp only [spSz, basic, ite_true]
    refine Lands.pre ?_ (((k6.upd 7#5 (by decide) _)).trans (k9'.mono (T := temps) (by decide))) sp
    simp only [evs_append]
    exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans g9)))))))
  · obtain ⟨t7, g7, h7⟩ := step_bcond_yes (o' := 3116) h6 L c3108
      (by rw [cond_hi, imm_ext 2 (by decide)]; simp only [decide_eq_true_eq]; have : (2#64 : BitVec 64).toNat = 2 := rfl; omega) (by decide)
    obtain ⟨t9, r9, p9, g9, h9, k9', e8⟩ := blk63 h7 L
    have sp := sp65_lands h9 L (l := l) (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [k9'.read _ (by decide)]; rv; assumption))
    rw [k9'.read 16#5 (by decide), e8] at sp
    rva at sp
    rw [imm16_ext 32 (by decide)] at sp
    simp only [spSz, basic, ite_false]
    refine Lands.pre ?_ (k6.trans (k9'.mono (T := temps) (by decide))) sp
    simp only [evs_append, List.append_nil]
    exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g9))))))

/-- A position step in a node with `chunks` = `SSZ_CHUNKS_SPINE`. -/
theorem spinePath_lands (h : St C 3004 r p s) (L : Linked C.base C.sha C.mem) {K : Kc} {l : Lp}
    {rd : BitVec 64 → BitVec 64} (hl : Live r l) (hk : KOk r K)
    (ok : RdOk C rd (spinePath K rd (r 4#5) (r 5#5) l).1) :
    Lands C r s (spinePath K rd (r 4#5) (r 5#5) l) := by
  unfold spinePath at ok ⊢
  obtain ⟨t1, g1, h1⟩ := step_cmpImm h L c3004 (by decide)
  by_cases e9 : r 5#5 = 9#64
  · obtain ⟨t2, g2, h2⟩ := step_bcond_no h1 L c3008 (by rw [cond_ne, e9]; decide)
    simp only [e9, ite_true] at ok ⊢
    exact Lands.pre (e := Ps [3004, 3008]) (g1.trans g2) (Keeps.refl _ r) (spCont_lands h2 L hl hk ok.right)
  · obtain ⟨t2, g2, h2⟩ := step_bcond_yes (o' := 3060) h1 L c3008 (by rw [cond_ne]; simpa using e9) (by decide)
    simp only [e9, ite_false] at ok ⊢
    obtain ⟨t3, g3, h3⟩ := step_cmpImm h2 L c3060 (by decide)
    by_cases e6 : r 5#5 = 6#64
    · obtain ⟨t4, g4, h4⟩ := step_bcond_no h3 L c3064 (by rw [cond_ne, e6]; decide)
      simp only [e6, ite_true]
      have b := spBits_lands h4 L hl
      rw [pre_pre]
      exact Lands.pre (e := Ps [3004, 3008, 3060, 3064]) (g1.trans (g2.trans (g3.trans g4))) (Keeps.refl _ r) b
    · obtain ⟨t4, g4, h4⟩ := step_bcond_yes (o' := 3084) h3 L c3064 (by rw [cond_ne]; simpa using e6) (by decide)
      simp only [e6, ite_false] at ok ⊢
      have b := spList_lands h4 L hl hk ok.right.right
      rw [pre_pre]
      exact Lands.pre (e := Ps [3004, 3008, 3060, 3064]) (g1.trans (g2.trans (g3.trans g4))) (Keeps.refl _ r) b

end Ssz.ARM64.ssz_get_generalized_index
