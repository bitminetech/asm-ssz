import SszProofs.ARM64.ssz_get_generalized_index.Values
import SszProofs.Reference.GindexSpine

/-!
The spine placement of `ssz_get_generalized_index` (labels 65 to 69) on the model registers
against the spine turn of the node walk (`Reference.spineTurn`): the loop on `d` and `rem`
(`spLoop`) is `Reference.spineWalk`, and the registers `spVal` after the mixin bit, the `k + 1`
bits and the `d` low bits stand for `Reference.spineIndex` or for a lost top bit.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.Reference Ssz.Proofs.Reference.GindexArith Ssz.Proofs.Reference.GindexSpine

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## The loop on `d` and `rem` -/

theorem shl_one (d : Nat) (hd : d < 64) : shift64 1#64 .LSL d = BitVec.ofNat 64 (2 ^ d) := by
  have h := lsl_ofNat 1 d (by decide)
  have h2 : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hd
  rw [Nat.mod_eq_of_lt hd, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt h2] at h
  exact h

theorem shl_one_toNat (d : Nat) (hd : d < 64) : (shift64 1#64 .LSL d).toNat = 2 ^ d := by
  have h2 : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hd
  rw [shl_one d hd, bv_toNat _ h2]

theorem bv_sub_nat (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem spLoop_eq : ∀ (n rem d : Nat), d ≤ 64 → d % 2 = 0 → (64 - d) / 2 + 1 ≤ n → rem < 2 ^ 64 →
    (spLoop n (BitVec.ofNat 64 d) (BitVec.ofNat 64 rem)).2 =
      (BitVec.ofNat 64 (spineWalk rem d).2, BitVec.ofNat 64 (spineWalk rem d).1)
  | 0, rem, d, _, _, hn, _ => absurd hn (by omega)
  | n + 1, rem, d, hd, hev, hn, hr => by
    have hdt : (BitVec.ofNat 64 d).toNat = d := bv_toNat d (by omega)
    have hrt : (BitVec.ofNat 64 rem).toNat = rem := bv_toNat rem hr
    rw [spLoop]
    simp only [hdt]
    by_cases h1 : d < 64
    · rw [if_pos h1, shl_one_toNat d h1, hrt]
      by_cases h2 : 2 ^ d ≤ rem
      · rw [if_pos h2]
        have hsub : BitVec.ofNat 64 rem - shift64 1#64 .LSL d = BitVec.ofNat 64 (rem - 2 ^ d) := by
          rw [shl_one d h1]
          exact bv_sub_nat rem (2 ^ d) h2 hr
        have hadd : BitVec.ofNat 64 d + 2#64 = BitVec.ofNat 64 (d + 2) := bv_add d 2
        rw [hsub, hadd]
        have ih := spLoop_eq n (rem - 2 ^ d) (d + 2) (by omega) (by omega) (by omega)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr)
        rw [spineWalk, if_pos ⟨h1, h2⟩]
        exact ih
      · rw [if_neg h2]
        rw [spineWalk, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1]
      rw [spineWalk, if_neg (fun h => h1 h.1)]

/-! ## The relation of the registers -/

theorem rel_o {x : Nat} {o : Bool} {A : Nat} (h : Rel x o A) : o = decide (2 ^ 64 ≤ A) := by
  rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · rw [h1]; exact (decide_eq_true h2).symm

theorem rel_x {x : Nat} {o : Bool} {A : Nat} (h : Rel x o A) (ho : o = false) : x = A % 2 ^ 64 := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1
  · rw [h1] at ho; cases ho

theorem rel_unique {x y : Nat} {o o' : Bool} {A : Nat} (h : Rel x o A) (h' : Rel y o' A) :
    o = o' ∧ (o = false → x = y) := by
  have e := (rel_o h).trans (rel_o h').symm
  refine ⟨e, fun ho => ?_⟩
  have ho' : o' = false := by rw [← e]; exact ho
  rw [rel_x h ho, rel_x h' ho']

theorem rel_nstep2 {x : Nat} {o : Bool} {A : Nat} (h : Rel x o A) {c t : Nat} (hc : c < 2 ^ t) (ht : t ≤ 64) :
    Rel (nstep2 t c (x, o)).1 (nstep2 t c (x, o)).2 (A * 2 ^ t + c) := by
  have h2 := rel_shift x o A c t h hc ht
  unfold nstep2
  by_cases h0 : t = 0
  · simp only [h0, if_true] at h2 ⊢
    exact h2
  · simp only [h0, if_false] at h2 ⊢
    exact h2

theorem rel_spl (x1 x15 x8 : BitVec 64) (i : Nat) (o : Bool) (hi : i < 2 ^ 64) (h : MRel x1 x15 i o)
    (t leaf : Nat) (ht0 : t ≠ 0) (ht : t ≤ 64) (hl : leaf < 2 ^ 64) (h8 : x8 = BitVec.ofNat 64 leaf) :
    MRel (spl (BitVec.ofNat 64 t) x8 x1 x15).1 (spl (BitVec.ofNat 64 t) x8 x1 x15).2
      (nstep2 t leaf (i, o)).1 (nstep2 t leaf (i, o)).2 := by
  have h1 := rel_depth x1 x15 x8 i o hi h t leaf ht hl h8
  have hz : BitVec.ofNat 64 t ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [bv_toNat t (by omega)] at this
    simp at this
    omega
  have e : (t52 (BitVec.ofNat 64 t) x8 x1 x15).2 = spl (BitVec.ofNat 64 t) x8 x1 x15 := by
    unfold t52
    rw [if_neg hz]
    rfl
  rw [e] at h1
  exact h1

theorem or_ne_zero_left (x y : BitVec 64) (h : x ≠ 0#64) : x ||| y ≠ 0#64 := by
  intro e
  rw [BitVec.or_eq_zero_iff] at e
  exact h e.1

theorem or_one_ne_zero (x : BitVec 64) : x ||| 1#64 ≠ 0#64 := by
  intro e
  rw [BitVec.or_eq_zero_iff] at e
  exact absurd e.2 (by decide)

theorem bv_shr1 (d : Nat) (hd : d < 2 ^ 64) : BitVec.ofNat 64 d >>> 1 = BitVec.ofNat 64 (d / 2) := by
  have := bv_shr d 1 hd
  rw [Nat.pow_one] at this
  exact this

theorem spK_eq (d : Nat) (hd : d ≤ 64) :
    spK (BitVec.ofNat 64 d) = (BitVec.ofNat 64 (d / 2 + 1), BitVec.ofNat 64 ((2 ^ (d / 2) - 1) * 2)) := by
  have hk : d / 2 < 64 := by omega
  have hk2 : 2 ^ (d / 2) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have hk1 : 1 ≤ 2 ^ (d / 2) := Nat.one_le_two_pow
  have e1 : BitVec.ofNat 64 d >>> 1 = BitVec.ofNat 64 (d / 2) := bv_shr1 d (by omega)
  have e2 : (BitVec.ofNat 64 (d / 2)).toNat = d / 2 := bv_toNat _ (by omega)
  unfold spK
  rw [e1, e2, shl_one (d / 2) hk]
  have e3 : BitVec.ofNat 64 (2 ^ (d / 2)) - 1#64 = BitVec.ofNat 64 (2 ^ (d / 2) - 1) := bv_sub_nat _ 1 hk1 hk2
  have e4 : BitVec.ofNat 64 (d / 2) + 1#64 = BitVec.ofNat 64 (d / 2 + 1) := bv_add _ 1
  rw [e3, e4, bv_shl, Nat.pow_one]

theorem spineIndex_eq (A c : Nat) (rem0 d0 : Nat) (hw : spineWalk c 0 = (rem0, d0)) :
    spineIndex A c = (A * 2 * 2 ^ (d0 / 2 + 1) + (2 ^ (d0 / 2) - 1) * 2) * 2 ^ d0 + rem0 := by
  unfold spineIndex spineAppend
  simp only [hw]
  obtain ⟨Y, hY⟩ : ∃ Y, 2 ^ (d0 / 2) = Y + 1 := ⟨2 ^ (d0 / 2) - 1, by have := Nat.one_le_two_pow (n := d0 / 2); omega⟩
  rw [Nat.pow_succ, hY]
  simp only [Nat.add_sub_cancel]
  ring

theorem nstep1_lt (b : Bool) (i : Nat) (o : Bool) (hi : i < 2 ^ 64) : (nstep1 b i o).1 < 2 ^ 64 := by
  cases b
  · exact hi
  · exact Nat.mod_lt _ (by decide)

theorem nstep2_lt (t leaf : Nat) (io : Nat × Bool) (hi : io.1 < 2 ^ 64) (hl : leaf < 2 ^ 64) :
    (nstep2 t leaf io).1 < 2 ^ 64 := by
  unfold nstep2
  by_cases h : t = 0
  · rw [if_pos h]; exact hi
  · rw [if_neg h]; exact Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) hl

theorem spineTurn_index_over (st : GState) (c next : Nat) (pk : Bool) (h : (spineTurn st c next pk).over = true) :
    (spineTurn st c next pk).index = st.index := by
  unfold spineTurn at h ⊢
  by_cases h1 : st.over = true
  · rw [if_pos h1]
  · rw [if_neg h1] at h ⊢
    by_cases h2 : Nat.log2 st.index + 1 + spineAdded c ≤ 64
    · rw [if_pos h2] at h
      simp at h
    · rw [if_neg h2]

/-- The spine placement against the walk's spine turn. -/
theorem spVal_rel (st : GState) (A : Nat) (hA : 1 ≤ A) (hrel : Rel st.index st.over A)
    {x1 x15 x8 : BitVec 64} (h : MRel x1 x15 st.index st.over) (hidx : st.index < 2 ^ 64)
    (c next : Nat) (pk : Bool) (hc : c < 2 ^ 64) (h8 : x8 = BitVec.ofNat 64 c) :
    MRel (spVal x8 x1 x15).1 (spVal x8 x1 x15).2 (spineTurn st c next pk).index (spineTurn st c next pk).over ∧
      (spineTurn st c next pk).index < 2 ^ 64 := by
  obtain ⟨rem0, d0, hw⟩ : ∃ r d, spineWalk c 0 = (r, d) := ⟨_, _, rfl⟩
  have hspec := spineWalk_rem_lt hc
  rw [hw] at hspec
  obtain ⟨hrem, hd64, hev⟩ := hspec
  have hlp := spLoop_eq 33 c 0 (by omega) (by omega) (by omega) hc
  simp only [hw] at hlp
  simp only [spVal, h8, hlp]
  -- the exact index along the chain of splices
  have hk1 : 1 ≤ 2 ^ (d0 / 2) := Nat.one_le_two_pow
  have hleaf1 : (2 ^ (d0 / 2) - 1) * 2 < 2 ^ (d0 / 2 + 1) := by
    rw [Nat.pow_succ]; omega
  have hleaf64 : (2 ^ (d0 / 2) - 1) * 2 < 2 ^ 64 := by
    have : 2 ^ (d0 / 2 + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hk64 : d0 / 2 + 1 ≤ 64 := by omega
  have r1 := rel_double st.index st.over A hrel
  have r2 := rel_nstep2 r1 hleaf1 hk64
  have r3raw := rel_nstep2 r2 hrem hd64
  have hI := spineIndex_eq A c rem0 d0 hw
  have r3 := r3raw
  rw [← hI] at r3
  have rs := rel_spine st A c next pk hA hrel hc
  rw [cat_spine hA hc] at rs
  obtain ⟨hov, hix⟩ := rel_unique rs r3
  -- the index fits
  have hres : (spineTurn st c next pk).index < 2 ^ 64 := by
    by_cases ho : (spineTurn st c next pk).over = false
    · rw [rel_x rs ho]; exact Nat.mod_lt _ (by decide)
    · have ho' : (spineTurn st c next pk).over = true := by simpa using ho
      rw [spineTurn_index_over st c next pk ho']; exact hidx
  refine ⟨?_, hres⟩
  -- the machine side
  have h1 := rel_list x1 x15 st.index st.over hidx h true
  simp only [t51, nstep1, ite_true] at h1
  have hi1 : st.index * 2 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hB := rel_spl _ _ (BitVec.ofNat 64 ((2 ^ (d0 / 2) - 1) * 2)) (st.index * 2 % 2 ^ 64)
    (st.over || decide (2 ^ 63 ≤ st.index)) hi1 h1 (d0 / 2 + 1) ((2 ^ (d0 / 2) - 1) * 2) (by omega) hk64
    hleaf64 rfl
  have hio2 := nstep2_lt (d0 / 2 + 1) ((2 ^ (d0 / 2) - 1) * 2) (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))
    hi1 hleaf64
  have hd0t : (BitVec.ofNat 64 d0).toNat = d0 := bv_toNat d0 (by omega)
  simp only [spB, spK_eq d0 hd64]
  -- finish: from the machine's relation at the chain's end to the walk's turn
  have fin : ∀ {X1 X15 : BitVec 64},
      MRel X1 X15 (nstep2 d0 rem0 ((nstep2 (d0 / 2 + 1) ((2 ^ (d0 / 2) - 1) * 2)
          (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))).1,
        (nstep2 (d0 / 2 + 1) ((2 ^ (d0 / 2) - 1) * 2)
          (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))).2)).1
        (nstep2 d0 rem0 ((nstep2 (d0 / 2 + 1) ((2 ^ (d0 / 2) - 1) * 2)
          (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))).1,
        (nstep2 (d0 / 2 + 1) ((2 ^ (d0 / 2) - 1) * 2)
          (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))).2)).2 →
      MRel X1 X15 (spineTurn st c next pk).index (spineTurn st c next pk).over := by
    intro X1 X15 hm
    obtain ⟨m1, m2⟩ := hm
    refine ⟨?_, fun hf => ?_⟩
    · rw [hov]; exact m1
    · rw [hix hf]; exact m2 (by rw [← hov]; exact hf)
  by_cases hd0 : d0 = 0
  · subst hd0
    have e : nstep2 0 rem0 ((nstep2 (0 / 2 + 1) ((2 ^ (0 / 2) - 1) * 2)
          (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))).1,
        (nstep2 (0 / 2 + 1) ((2 ^ (0 / 2) - 1) * 2)
          (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))).2) =
        ((nstep2 (0 / 2 + 1) ((2 ^ (0 / 2) - 1) * 2)
          (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))).1,
        (nstep2 (0 / 2 + 1) ((2 ^ (0 / 2) - 1) * 2)
          (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))).2) := by
      unfold nstep2; rw [if_pos rfl]
    have hz : spD (BitVec.ofNat 64 0) (BitVec.ofNat 64 rem0)
        (spl (BitVec.ofNat 64 (0 / 2 + 1)) (BitVec.ofNat 64 ((2 ^ (0 / 2) - 1) * 2)) (x1 ||| shift64 x15 .LSR 63) (x15 <<< 1)).1
        (spl (BitVec.ofNat 64 (0 / 2 + 1)) (BitVec.ofNat 64 ((2 ^ (0 / 2) - 1) * 2)) (x1 ||| shift64 x15 .LSR 63) (x15 <<< 1)).2 =
        ([P 3236], (spl (BitVec.ofNat 64 (0 / 2 + 1)) (BitVec.ofNat 64 ((2 ^ (0 / 2) - 1) * 2)) (x1 ||| shift64 x15 .LSR 63) (x15 <<< 1)).1,
          (spl (BitVec.ofNat 64 (0 / 2 + 1)) (BitVec.ofNat 64 ((2 ^ (0 / 2) - 1) * 2)) (x1 ||| shift64 x15 .LSR 63) (x15 <<< 1)).2) := by
      unfold spD; rw [if_pos rfl]
    rw [hz]
    apply fin
    rw [e]
    exact hB
  · by_cases hd64' : d0 = 64
    · subst hd64'
      have hz : ∀ y1 y15 : BitVec 64, spD (BitVec.ofNat 64 64) (BitVec.ofNat 64 rem0) y1 y15 =
          (Ps [3236, 3240, 3244, 3248, 3252, 3256], y1 ||| 1#64, y15) := by
        intro y1 y15
        have hn0 : BitVec.ofNat 64 64 ≠ 0#64 := by decide
        have hn1 : ¬ (BitVec.ofNat 64 64).toNat < 64 := by
          rw [bv_toNat 64 (by decide)]; omega
        unfold spD
        rw [if_neg hn0, if_neg hn1]
      rw [hz]
      -- the exact index is large, so the walk's flag is set
      have hV : 0 < A * 2 * 2 ^ (64 / 2 + 1) + (2 ^ (64 / 2) - 1) * 2 := by
        have h1 : 0 < A * 2 := by omega
        have h2 := Nat.mul_pos h1 (Nat.two_pow_pos (64 / 2 + 1))
        exact Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)
      have hbig : 2 ^ 64 ≤ spineIndex A c := by
        rw [hI]
        exact Nat.le_trans (Nat.le_mul_of_pos_left (2 ^ 64) hV) (Nat.le_add_right _ _)
      have hovt : (spineTurn st c next pk).over = true := by
        rw [hov, rel_o r3, decide_eq_true hbig]
      refine ⟨?_, fun hf => ?_⟩
      · rw [hovt]
        simp only [Bool.true_eq_false, iff_false]
        exact or_one_ne_zero _
      · rw [hovt] at hf; cases hf
    · have hn0 : BitVec.ofNat 64 d0 ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [hd0t] at this
        simp at this
        omega
      have hn1 : (BitVec.ofNat 64 d0).toNat < 64 := by rw [hd0t]; omega
      have hz : ∀ y1 y15 : BitVec 64, spD (BitVec.ofNat 64 d0) (BitVec.ofNat 64 rem0) y1 y15 =
          (Ps [3236, 3240, 3244, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288],
            spl (BitVec.ofNat 64 d0) (BitVec.ofNat 64 rem0) y1 y15) := by
        intro y1 y15
        unfold spD
        rw [if_neg hn0, if_pos hn1]
      rw [hz]
      have hB2 := rel_spl _ _ (BitVec.ofNat 64 rem0) _ _ hio2 hB d0 rem0 hd0 hd64
        (Nat.lt_of_lt_of_le hrem (Nat.pow_le_pow_right (by decide) hd64)) rfl
      apply fin
      exact hB2

end Ssz.ARM64.ssz_get_generalized_index
