import SszProofs.RISCV64.ssz_get_generalized_index.Body

/-! The length step (`SSZ_STEP_LENGTH`) of one loop turn. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 2000000

theorem RunB.congrR {P : Pub} {N N' : Nat} {R R' R'' : Regs} {c : Nat}
    (h : RunB P N R N' R' c) (e : R' = R'') : RunB P N R N' R'' c := e ▸ h

theorem bv_eq_iff {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 c ↔ a = c := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [toNat_of ha, toNat_of hc] at this
  · intro h; rw [h]

theorem eq_tk {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    Branch.eq.taken (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = decide (a = c) := by
  simp only [Branch.taken, beq_iff_eq]
  by_cases h : a = c
  · simp [h]
  · simp [h, (bv_eq_iff ha hc).not.mpr h]

theorem ne_tk {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    Branch.ne.taken (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = !decide (a = c) := by
  simp only [Branch.taken, bne, beq_iff_eq]
  by_cases h : a = c
  · simp [h]
  · simp [h, (bv_eq_iff ha hc).not.mpr h]

theorem len_index {x : Nat} (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< (1 : BitVec 6).toNat + 1 = BitVec.ofNat 64 (x * 2 % 2 ^ 64 + 1) := by
  apply BitVec.eq_of_toNat_eq
  have : (1 : BitVec 6).toNat = 1 := rfl
  rw [this, BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_of hx, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq, Nat.pow_one]
  have : (1 : BitVec 64).toNat = 1 := rfl
  rw [this]

theorem top_bit {x : Nat} (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> (63 : BitVec 6).toNat = b2 (decide (2 ^ 63 ≤ x)) := by
  apply BitVec.eq_of_toNat_eq
  have : (63 : BitVec 6).toNat = 63 := rfl
  rw [this, BitVec.toNat_ushiftRight, toNat_of hx, Nat.shiftRight_eq_div_pow]
  unfold b2
  by_cases h : 2 ^ 63 ≤ x
  · simp only [h, decide_true, if_true]; have : (1 : BitVec 64).toNat = 1 := rfl; rw [this]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; have : (0 : BitVec 64).toNat = 0 := rfl; rw [this]; omega

theorem b2_or (a b : Bool) : b2 a ||| b2 b = b2 (a || b) := by
  cases a <;> cases b <;> rfl

theorem bv_succ (k : Nat) : BitVec.ofNat 64 k + 0x1 = BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add]; rfl

theorem kind_lt (P : Pub) (st : GState) : kindOf P st < 2 ^ 64 := u64_lt _ _

theorem stepAt_lt (P : Pub) (k : Nat) : stepAt P k < 2 ^ 64 := u64_lt _ _

/-- `li s1, -1; bne a4, s1` with the length step: fall through to the kind dispatch. -/
theorem len_pre (P : Pub) (k : Nat) (st : GState) (hs : stepAt P k = stepLength) :
    RunB P 0x172e (viewK P k st) 0x1734 (viewK P k st) 2 :=
  RunB.of (Run.weaken ((addiR at_5e (by img) (by decide) rfl (by decide) rfl).trans
    (brF (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 stepLength) at_60 (by img) (by decide) rfl
      (by rw [Function.update_self]; rfl)
      (by rw [ne_tk (stepAt_lt P k) (by decide), hs]; rfl))) (by unfold viewK vw; wk)) (le_refl _)

/-- The kind dispatch of the length step: a list kind goes on to `2:`. -/
theorem len_list (P : Pub) (k : Nat) (st : GState) (hl : isListKind (kindOf P st) = true) :
    RunB P 0x1734 (viewK P k st) 0x1746 (viewK P k st) 6 := by
  have kl := kind_lt P st
  simp only [isListKind, Bool.or_eq_true, beq_iff_eq] at hl
  rcases hl with (h4 | h6) | h8
  · exact RunB.of (Run.weaken ((addiR at_64 (by img) (by decide) rfl (by decide) rfl).trans
      (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 4) at_66 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), h4]; rfl) (by decide))) (by unfold viewK vw; wk)) (by omega)
  · exact RunB.of (Run.weaken ((((addiR at_64 (by img) (by decide) rfl (by decide) rfl).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 4) at_66 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), h6]; rfl))).trans
      (addiR at_6a (by img) (by decide) rfl (by decide) rfl)).trans
      (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 6) at_6c (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), h6]; rfl) (by decide))) (by unfold viewK vw; wk)) (by omega)
  · exact RunB.of (Run.weaken ((((((addiR at_64 (by img) (by decide) rfl (by decide) rfl).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 4) at_66 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), h8]; rfl))).trans
      (addiR at_6a (by img) (by decide) rfl (by decide) rfl)).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 6) at_6c (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), h8]; rfl))).trans
      (addiR at_70 (by img) (by decide) rfl (by decide) rfl)).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 8) at_72 (by img) (by decide) rfl rfl
        (by rw [ne_tk kl (by decide), h8]; rfl))) (by unfold viewK vw; wk)) (by omega)

/-- A length step on a type that mixes in no length. -/
theorem len_nomix (P : Pub) (k : Nat) (st : GState) (hl : isListKind (kindOf P st) = false) :
    RunB P 0x1734 (viewK P k st) 0x1860 (regsOf [(10, BitVec.ofNat 64 19)]) 8 := by
  have kl := kind_lt P st
  simp only [isListKind, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hl
  obtain ⟨⟨h4, h6⟩, h8⟩ := hl
  simp only [kindByteList, kindBitList, kindList] at h4 h6 h8
  refine (RunB.of (c := 6) ((((((addiR at_64 (by img) (by decide) rfl (by decide) rfl).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 4) at_66 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide)]; simp [h4]))).trans
      (addiR at_6a (by img) (by decide) rfl (by decide) rfl)).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 6) at_6c (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide)]; simp [h6]))).trans
      (addiR at_70 (by img) (by decide) rfl (by decide) rfl)).trans
      (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 8) at_72 (by img) (by decide) rfl rfl
        (by rw [ne_tk kl (by decide)]; simp [h8]) (by decide))) (by omega)).trans
    (exit_at P (N := 0x184e) at_17e at_180 (by decide) (by decide) (by decide) rfl)

/-- `2:` when the length step is not the last step. -/
theorem len_notlast (P : Pub) (k : Nat) (st : GState) (hk : k + 1 < 2 ^ 64) (hc : P.cnt < 2 ^ 64)
    (hl : k + 1 ≠ P.cnt) :
    RunB P 0x1746 (viewK P k st) 0x1860 (regsOf [(10, BitVec.ofNat 64 20)]) 4 :=
  (RunB.of (c := 2) ((addiR at_76 (by img) (by decide) rfl (by decide) rfl).trans
    (brT (vx := BitVec.ofNat 64 (k + 1)) (vy := BitVec.ofNat 64 P.cnt) at_7a (by img) (by decide)
      (by rw [Function.update_self, bv_succ]) rfl (by rw [ne_tk hk hc, decide_eq_false hl]; rfl) (by decide))) (by omega)).trans
    (exit_at P (N := 0x1852) at_182 at_184 (by decide) (by decide) (by decide) rfl)

/-- `2:` on the last step: the right child, then `90:`. -/
theorem len_last (P : Pub) (k : Nat) (st : GState) (hk : k + 1 < 2 ^ 64) (hc : P.cnt < 2 ^ 64)
    (hx : st.index < 2 ^ 64) (hl : k + 1 = P.cnt) :
    RunB P 0x1746 (viewK P k st) 0x1840 (regsOf [(10, BitVec.ofNat 64 (st.index * 2 % 2 ^ 64 + 1)),
      (18, b2 (st.over || decide (2 ^ 63 ≤ st.index))), (0, 0)]) 7 := by
  have h : RunB P 0x1746 (viewK P k st) 0x1840 (regsOf [(10, BitVec.ofNat 64 st.index <<< (1 : BitVec 6).toNat + 0x1),
      (18, b2 st.over ||| BitVec.ofNat 64 st.index >>> (63 : BitVec 6).toNat), (0, 0)]) 7 :=
    RunB.of (Run.weaken ((((((addiR at_76 (by img) (by decide) rfl (by decide) rfl).trans
    (brF (vx := BitVec.ofNat 64 (k + 1)) (vy := BitVec.ofNat 64 P.cnt) at_7a (by img) (by decide)
      (by rw [Function.update_self, bv_succ]) rfl (by rw [ne_tk hk hc]; simp [hl]))).trans
    (srliR at_7e (by img) (by decide) rfl (by decide) rfl)).trans
    (orR at_82 (by img) (by decide) rfl (by decide) rfl rfl)).trans
    (slliR at_86 (by img) (by decide) rfl (by decide) rfl)).trans
    (addiR at_88 (by img) (by decide) rfl (by decide) rfl) |>.trans
    (jumpR at_8a (by img) (by decide) (by decide))) (by unfold viewK vw; wk)) (le_refl _)
  rw [len_index hx, top_bit hx, b2_or] at h
  exact h

end Ssz.RISCV64.GG
