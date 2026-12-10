import SszProofs.RISCV64.ssz_get_generalized_index.Spine

/-! The spine placement of a leaf of a progressive node (labels `62:` to `68:`).

The registers hold a 64 bit value, and the overflow flag in s2 collects every top bit that
falls out of a shift. The proof follows the TRUE value `t` (a natural number): the register a0
holds `t` modulo 2^64 (`BitVec.ofNat 64 t`) and s2 holds `o || 2^64 ≤ t`, where `o` is the
overflow flag at the start. One pushed bit `b` takes `t` to `2 t + b`. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ## Arithmetic -/

theorem ltu_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a < b) :
    Branch.ltu.taken (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp [Branch.taken, BitVec.ult, toNat_of ha, toNat_of hb, h]

theorem ltu_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) :
    Branch.ltu.taken (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp [Branch.taken, BitVec.ult, toNat_of ha, toNat_of hb]; omega

theorem sll_one {d : Nat} (hd : d < 64) :
    Alu.sll.eval (BitVec.ofNat 64 1) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (2 ^ d) := by
  show BitVec.ofNat 64 1 <<< ((BitVec.ofNat 64 d).setWidth 6).toNat = _
  have hs : ((BitVec.ofNat 64 d).setWidth 6).toNat = d := by
    rw [BitVec.toNat_setWidth, toNat_of (by omega)]; omega
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_of (show 1 < 2 ^ 64 by norm_num), BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.one_mul]

theorem srl_var {r j : Nat} (hr : r < 2 ^ 64) (hj : j < 64) :
    Alu.srl.eval (BitVec.ofNat 64 r) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (r / 2 ^ j) := by
  show BitVec.ofNat 64 r >>> ((BitVec.ofNat 64 j).setWidth 6).toNat = _
  have hs : ((BitVec.ofNat 64 j).setWidth 6).toNat = j := by
    rw [BitVec.toNat_setWidth, toNat_of (by omega)]; omega
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_of hr, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have : r / 2 ^ j < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hr
  exact (Nat.mod_eq_of_lt this).symm

theorem sub_val {a b : Nat} (ha : a < 2 ^ 64) (hba : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem bv_add2 (d : Nat) : BitVec.ofNat 64 d + 0x2 = BitVec.ofNat 64 (d + 2) := by
  rw [BitVec.ofNat_add]; rfl

theorem and1 (x : Nat) : BitVec.ofNat 64 x &&& 0x1 = BitVec.ofNat 64 (x % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (0x1 : Addr).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  omega

theorem ofNat_mod' (t : Nat) : BitVec.ofNat 64 (t % 2 ^ 64) = BitVec.ofNat 64 t := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem top_bit' (t : Nat) :
    BitVec.ofNat 64 t >>> (63 : BitVec 6).toNat = b2 (decide (2 ^ 63 ≤ t % 2 ^ 64)) := by
  rw [← ofNat_mod' t]; exact top_bit (Nat.mod_lt _ (by decide))

theorem dbl' (t : Nat) : BitVec.ofNat 64 t <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * t) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 6).toNat = 1 := rfl
  rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem dbl1' (t : Nat) : BitVec.ofNat 64 t <<< (1 : BitVec 6).toNat + 0x1 = BitVec.ofNat 64 (2 * t + 1) := by
  rw [dbl', bv_succ]

theorem dbl_or' (t b : Nat) (hb : b < 2) :
    (BitVec.ofNat 64 t <<< (1 : BitVec 6).toNat) ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (2 * t + b) := by
  rw [dbl']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hb' : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  rw [hb']
  have e : 2 * t % 2 ^ 64 = 2 ^ 1 * (t % 2 ^ 63) := by omega
  have e2 : (2 * t + b) % 2 ^ 64 = 2 ^ 1 * (t % 2 ^ 63) + b := by omega
  rw [e, e2, ← Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega)]

theorem flag_core (t b : Nat) (hb : b < 2) :
    (decide (2 ^ 64 ≤ t) || decide (2 ^ 63 ≤ t % 2 ^ 64)) = decide (2 ^ 64 ≤ 2 * t + b) := by
  by_cases h1 : 2 ^ 64 ≤ t
  · have h3 : 2 ^ 64 ≤ 2 * t + b := by omega
    rw [decide_eq_true h1, decide_eq_true h3] <;> rfl
  · by_cases h2 : 2 ^ 63 ≤ t % 2 ^ 64
    · have h3 : 2 ^ 64 ≤ 2 * t + b := by omega
      rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3] <;> rfl
    · have h3 : ¬ 2 ^ 64 ≤ 2 * t + b := by omega
      rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3] <;> rfl

theorem flag_dbl (o : Bool) (t b : Nat) (hb : b < 2) :
    b2 (o || decide (2 ^ 64 ≤ t)) ||| b2 (decide (2 ^ 63 ≤ t % 2 ^ 64)) =
      b2 (o || decide (2 ^ 64 ≤ 2 * t + b)) := by
  rw [b2_or, Bool.or_assoc, flag_core t b hb]

theorem dbl_flag0 (o : Bool) (x : Nat) :
    (o || decide (2 ^ 63 ≤ x)) = (o || decide (2 ^ 64 ≤ 2 * x)) := by
  have h : (2 ^ 63 ≤ x) ↔ (2 ^ 64 ≤ 2 * x) := by omega
  by_cases h1 : 2 ^ 63 ≤ x
  · have h2 := h.mp h1
    rw [decide_eq_true h1, decide_eq_true h2]
  · have h2 : ¬ 2 ^ 64 ≤ 2 * x := fun hh => h1 (h.mpr hh)
    rw [decide_eq_false h1, decide_eq_false h2]

theorem dec_val (j : Nat) (hj : j + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff = BitVec.ofNat 64 j := by
  rw [minus_one (Nat.succ_ne_zero j) hj, Nat.succ_sub_one]

theorem walk_go {rem d : Nat} (h : d < 64 ∧ 2 ^ d ≤ rem) :
    spineWalk rem d = spineWalk (rem - 2 ^ d) (d + 2) := by
  rw [spineWalk, if_pos h]

theorem walk_stop {rem d : Nat} (h : ¬ (d < 64 ∧ 2 ^ d ≤ rem)) : spineWalk rem d = (rem, d) := by
  rw [spineWalk, if_neg h]

theorem walk_ge : ∀ (rem d : Nat), d ≤ (spineWalk rem d).2 := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro d
    by_cases h : d < 64 ∧ 2 ^ d ≤ rem
    · rw [walk_go h]
      have := Nat.two_pow_pos d
      have := ih (rem - 2 ^ d) (by omega) (d + 2)
      omega
    · simp [walk_stop h]

/-- The ones of the spine: each pushes a one bit. -/
def onesRun : Nat → Nat → Nat
  | t, 0 => t
  | t, j + 1 => onesRun (2 * t + 1) j

/-- The remainder: each step pushes the next bit of `rem`, high bit first. -/
def bitsRun : Nat → Nat → Nat → Nat
  | t, _, 0 => t
  | t, rem, j + 1 => bitsRun (2 * t + rem / 2 ^ j % 2) rem j

theorem onesRun_eq : ∀ (j t : Nat), onesRun t j = t * 2 ^ j + (2 ^ j - 1) := by
  intro j
  induction j with
  | zero => intro t; simp [onesRun]
  | succ j ih =>
    intro t
    rw [onesRun, ih]
    have h1 := Nat.two_pow_pos j
    have e : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    rw [e]
    have e2 : (2 * t + 1) * 2 ^ j = t * (2 * 2 ^ j) + 2 ^ j := by ring
    rw [e2]
    omega

theorem bitsRun_eq : ∀ (j t rem : Nat), bitsRun t rem j = t * 2 ^ j + rem % 2 ^ j := by
  intro j
  induction j with
  | zero => intro t rem; simp [bitsRun]; omega
  | succ j ih =>
    intro t rem
    rw [bitsRun, ih, Nat.mod_pow_succ (x := rem) (b := 2) (k := j)]
    ring

/-! ## The registers -/

/-- The registers of the placement: the true value `t` of the index (in a0) and the flag (in s2),
the next node address in a1, the packed flag in a3, and the `extra` registers. -/
def vA (P : Pub) (k nxt : Nat) (pk : Bool) (t : Nat) (o : Bool) (extra : List (Nat × Addr)) : Regs :=
  vw P k ([(10, BitVec.ofNat 64 t), (18, b2 (o || decide (2 ^ 64 ≤ t))), (11, naddr P nxt), (13, b2 pk)] ++ extra)

/-- `62:` to `63:`: the index shifts for the mixed in word; d := 0; the rest := the leaf. -/
theorem place_pre (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt : Nat) (hx : st.index < 2 ^ 64) :
    RunB P 0xa60 (view62 P k st pk leaf nxt) 0xa6e
      (vA P k nxt pk (2 * st.index) st.over [(19, BitVec.ofNat 64 0), (20, BitVec.ofNat 64 leaf)]) 5 := by
  have h : RunB P 0xa60 (view62 P k st pk leaf nxt) 0xa6e (vw P k [(19, 0), (20, BitVec.ofNat 64 leaf),
      (10, BitVec.ofNat 64 st.index <<< (1 : BitVec 6).toNat),
      (18, b2 st.over ||| BitVec.ofNat 64 st.index >>> (63 : BitVec 6).toNat),
      (11, naddr P nxt), (13, b2 pk)]) 5 :=
    RunB.of (Run.weaken (
      (srliR (R := view62 P k st pk leaf nxt) at_1d0 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (orR at_1d4 (by img) (by decide) rfl (by decide) rfl rfl)
      |>.trans (slliR at_1d8 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (addiR at_1da (by img) (by decide) rfl (by decide) rfl)
      |>.trans (mvR at_1dc (by img) (by decide) rfl (by decide) rfl)) (by unfold view62 vw; wk)) (le_refl _)
  rw [dbl', top_bit hx, b2_or, dbl_flag0] at h
  refine h.weaken ?_
  unfold vA vw
  wk

/-- One turn of the loop at `63:` that goes on. -/
theorem walk_step (P : Pub) (k nxt : Nat) (pk : Bool) (t : Nat) (o : Bool) (d rem : Nat)
    (hd : d < 64) (hle : 2 ^ d ≤ rem) (hrem : rem < 2 ^ 64) :
    RunB P 0xa6e (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) 0xa6e
      (vA P k nxt pk t o [(19, BitVec.ofNat 64 (d + 2)), (20, BitVec.ofNat 64 (rem - 2 ^ d))]) 8 := by
  have p2 : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hd
  have h : RunB P 0xa6e (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) 0xa6e
      (vw P k [(19, BitVec.ofNat 64 d + 0x2), (20, BitVec.ofNat 64 rem - BitVec.ofNat 64 (2 ^ d)),
        (10, BitVec.ofNat 64 t), (18, b2 (o || decide (2 ^ 64 ≤ t))), (11, naddr P nxt), (13, b2 pk)]) 8 :=
    RunB.of (Run.weaken (
      (addiR (R := vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) at_1de (by img)
        (by decide) rfl (by decide) rfl)
      |>.trans (brF (vx := BitVec.ofNat 64 d) (vy := BitVec.ofNat 64 64) at_1e2 (by img) (by decide) rfl rfl
        (geu_false (by omega) (by omega) hd))
      |>.trans (addiR at_1e6 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (aluR (vx := BitVec.ofNat 64 1) (vy := BitVec.ofNat 64 d) at_1e8 (by img) (by decide) rfl (by decide)
        rfl rfl)
      |>.trans (brF (vx := BitVec.ofNat 64 rem) (vy := BitVec.ofNat 64 (2 ^ d)) at_1ec (by img) (by decide) rfl
        (by rw [Function.update_self]; exact congrArg some (sll_one hd)) (ltu_false hrem p2 hle))
      |>.trans (subR (vx := BitVec.ofNat 64 rem) (vy := BitVec.ofNat 64 (2 ^ d)) at_1f0 (by img) (by decide) rfl
        (by decide) rfl (by rw [Function.update_self]; exact congrArg some (sll_one hd)))
      |>.trans (addiR at_1f4 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (jumpR at_1f6 (by img) (by decide) (by decide))) (by unfold vA vw; wk)) (le_refl _)
  rw [sub_val hrem hle, bv_add2] at h
  refine h.weaken ?_
  unfold vA vw
  wk

/-- The loop at `63:` ends because `d` is 64. -/
theorem walk_exit64 (P : Pub) (k nxt : Nat) (pk : Bool) (t : Nat) (o : Bool) (d rem : Nat) (hd : 64 ≤ d)
    (hd' : d < 2 ^ 64) :
    RunB P 0xa6e (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) 0xa88
      (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) 2 :=
  RunB.of (Run.weaken (
    (addiR (R := vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) at_1de (by img)
      (by decide) rfl (by decide) rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 d) (vy := BitVec.ofNat 64 64) at_1e2 (by img) (by decide) rfl rfl
      (geu_true hd' (by omega) hd) (by decide))) (by unfold vA vw; wk)) (le_refl _)

/-- The loop at `63:` ends because the rest is below `2^d`. -/
theorem walk_exit_lt (P : Pub) (k nxt : Nat) (pk : Bool) (t : Nat) (o : Bool) (d rem : Nat) (hd : d < 64)
    (hlt : rem < 2 ^ d) (hrem : rem < 2 ^ 64) :
    RunB P 0xa6e (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) 0xa88
      (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) 5 := by
  have p2 : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hd
  exact RunB.of (Run.weaken (
    (addiR (R := vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) at_1de (by img)
      (by decide) rfl (by decide) rfl)
    |>.trans (brF (vx := BitVec.ofNat 64 d) (vy := BitVec.ofNat 64 64) at_1e2 (by img) (by decide) rfl rfl
      (geu_false (by omega) (by omega) hd))
    |>.trans (addiR at_1e6 (by img) (by decide) rfl (by decide) rfl)
    |>.trans (aluR (vx := BitVec.ofNat 64 1) (vy := BitVec.ofNat 64 d) at_1e8 (by img) (by decide) rfl (by decide)
      rfl rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 rem) (vy := BitVec.ofNat 64 (2 ^ d)) at_1ec (by img) (by decide) rfl
      (by rw [Function.update_self]; exact congrArg some (sll_one hd)) (ltu_true hrem p2 hlt) (by decide)))
    (by unfold vA vw; wk)) (le_refl _)

/-- The loop at `63:`: the walk of `spineWalk`. -/
theorem walk_loop (P : Pub) (k nxt : Nat) (pk : Bool) (t : Nat) (o : Bool) :
    ∀ (rem d : Nat), rem < 2 ^ 64 → d ≤ 64 → d % 2 = 0 →
    RunB P 0xa6e (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) 0xa88
      (vA P k nxt pk t o [(19, BitVec.ofNat 64 (spineWalk rem d).2), (20, BitVec.ofNat 64 (spineWalk rem d).1)])
      (4 * ((spineWalk rem d).2 - d) + 5) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro d hrem hd hd2
    by_cases hgo : d < 64 ∧ 2 ^ d ≤ rem
    · obtain ⟨hd64, hle⟩ := hgo
      have hw := walk_go (rem := rem) (d := d) ⟨hd64, hle⟩
      have hpos := Nat.two_pow_pos d
      have ih' := ih (rem - 2 ^ d) (by omega) (d + 2) (by omega) (by omega) (by omega)
      have mono := walk_ge (rem - 2 ^ d) (d + 2)
      rw [hw]
      exact ((walk_step P k nxt pk t o d rem hd64 hle hrem).trans ih').mono (by omega)
    · rw [walk_stop hgo]
      by_cases h64 : d < 64
      · have hlt : rem < 2 ^ d := by
          by_contra hc
          exact hgo ⟨h64, by omega⟩
        exact (walk_exit_lt P k nxt pk t o d rem h64 hlt hrem).mono (by show 5 ≤ 4 * (d - d) + 5; omega)
      · exact (walk_exit64 P k nxt pk t o d rem (by omega) (by omega)).mono
          (by show 2 ≤ 4 * (d - d) + 5; omega)

/-- `64:`: the number of right turns `d / 2` into s6. -/
theorem place_k (P : Pub) (k nxt : Nat) (pk : Bool) (t : Nat) (o : Bool) (d rem : Nat) (hd : d ≤ 64) :
    RunB P 0xa88 (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) 0xa8c
      (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 (d / 2))]) 1 := by
  have h : RunB P 0xa88 (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) 0xa8c
      (vw P k [(22, BitVec.ofNat 64 d >>> (1 : BitVec 6).toNat), (19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem),
        (10, BitVec.ofNat 64 t), (18, b2 (o || decide (2 ^ 64 ≤ t))), (11, naddr P nxt), (13, b2 pk)]) 1 :=
    RunB.of (Run.weaken
      (srliR (R := vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem)]) at_1f8 (by img)
        (by decide) rfl (by decide) rfl) (by unfold vA vw; wk)) (le_refl _)
  rw [shr1 (y := d) (by omega)] at h
  refine h.weaken ?_
  unfold vA vw
  wk

/-- The loop at `65:`: `j` one bits. -/
theorem ones_loop (P : Pub) (k nxt : Nat) (pk : Bool) (o : Bool) (d rem : Nat) :
    ∀ (j t : Nat), j < 2 ^ 64 →
    RunB P 0xa8c (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 j)])
      0xaa0 (vA P k nxt pk (onesRun t j) o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 0)])
      (7 * j + 1) := by
  intro j
  induction j with
  | zero =>
    intro t hj
    exact RunB.of (Run.weaken (brT (vx := BitVec.ofNat 64 0) (vy := 0) at_1fc (by img) (by decide) rfl rfl (by decide)
      (by decide)) (by unfold vA vw; wk)) (by omega)
  | succ j ih =>
    intro t hj
    have h : RunB P 0xa8c
        (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 (j + 1))]) 0xa8c
        (vw P k [(22, BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff), (10, BitVec.ofNat 64 t <<< (1 : BitVec 6).toNat + 0x1),
          (18, b2 (o || decide (2 ^ 64 ≤ t)) ||| BitVec.ofNat 64 t >>> (63 : BitVec 6).toNat),
          (19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (11, naddr P nxt), (13, b2 pk)]) 7 :=
      RunB.of (Run.weaken (
        (brF (R := vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 (j + 1))])
          (vx := BitVec.ofNat 64 (j + 1)) (vy := 0) at_1fc (by img) (by decide) rfl rfl
          (by rw [show (0 : Addr) = BitVec.ofNat 64 0 from rfl, eq_tk hj (by decide)]; simp))
        |>.trans (srliR at_200 (by img) (by decide) rfl (by decide) rfl)
        |>.trans (orR at_204 (by img) (by decide) rfl (by decide) rfl rfl)
        |>.trans (slliR at_208 (by img) (by decide) rfl (by decide) rfl)
        |>.trans (addiR at_20a (by img) (by decide) rfl (by decide) rfl)
        |>.trans (addiR at_20c (by img) (by decide) rfl (by decide) rfl)
        |>.trans (jumpR at_20e (by img) (by decide) (by decide))) (by unfold vA vw; wk)) (le_refl _)
    rw [dec_val j hj, dbl1', top_bit', flag_dbl o t 1 (by decide)] at h
    have h' : RunB P 0xa8c
        (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 (j + 1))]) 0xa8c
        (vA P k nxt pk (2 * t + 1) o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 j)]) 7 := by
      refine h.weaken ?_
      unfold vA vw
      wk
    rw [onesRun]
    exact (h'.trans (ih (2 * t + 1) (by omega))).mono (by omega)

/-- `66:`: the zero bit; s6 := d. -/
theorem place_66 (P : Pub) (k nxt : Nat) (pk : Bool) (t : Nat) (o : Bool) (d rem : Nat) :
    RunB P 0xaa0 (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 0)])
      0xaac (vA P k nxt pk (2 * t) o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 d)]) 4 := by
  have h : RunB P 0xaa0 (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 0)])
      0xaac (vw P k [(22, BitVec.ofNat 64 d), (10, BitVec.ofNat 64 t <<< (1 : BitVec 6).toNat),
        (18, b2 (o || decide (2 ^ 64 ≤ t)) ||| BitVec.ofNat 64 t >>> (63 : BitVec 6).toNat),
        (19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (11, naddr P nxt), (13, b2 pk)]) 4 :=
    RunB.of (Run.weaken (
      (srliR (R := vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 0)])
        at_210 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (orR at_214 (by img) (by decide) rfl (by decide) rfl rfl)
      |>.trans (slliR at_218 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (mvR at_21a (by img) (by decide) rfl (by decide) rfl)) (by unfold vA vw; wk)) (le_refl _)
  rw [dbl', top_bit', flag_dbl o t 0 (by decide), Nat.add_zero] at h
  refine h.weaken ?_
  unfold vA vw
  wk

/-- The loop at `67:`: the `j` low bits of the rest, high bit first. -/
theorem bits_loop (P : Pub) (k nxt : Nat) (pk : Bool) (o : Bool) (d rem : Nat) (hrem : rem < 2 ^ 64) :
    ∀ (j t : Nat), j ≤ 64 →
    RunB P 0xaac (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 j)])
      0xaca (vA P k nxt pk (bitsRun t rem j) o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem),
        (22, BitVec.ofNat 64 0)]) (9 * j + 1) := by
  intro j
  induction j with
  | zero =>
    intro t hj
    exact RunB.of (Run.weaken (brT (vx := BitVec.ofNat 64 0) (vy := 0) at_21c (by img) (by decide) rfl rfl (by decide)
      (by decide)) (by unfold vA vw; wk)) (by omega)
  | succ j ih =>
    intro t hj
    have hj64 : j < 64 := by omega
    have hj1 : j + 1 < 2 ^ 64 := by omega
    have h : RunB P 0xaac
        (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 (j + 1))]) 0xaac
        (vw P k [(10, BitVec.ofNat 64 t <<< (1 : BitVec 6).toNat |||
            Alu.srl.eval (BitVec.ofNat 64 rem) (BitVec.ofNat 64 j) &&& 0x1),
          (18, b2 (o || decide (2 ^ 64 ≤ t)) ||| BitVec.ofNat 64 t >>> (63 : BitVec 6).toNat),
          (22, BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff),
          (19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (11, naddr P nxt), (13, b2 pk)]) 9 :=
      RunB.of (Run.weaken (
        (brF (R := vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 (j + 1))])
          (vx := BitVec.ofNat 64 (j + 1)) (vy := 0) at_21c (by img) (by decide) rfl rfl
          (by rw [show (0 : Addr) = BitVec.ofNat 64 0 from rfl, eq_tk hj1 (by decide)]; simp))
        |>.trans (addiR at_220 (by img) (by decide) rfl (by decide) rfl)
        |>.trans (aluR (vx := BitVec.ofNat 64 rem) (vy := BitVec.ofNat 64 j) at_222 (by img) (by decide) rfl (by decide)
          rfl (by rw [Function.update_self, dec_val j hj1]))
        |>.trans (andiR at_226 (by img) (by decide) rfl (by decide) rfl)
        |>.trans (srliR at_22a (by img) (by decide) rfl (by decide) rfl)
        |>.trans (orR at_22e (by img) (by decide) rfl (by decide) rfl rfl)
        |>.trans (slliR at_232 (by img) (by decide) rfl (by decide) rfl)
        |>.trans (orR at_234 (by img) (by decide) rfl (by decide) rfl rfl)
        |>.trans (jumpR at_238 (by img) (by decide) (by decide))) (by unfold vA vw; wk)) (le_refl _)
    rw [dec_val j hj1, srl_var hrem hj64, and1, dbl_or' t (rem / 2 ^ j % 2) (Nat.mod_lt _ (by decide)), top_bit',
      flag_dbl o t (rem / 2 ^ j % 2) (Nat.mod_lt _ (by decide))] at h
    have h' : RunB P 0xaac
        (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 (j + 1))]) 0xaac
        (vA P k nxt pk (2 * t + rem / 2 ^ j % 2) o
          [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 j)]) 9 := by
      refine h.weaken ?_
      unfold vA vw
      wk
    rw [bitsRun]
    exact (h'.trans (ih (2 * t + rem / 2 ^ j % 2) (by omega))).mono (by omega)

/-- `68:`: on to the next step of the path. -/
theorem place_end (P : Pub) (k nxt : Nat) (pk : Bool) (t : Nat) (o : Bool) (d rem : Nat) (hk : k + 1 < 2 ^ 64) :
    RunB P 0xaca (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 0)])
      0x8d4 (headR P (k + 1) ⟨nxt, t % 2 ^ 64, pk, o || decide (2 ^ 64 ≤ t)⟩) 3 := by
  have h : RunB P 0xaca
      (vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 0)]) 0x8d4
      (regsOf [(30, BitVec.ofNat 64 k + 0x1), (7, naddr P nxt), (10, BitVec.ofNat 64 t), (13, b2 pk),
        (18, b2 (o || decide (2 ^ 64 ≤ t))), (0, 0), (5, BitVec.ofNat 64 P.t0), (6, BitVec.ofNat 64 P.t1),
        (28, BitVec.ofNat 64 P.p0), (29, BitVec.ofNat 64 P.cnt)]) 3 :=
    RunB.of (Run.weaken (
      (mvR (R := vA P k nxt pk t o [(19, BitVec.ofNat 64 d), (20, BitVec.ofNat 64 rem), (22, BitVec.ofNat 64 0)])
        at_23a (by img) (by decide) rfl (by decide) rfl)
      |>.trans (addiR at_23c (by img) (by decide) rfl (by decide) rfl)
      |>.trans (jumpR at_23e (by img) (by decide) (by decide))) (by unfold vA vw; wk)) (le_refl _)
  rw [bv_succ, ← ofNat_mod' t] at h
  refine h.weaken ?_
  unfold headR vw
  wk

def placeBound : Nat := 1100

/-- The whole spine placement of a leaf: from `62:` to the head of the loop. -/
theorem place (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt : Nat) (hx : st.index < 2 ^ 64)
    (hl : leaf < 2 ^ 64) (hk : k + 1 < 2 ^ 64) :
    RunB P 0xa60 (view62 P k st pk leaf nxt) 0x8d4 (headR P (k + 1) (spineA st leaf nxt pk)) placeBound := by
  obtain ⟨hrl, hd64, hd2⟩ := spineWalk_rem_lt hl
  have h1 := place_pre P k st pk leaf nxt hx
  have h2 := walk_loop P k nxt pk (2 * st.index) st.over leaf 0 hl (by omega) (by omega)
  have h3 := place_k P k nxt pk (2 * st.index) st.over (spineWalk leaf 0).2 (spineWalk leaf 0).1 hd64
  have h4 := ones_loop P k nxt pk st.over (spineWalk leaf 0).2 (spineWalk leaf 0).1 ((spineWalk leaf 0).2 / 2)
    (2 * st.index) (by omega)
  have h5 := place_66 P k nxt pk (onesRun (2 * st.index) ((spineWalk leaf 0).2 / 2)) st.over (spineWalk leaf 0).2
    (spineWalk leaf 0).1
  have hr64 : (spineWalk leaf 0).1 < 2 ^ 64 :=
    lt_of_lt_of_le hrl (Nat.pow_le_pow_right (by norm_num) hd64)
  have h6 := bits_loop P k nxt pk st.over (spineWalk leaf 0).2 (spineWalk leaf 0).1 hr64
    (spineWalk leaf 0).2 (2 * onesRun (2 * st.index) ((spineWalk leaf 0).2 / 2)) hd64
  have h7 := place_end P k nxt pk (bitsRun (2 * onesRun (2 * st.index) ((spineWalk leaf 0).2 / 2))
    (spineWalk leaf 0).1 (spineWalk leaf 0).2) st.over (spineWalk leaf 0).2 (spineWalk leaf 0).1 hk
  have e : bitsRun (2 * onesRun (2 * st.index) ((spineWalk leaf 0).2 / 2)) (spineWalk leaf 0).1 (spineWalk leaf 0).2 =
      spineIndex st.index leaf := by
    rw [bitsRun_eq, onesRun_eq, Nat.mod_eq_of_lt hrl]
    unfold spineIndex spineAppend
    dsimp only
    ring
  have H := ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7)
  rw [e] at H
  exact H.mono (by unfold placeBound; omega)

end Ssz.RISCV64.GG
