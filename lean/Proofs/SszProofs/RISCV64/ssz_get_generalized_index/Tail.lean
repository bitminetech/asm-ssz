import SszProofs.RISCV64.ssz_get_generalized_index.Spine

/-! The end of one position step (`50:` to the loop head): the list shift, the depth
shift with the overflow checks, and the move to the next node. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 4000000

def viewL (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt i1 : Nat) (o1 : Bool) : Regs :=
  vw P k [(11, naddr P nxt), (31, BitVec.ofNat 64 leaf), (13, b2 pk),
    (16, BitVec.ofNat 64 (bitlen (chunksOf P st - 1))), (10, BitVec.ofNat 64 i1), (18, b2 o1)]

theorem dbl {x : Nat} (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (x * 2 % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have : (1 : BitVec 6).toNat = 1 := rfl
  rw [this, BitVec.toNat_shiftLeft, toNat_of hx, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_mod]

theorem list_shift (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt : Nat) (hx : st.index < 2 ^ 64)
    (hl : isListKind (kindOf P st) = true) :
    RunB P 0x9f4 (view50 P k st pk leaf nxt (dN P st)) 0x9fe
      (viewL P k st pk leaf nxt (st.index * 2 % 2 ^ 64) (st.over || decide (2 ^ 63 ≤ st.index))) 3 := by
  have h : RunB P 0x9f4 (view50 P k st pk leaf nxt (dN P st)) 0x9fe (vw P k [(11, naddr P nxt), (31, BitVec.ofNat 64 leaf),
      (13, b2 pk), (16, BitVec.ofNat 64 (bitlen (chunksOf P st - 1))),
      (10, BitVec.ofNat 64 st.index <<< (1 : BitVec 6).toNat),
      (18, b2 st.over ||| BitVec.ofNat 64 st.index >>> (63 : BitVec 6).toNat)]) 3 :=
    RunB.of (Run.weaken (((srliR at_164 (by img) (by decide) rfl (by decide) rfl).trans
      (orR at_168 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (slliR at_16c (by img) (by decide) rfl (by decide) rfl)) (by unfold view50 vw; wk)) (le_refl _)
  rw [dbl hx, top_bit hx, b2_or] at h
  exact h

theorem list_part (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt : Nat) (hx : st.index < 2 ^ 64) :
    RunB P 0x9e2 (view50 P k st pk leaf nxt (dN P st)) 0x9fe
      (viewL P k st pk leaf nxt
        (if isListKind (kindOf P st) then st.index * 2 % 2 ^ 64 else st.index)
        (if isListKind (kindOf P st) then st.over || decide (2 ^ 63 ≤ st.index) else st.over)) 9 := by
  have kl := kind_lt P st
  by_cases hl : isListKind (kindOf P st) = true
  · simp only [hl, if_true]
    have hl' := hl
    simp only [isListKind, Bool.or_eq_true, beq_iff_eq, kindByteList, kindBitList, kindList] at hl'
    rcases hl' with (h4 | h6) | h8
    · refine (RunB.of (c := 6) ((((addiR at_152 (by img) (by decide) rfl (by decide) rfl).trans
        (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 8) at_154 (by img) (by decide) rfl rfl
          (by rw [eq_tk kl (by decide), h4]; rfl))).trans
        (addiR at_158 (by img) (by decide) rfl (by decide) rfl)).trans
        (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 4) at_15a (by img) (by decide) rfl rfl
          (by rw [eq_tk kl (by decide), h4]; rfl) (by decide)) |>.weaken (by unfold view50 vw; wk)) (by omega)).trans
        (list_shift P k st pk leaf nxt hx hl) |>.mono (by omega)
    · refine (RunB.of (c := 6) ((((((addiR at_152 (by img) (by decide) rfl (by decide) rfl).trans
        (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 8) at_154 (by img) (by decide) rfl rfl
          (by rw [eq_tk kl (by decide), h6]; rfl))).trans
        (addiR at_158 (by img) (by decide) rfl (by decide) rfl)).trans
        (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 4) at_15a (by img) (by decide) rfl rfl
          (by rw [eq_tk kl (by decide), h6]; rfl))).trans
        (addiR at_15e (by img) (by decide) rfl (by decide) rfl)).trans
        (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 6) at_160 (by img) (by decide) rfl rfl
          (by rw [ne_tk kl (by decide), h6]; rfl)) |>.weaken (by unfold view50 vw; wk)) (by omega)).trans
        (list_shift P k st pk leaf nxt hx hl) |>.mono (by omega)
    · refine (RunB.of (c := 2) ((addiR at_152 (by img) (by decide) rfl (by decide) rfl).trans
        (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 8) at_154 (by img) (by decide) rfl rfl
          (by rw [eq_tk kl (by decide), h8]; rfl) (by decide)) |>.weaken (by unfold view50 vw; wk)) (by omega)).trans
        (list_shift P k st pk leaf nxt hx hl) |>.mono (by omega)
  · simp only [Bool.not_eq_true] at hl
    simp only [hl, Bool.false_eq_true, if_false]
    have hl' := hl
    simp only [isListKind, Bool.or_eq_false_iff, beq_eq_false_iff_ne, kindByteList, kindBitList, kindList] at hl'
    obtain ⟨⟨h4, h6⟩, h8⟩ := hl'
    exact RunB.of ((((((addiR at_152 (by img) (by decide) rfl (by decide) rfl).trans
        (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 8) at_154 (by img) (by decide) rfl rfl
          (by rw [eq_tk kl (by decide), decide_eq_false h8]))).trans
        (addiR at_158 (by img) (by decide) rfl (by decide) rfl)).trans
        (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 4) at_15a (by img) (by decide) rfl rfl
          (by rw [eq_tk kl (by decide), decide_eq_false h4]))).trans
        (addiR at_15e (by img) (by decide) rfl (by decide) rfl)).trans
        (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 6) at_160 (by img) (by decide) rfl rfl
          (by rw [ne_tk kl (by decide), decide_eq_false h6]; rfl) (by decide)) |>.weaken
          (by unfold view50 viewL vw; wk)) (by omega)

theorem srl_val {i1 d : Nat} (hi : i1 < 2 ^ 64) (hd : d ≤ 64) (hd0 : d ≠ 0) :
    Alu.srl.eval (BitVec.ofNat 64 i1) (0 + 0x40 - BitVec.ofNat 64 d) = BitVec.ofNat 64 (i1 >>> (64 - d)) := by
  have hs : ((0 + 0x40 - BitVec.ofNat 64 d : Addr).setWidth 6).toNat = (64 - d) % 64 := by
    rw [BitVec.toNat_setWidth]; congr 1; bv_omega
  show BitVec.ofNat 64 i1 >>> ((0 + 0x40 - BitVec.ofNat 64 d : Addr).setWidth 6).toNat = _
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_of hi, toNat_of (by
    rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self i1 (2 ^ (64 - d)); omega)]
  by_cases e : d = 64
  · subst e; rfl
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem sltu_val {y : Nat} (hy : y < 2 ^ 64) : Alu.sltu.eval 0 (BitVec.ofNat 64 y) = b2 (decide (y ≠ 0)) := by
  show (if (0 : Addr).toNat < (BitVec.ofNat 64 y).toNat then 1 else 0) = b2 _
  unfold b2
  rw [toNat_of hy]
  by_cases e : y = 0
  · subst e; rfl
  · simp [e]

theorem sll_val {i1 d leaf : Nat} (hi : i1 < 2 ^ 64) (hd : d < 2 ^ 64) (hl : leaf < 2 ^ 64) :
    Alu.sll.eval (BitVec.ofNat 64 i1) (BitVec.ofNat 64 d) ||| BitVec.ofNat 64 leaf = BitVec.ofNat 64 (shiftA i1 d leaf) := by
  show BitVec.ofNat 64 i1 <<< ((BitVec.ofNat 64 d).setWidth 6).toNat ||| BitVec.ofNat 64 leaf = _
  unfold shiftA
  have hs : ((BitVec.ofNat 64 d).setWidth 6).toNat = d % 64 := by
    rw [BitVec.toNat_setWidth, toNat_of hd]
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, toNat_of hi, toNat_of hl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := _ ||| leaf) (Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) hl)]

theorem depth_part (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt i1 : Nat) (o1 : Bool)
    (hi : i1 < 2 ^ 64) (hl : leaf < 2 ^ 64) (hd : bitlen (chunksOf P st - 1) ≤ 64) :
    RunB P 0x9fe (viewL P k st pk leaf nxt i1 o1) 0xa1e
      (viewL P k st pk leaf nxt
        (if bitlen (chunksOf P st - 1) = 0 then i1 else shiftA i1 (bitlen (chunksOf P st - 1)) leaf)
        (if bitlen (chunksOf P st - 1) = 0 then o1
          else o1 || decide (i1 >>> (64 - bitlen (chunksOf P st - 1)) ≠ 0))) 8 := by
  have dl : bitlen (chunksOf P st - 1) < 2 ^ 64 := by omega
  by_cases d0 : bitlen (chunksOf P st - 1) = 0
  · simp only [d0, if_true]
    exact RunB.of (brT (vx := BitVec.ofNat 64 (bitlen (chunksOf P st - 1))) (vy := 0) at_16e (by img) (by decide)
      rfl rfl (by rw [show (0 : Addr) = BitVec.ofNat 64 0 from rfl, eq_tk dl (by decide), d0]; rfl) (by decide))
      (by omega)
  · simp only [d0, if_false]
    have h : RunB P 0x9fe (viewL P k st pk leaf nxt i1 o1) 0xa1e (vw P k [(11, naddr P nxt),
        (31, BitVec.ofNat 64 leaf), (13, b2 pk), (16, BitVec.ofNat 64 (bitlen (chunksOf P st - 1))),
        (10, Alu.sll.eval (BitVec.ofNat 64 i1) (BitVec.ofNat 64 (bitlen (chunksOf P st - 1))) ||| BitVec.ofNat 64 leaf),
        (18, b2 o1 ||| Alu.sltu.eval 0 (Alu.srl.eval (BitVec.ofNat 64 i1)
          (0 + 0x40 - BitVec.ofNat 64 (bitlen (chunksOf P st - 1)))))]) 8 :=
      RunB.of (Run.weaken ((((((((brF (vx := BitVec.ofNat 64 (bitlen (chunksOf P st - 1))) (vy := 0) at_16e (by img)
          (by decide) rfl rfl
          (by rw [show (0 : Addr) = BitVec.ofNat 64 0 from rfl, eq_tk dl (by decide), decide_eq_false d0])).trans
        (addiR at_172 (by img) (by decide) rfl (by decide) rfl)).trans
        (subR at_176 (by img) (by decide) rfl (by decide) rfl rfl)).trans
        (aluR at_17a (by img) (by decide) rfl (by decide) rfl rfl)).trans
        (aluR at_17e (by img) (by decide) rfl (by decide) rfl rfl)).trans
        (orR at_182 (by img) (by decide) rfl (by decide) rfl rfl)).trans
        (aluR at_186 (by img) (by decide) rfl (by decide) rfl rfl)).trans
        (orR at_18a (by img) (by decide) rfl (by decide) rfl rfl)) (by unfold viewL vw; wk)) (le_refl _)
    rw [srl_val hi hd d0, sltu_val (by rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self i1 (2 ^ (64 - bitlen (chunksOf P st - 1))); omega),
      b2_or, sll_val hi dl hl] at h
    exact h

theorem end_part (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt i2 : Nat) (o2 : Bool)
    (hk : k + 1 < 2 ^ 64) :
    RunB P 0xa1e (viewL P k st pk leaf nxt i2 o2) 0x8d4 (headR P (k + 1) ⟨nxt, i2, pk, o2⟩) 3 := by
  have h : RunB P 0xa1e (viewL P k st pk leaf nxt i2 o2) 0x8d4 (regsOf [(30, BitVec.ofNat 64 k + 0x1),
      (7, naddr P nxt), (10, BitVec.ofNat 64 i2), (13, b2 pk), (18, b2 o2), (0, 0), (5, BitVec.ofNat 64 P.t0),
      (6, BitVec.ofNat 64 P.t1), (28, BitVec.ofNat 64 P.p0), (29, BitVec.ofNat 64 P.cnt)]) 3 :=
    RunB.of (Run.weaken (((mvR at_18e (by img) (by decide) rfl (by decide) rfl).trans
      (addiR at_190 (by img) (by decide) rfl (by decide) rfl)).trans
      (jumpR at_192 (by img) (by decide) (by decide))) (by unfold viewL vw; wk)) (le_refl _)
  rw [bv_succ] at h
  refine h.weaken ?_
  unfold headR vw
  wk

end Ssz.RISCV64.GG
