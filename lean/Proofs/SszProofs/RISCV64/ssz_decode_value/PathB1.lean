import SszProofs.RISCV64.ssz_decode_value.PathB0

/-! Group B: the `PartRef` store (`WRITE_PARTREF`: `sub a6, x, s5; sd a6, 0(s4); sd y, 8(s4)`),
`ROUND8`, the label 30 head to 0x12e6, and facts of an accepted part. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

theorem andM8 (x : Nat) (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 8) = x / 8 * 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : (2 ^ 64 - 8 : Nat) = 2 ^ 3 * (2 ^ 61 - 1) := by decide
  have e2 : x / 8 * 8 = 2 ^ 3 * (x / 2 ^ 3) := by rw [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
  rw [Nat.testBit_and, e1, e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h3 : 3 ≤ i
  · by_cases h64 : i < 64
    · simp [h3, show i - 3 < 61 by omega, show i - 3 + 3 = i by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h3, show ¬ (i - 3 < 61) by omega, show i - 3 + 3 = i by omega, this]
  · simp [h3]

/-- `andi t, t, -8` after `addi t, t, 7`. -/
theorem rnd8 {x : Nat} (hx : x + 7 < 2 ^ 64) : (ofN (x + 7) &&& 0xfffffffffffffff8) = ofN (roundUp8 x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofN_small hx, show (0xfffffffffffffff8 : Addr).toNat = 2 ^ 64 - 8 from rfl,
    andM8 _ hx]
  unfold roundUp8
  rw [toNat_ofN_small (by omega)]

theorem le_rnd8 (x : Nat) : x ≤ roundUp8 x := by unfold roundUp8; omega

section
variable {C : Call} (g : Good C)
include g

/-- The first word of `WRITE_PARTREF`: `next − b` at `r`. -/
theorem Good.pr1 (hw : writes C.m C.a = true) {mem : Memory} {p n : Nat} {ws : List (Nat × ByteArray)}
    {r c b : Nat} (F : Frm C mem) (cu : Cur C ⟨p, n, ws⟩ mem) (hbc : b ≤ c) (hc : c < 2 ^ 64)
    (hr : r + 16 ≤ 2 ^ 64) (hX : ∀ i < 16, VR C (ofN (r + i))) :
    Frm C (mem.write64 (ofN r + 0x0) (ofN c - ofN b)) ∧
      Cur C ⟨p, n, ws ++ [(r, u64Bytes (c - b))]⟩ (mem.write64 (ofN r + 0x0) (ofN c - ofN b)) := by
  have c0 : Cur C ⟨p, n, ws ++ [(r, ByteArray.empty)]⟩ mem := cu.ext rfl rfl fun x => by
    show lastStore (ws ++ [(r, ByteArray.empty)]) x = lastStore ws x
    rw [lastStore_snoc, show ByteArray.empty.size = 0 from rfl, if_neg (by omega)]
  have h := g.wordApp hw (v := c - b) F c0 (by omega) (by show r + 0 + 8 ≤ 2 ^ 64; omega)
    (fun i hi => by show VR C (ofN (r + 0 + i)); rw [Nat.add_zero]; exact hX i (by omega))
  rw [add0, sub_ofN hbc hc]
  obtain ⟨F1, cu1⟩ := h
  refine ⟨F1, cu1.ext rfl rfl fun x => ?_⟩
  show lastStore (ws ++ [(r, u64Bytes (c - b))]) x = lastStore (ws ++ [(r, ByteArray.empty ++ u64Bytes (c - b))]) x
  rw [lastStore_snoc, lastStore_snoc, bapp, ByteArray.size_append]
  simp only [show ByteArray.empty.size = 0 from rfl, Nat.zero_add, Nat.not_lt_zero, if_false, Nat.sub_zero]

/-- The second word of `WRITE_PARTREF`: the count at `r + 8`. -/
theorem Good.pr2 (hw : writes C.m C.a = true) {mem : Memory} {p n : Nat} {ws : List (Nat × ByteArray)}
    {r A k : Nat} (F : Frm C mem) (cu : Cur C ⟨p, n, ws ++ [(r, u64Bytes A)]⟩ mem) (hk : k < 2 ^ 64)
    (hr : r + 16 ≤ 2 ^ 64) (hX : ∀ i < 16, VR C (ofN (r + i))) :
    Frm C (mem.write64 (ofN r + 0x8) (ofN k)) ∧
      Cur C ⟨p, n, ws ++ [(r, u64Bytes A ++ u64Bytes k)]⟩ (mem.write64 (ofN r + 0x8) (ofN k)) := by
  have h := g.wordApp hw (v := k) F cu hk (by rw [u64size]; omega)
    (fun i hi => by rw [u64size, Nat.add_assoc]; exact hX (8 + i) (by omega))
  rw [u64size] at h
  rw [show (ofN r + 0x8 : Addr) = ofN (r + 8) from addN r 8]
  exact h

end

/-! ## Label 30 to 0x12e6 -/

/-- `cursor.next` at label 30, with no `DState` around it (`whnf` of `stA` evaluates its `if`
on the slot's form from memory; every state below is built from `sB`). -/
def nxA (C : Call) : Nat := if (sl C).form ≠ formPlace then (sl C).p + (nd C).valueFixed else next C.m C.a

/-- The walk state at label 30. -/
def sB (C : Call) : DState := ⟨pos C.m C.a, nxA C, []⟩

theorem stA_eq (C : Call) : stA C = sB C := by
  unfold stA sB nxA; split <;> rfl

/-- The memory at label 30. -/
def MA (C : Call) (mem : Memory) : Prop := Frm C mem ∧ Cur C (sB C) mem

/-- At 0x12e6: `t5 = 4`. -/
def U2 (C : Call) : Regs := Function.update (Function.update (V30 C) 30 (some 9)) 30 (some 4)

theorem stA_pos (C : Call) : (stA C).pos = pos C.m C.a := by
  unfold stA; split <;> rfl

theorem stA_writes (C : Call) : (stA C).writes = [] := by
  unfold stA; split <;> rfl

section
variable {C : Call} (g : Good C)
include g

theorem bHead (hk : (nd C).kind ≠ kindContainer) : RunC C 0x12a8 (V30 C) (MA C) 0x12e6 (U2 C) (MA C) 3 := by
  have hsp := span_ge
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.li (R := V30 C) (M := MA C) at_128 (by omega) (by decide)
    (by decide))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.brT (T := 0x12e4) (vx := ofN (nd C).kind) (vy := ofN 9)
    at_12a (by omega) (by decide) rfl rfl
    (by rw [tk_ne g.kindLt (by decide)]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hk)
    (pcAdd (k := 0x3a) rfl)))
  exact RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.li at_164 (by omega) (by decide) (by decide)))

/-- An accepted inner walk ends with `cursor.next` below 2^64. -/
theorem Good.okNext {st : DState} (h : inner C = .ok st) : st.next < 2 ^ 64 := by
  have hwk : walkOf C = .ok (finOf C st) := walkOf_ok h
  have := (Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry C.m C.a g.ent (finOf C st) hwk).2
  have e : (finOf C st).next = st.next := by
    by_cases hn : (slotRef C.m C.a).form = formNested
    · unfold finOf; rw [if_pos hn]; rfl
    · unfold finOf; rw [if_neg hn]
  rwa [e] at this

/-- The `PartRef` address is a multiple of 8 in write mode. -/
theorem Good.rAal (hAl : AlignW) (hP : AlignP) (h : Is30 C) (hw : writes C.m C.a = true) : rA C % 8 = 0 := by
  rcases h with ⟨hp, hs⟩ | ⟨hp, _⟩
  · rw [rA_place hp]; exact hP C.m C.a g.ent hw hp hs
  · rw [rA_non hp]; have := hAl C.m C.a g.ent hw hp; unfold sl; omega

/-- The offset base is at or below the part start in write mode. -/
theorem Good.bAle (hB : BaseNext) (h : Is30 C) (hw : writes C.m C.a = true) : bA C ≤ nxA C := by
  rcases h with ⟨hp, hs⟩ | ⟨hp, _⟩
  · rw [bA_place hp]; unfold nxA; rw [if_neg (not_not.mpr hp)]; exact hB C.m C.a g.ent hw hp hs
  · rw [bA_non hp]; unfold nxA; rw [if_pos hp]; omega

end

end Ssz.RISCV64.ssz_decode_value
