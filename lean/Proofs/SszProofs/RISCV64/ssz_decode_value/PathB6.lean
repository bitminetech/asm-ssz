import SszProofs.RISCV64.ssz_decode_value.PathB5

/-! Group B, `BitList` (labels 35, 351, 0x138c..0x13a8): the delimiter bit `d = log2 last`
by shifts, the bit count, LIMIT. -/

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

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/- Memory reads stay folded: a failing definitional check must not evaluate them. -/
attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

def dB (C : Call) : Nat := Nat.log2 (lastB C).toNat
def bitsB (C : Call) : Nat := dB C + 8 * (scope C.m C.a - 1)
def dataB (C : Call) : Nat := (bitsB C + 7) / 8

/-- Loop 351 at shift `i`: `s6 = i`, `t5 = last >>> i`. -/
def bZ (C : Call) (i : Nat) : Regs :=
  Function.update (Function.update (bX2 C) 22 (some (ofN i))) 30 (some (ofN ((lastB C).toNat >>> i)))

def bZE (C : Call) : Regs := Function.update (bZ C (dB C)) 30 (some (ofN ((lastB C).toNat >>> (dB C + 1))))

def bW8 (C : Call) : Regs :=
  Function.update (Function.update (Function.update (Function.update (bZE C) 31 (some (ofN (scope C.m C.a - 1)))) 31
    (some (ofN (8 * (scope C.m C.a - 1))))) 24 (some (ofN (bitsB C)))) 6 (some (ofN (nd C).length))

theorem lastLt (C : Call) : (lastB C).toNat < 256 := (lastB C).toBitVec.isLt
theorem dLt (C : Call) : dB C < 8 := log2_lt8 (lastLt C)

theorem lastZ (C : Call) : (lastB C).toBitVec.zeroExtend 64 = ofN (lastB C).toNat := by rw [ze_ofN]; rfl

section
variable {C : Call} (g : Good C)
include g

theorem blsNZ (hl : (lastB C).toNat ≠ 0) : RunC C 0x1376 (bX2 C) (MA C) 0x138e (bZ C 0) (MA C) 2 := by
  have hsp := span_ge
  have R1 := (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (bX2 C) 0 (some 0))
    (M := MA C) (T := 0x138c) (vx := (lastB C).toBitVec.zeroExtend 64) (vy := 0) at_1f6 (by omega) (by decide)
    rfl (by simp)
    (by rw [lastZ]; simp only [Branch.taken, bne_iff_ne, ne_eq]
        exact fun e => hl (ofN_inj (Nat.lt_trans (lastLt C) (by decide)) (by decide) (e.trans o0)))
    (pcAdd (k := 0x16) rfl)))).mono (fun _ _ h => h) (fun _ h => h) (upd_keep (R := bX2 C) rfl) (fun _ h => h)
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.li at_20c (by omega) (by decide) (by decide)))
  refine R2.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  intro x v h
  unfold bZ at h
  by_cases e30 : x = 30
  · subst e30
    rw [Function.update_self] at h
    rw [Function.update_of_ne (by decide)]
    simp only [bX2, Function.update_self]
    rw [← h, lastZ, Nat.shiftRight_zero]
  rw [Function.update_of_ne e30] at h
  exact h

theorem logLoop (hl : (lastB C).toNat ≠ 0) :
    ∀ k i, dB C - i = k → i ≤ dB C → RunC C 0x138e (bZ C i) (MA C) 0x139a (bZE C) (MA C) (4 * k + 2) := by
  have hsp := span_ge
  have h256 := lastLt C
  intro k
  induction k with
  | zero =>
    intro i hd hi
    have hid : i = dB C := by omega
    subst hid
    have hz : (lastB C).toNat >>> (dB C + 1) = 0 := (shr_log2 hl (le_refl _)).mpr rfl
    have R1 := RunC.f1 (C := C) (ssz_encode_value.E.srli (R := bZ C (dB C)) (M := MA C)
      (vx := ofN ((lastB C).toNat >>> dB C)) (val := ofN ((lastB C).toNat >>> (dB C + 1))) at_20e (by omega)
      (by decide) (by decide) rfl
      (by rw [shr1 (by have := Nat.shiftRight_le (lastB C).toNat (dB C); omega), Nat.shiftRight_add]))
    have R2 := RunC.snoc R1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x139a)
      (vx := ofN ((lastB C).toNat >>> (dB C + 1))) (vy := 0) at_212 (by omega) (by decide) (by simp) (by simp)
      (by rw [hz]; decide) (pcAdd (k := 0x8) rfl))))
    exact R2.mono (fun _ _ h => h) (fun _ h => h) (fun x v h => by
      by_cases e0 : x = 0
      · subst e0; rw [show bZE C 0 = none from rfl] at h; cases h
      unfold bZE at h; rw [Function.update_of_ne e0]; exact h) (fun _ h => h)
  | succ k ih =>
    intro i hd hi
    have hid : i < dB C := by omega
    have hnz : (lastB C).toNat >>> (i + 1) ≠ 0 := shr_ne hl (by unfold dB at hid; omega)
    have R1 := RunC.f1 (C := C) (ssz_encode_value.E.srli (R := bZ C i) (M := MA C)
      (vx := ofN ((lastB C).toNat >>> i)) (val := ofN ((lastB C).toNat >>> (i + 1))) at_20e (by omega)
      (by decide) (by decide) rfl
      (by rw [shr1 (by have := Nat.shiftRight_le (lastB C).toNat i; omega), Nat.shiftRight_add]))
    have hlt : (lastB C).toNat >>> (i + 1) < 2 ^ 64 := by
      have := Nat.shiftRight_le (lastB C).toNat (i + 1); omega
    have R2 := RunC.snoc R1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF
      (vx := ofN ((lastB C).toNat >>> (i + 1))) (vy := 0) at_212 (by omega) (by decide) (by simp) (by simp)
      (by simp only [Branch.taken, beq_eq_false_iff_ne, ne_eq]
          exact fun e => hnz (ofN_inj hlt (by decide) (e.trans o0))))))
    have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.addi (v := ofN i) (val := ofN (i + 1)) at_216 (by omega)
      (by decide) (by decide) rfl (addN _ 1)))
    have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.jump (T := 0x138e) at_218 (by omega) (by decide)
      (by decide)))
    refine (R4.mono (fun _ _ h => h) (fun _ h => h) (fun x v h => ?_) (fun _ h => h)).trans
      (ih (i + 1) (by omega) (by omega)) |>.le (by omega)
    unfold bZ at h ⊢
    by_cases e30 : x = 30
    · subst e30; rw [Function.update_self] at h
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]; exact h
    rw [Function.update_of_ne e30] at h
    by_cases e22 : x = 22
    · subst e22; rw [Function.update_self] at h; rw [Function.update_self]; exact h
    rw [Function.update_of_ne e22] at h
    rw [Function.update_of_ne e22, Function.update_of_ne (fun e => by
        subst e; rw [show bX2 C 0 = none from rfl] at h; cases h),
      Function.update_of_ne e30, Function.update_of_ne e30, Function.update_of_ne e22]
    exact h

theorem blsBits (h0 : scope C.m C.a ≠ 0) (hS : scope C.m C.a < 2 ^ 57) :
    RunC C 0x139a (bZE C) (MA C) 0x13a8 (bW8 C) (MA C) 4 := by
  have hsp := span_ge
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.addi (R := bZE C) (M := MA C) (v := ofN (scope C.m C.a))
    (val := ofN (scope C.m C.a - 1)) at_21a (by omega) (by decide) (by decide) rfl
    (decN (by omega) (by omega)))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.slli (vx := ofN (scope C.m C.a - 1))
    (val := ofN (8 * (scope C.m C.a - 1))) at_21e (by omega) (by decide) (by decide) rfl
    (shl3 (by omega))))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.add (vx := ofN (dB C)) (vy := ofN (8 * (scope C.m C.a - 1)))
    (val := ofN (bitsB C)) at_220 (by omega) (by decide) (by decide) rfl rfl (addN _ _)))
  exact RunC.snoc R3 (RunC.f2 (ssz_encode_value.E.ld (vb := ofN C.a.node) (val := ofN (nd C).length) at_224
    (by omega) (by decide) (by decide) rfl
    (g.argAl (k := 8) (by decide) (by decide)) (g.roR (g.argRO (k := 8) (by decide)))
    (fun mem h => by rw [g.lengthEq]; exact g.ndRd h.1 (k := 8) (by decide)))
    (g.roQ (g.argRO (k := 8) (by decide))))

theorem bitsLt (hS : scope C.m C.a < 2 ^ 57) : bitsB C < 2 ^ 60 := by
  have := dLt C; unfold bitsB; omega

theorem blsLimit (hS : scope C.m C.a < 2 ^ 57) (hL : (nd C).length < bitsB C) :
    RunC C 0x13a8 (bW8 C) (MA C) 0x18fe (viewErr C 17) (Frm C) 3 := by
  have hsp := span_ge
  have hb := bitsLt g hS
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := bW8 C) (M := MA C) (T := 0x18d4)
    (vx := ofN (nd C).length) (vy := ofN (bitsB C)) at_228 (by omega) (by decide) rfl rfl
    (by rw [tk_ltu g.lengthLt (by omega)]; simp [hL]) (pcAdd (k := 0x52c) rfl))
  exact R1.trans (refuse (N := 0x18d4) (c := 17) at_754 at_756 (pcAdd (k := 0x28) rfl) (by omega) (by decide)
    (by unfold viewOk keep; wkrB) (fun mem h => h.1))

end

end Ssz.RISCV64.ssz_decode_value
