import SszProofs.RISCV64.ssz_decode_value.PathB10
import SszProofs.RISCV64.ssz_decode_value.PubA4
import SszProofs.RISCV64.ssz_decode_value.PubGBm

/-! Group B for two calls (public trace): the loop steps of the `BitList` scan and of the
log2 loop as single-call runs (`scanZ`, `scanNZ`, `scanEnd`, `logStep`, `logEnd`), with explicit
access lists. -/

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

attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

section
variable {C : Call} (g : Good C)
include g

/-- The scan, one zero byte at `j`: on to byte `j + 1`. -/
theorem scanZ (hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a) (j : Nat) (hjS : j < scope C.m C.a)
    (hb : (C.m (ofN ((sB C).pos + j))).toNat = 0) :
    RunC C 0x137c (bY C j) (MA C) 0x137c (bY C (j + 1)) (MA C) 4 := by
  have hsp := span_ge
  have hP := sB_pos C
  have hPL := g.posLtB (by omega)
  have hr0 : pos C.m C.a ≤ (sB C).pos + j := by omega
  have hr1 : (sB C).pos + j < endAddr C.m C.a := by omega
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := bY C j) (M := MA C)
    (vx := ofN ((sB C).pos + j)) (vy := ofN ((sB C).pos + scope C.m C.a)) at_1fc
    (by omega) (by decide) rfl rfl
    (by rw [tk_geu (by omega) hPL]; simp; omega))
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.lbu (vb := ofN ((sB C).pos + j))
    (val := (C.m (ofN ((sB C).pos + j))).zeroExtend 64) at_200 (by omega) (by decide) (by decide)
    rfl (by rw [add0]; exact g.encR1 hr0 hr1)
    (fun mem h => by rw [add0, g.encRd h.1 hr0 hr1])) (by rw [add0]; exact g.encQ hr0 hr1))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.addi (v := ofN ((sB C).pos + j))
    (val := ofN ((sB C).pos + (j + 1))) at_204 (by omega) (by decide) (by decide) rfl
    (by rw [← Nat.add_assoc]; exact addN _ 1)))
  have hb8 := (C.m (ofN ((sB C).pos + j))).isLt
  have R4 := RunC.snoc R3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x137c)
    (vx := (C.m (ofN ((sB C).pos + j))).zeroExtend 64) (vy := 0) at_206 (by omega) (by decide)
    (by simp) (by simp) (by rw [ze_ofN, hb]; decide) (by decide))))
  exact R4.mono (fun _ _ h => h) (fun _ h => h) (fun x v h => by
    unfold bY at h ⊢
    by_cases e0 : x = 0
    · subst e0; rw [Function.update_of_ne (by decide), show bX2 C 0 = none from rfl] at h; cases h
    rw [Function.update_of_ne e0]
    by_cases e31 : x = 31
    · subst e31; rw [Function.update_self] at h ⊢; exact h
    rw [Function.update_of_ne e31] at h ⊢
    by_cases e16 : x = 16
    · subst e16; rw [show bX2 C 16 = none from rfl] at h; cases h
    rw [Function.update_of_ne e16, Function.update_of_ne e31]; exact h) (fun _ h => h)

/-- The scan, a byte that is not 0 at `j`: TRAILING_ZEROS. -/
theorem scanNZ (hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a) (j : Nat) (hjS : j < scope C.m C.a)
    (hb : ¬(C.m (ofN ((sB C).pos + j))).toNat = 0) :
    RunC C 0x137c (bY C j) (MA C) 0x18fe (viewErr C 14) (Frm C) 7 := by
  have hsp := span_ge
  have hP := sB_pos C
  have hPL := g.posLtB (by omega)
  have hr0 : pos C.m C.a ≤ (sB C).pos + j := by omega
  have hr1 : (sB C).pos + j < endAddr C.m C.a := by omega
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := bY C j) (M := MA C)
    (vx := ofN ((sB C).pos + j)) (vy := ofN ((sB C).pos + scope C.m C.a)) at_1fc
    (by omega) (by decide) rfl rfl
    (by rw [tk_geu (by omega) hPL]; simp; omega))
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.lbu (vb := ofN ((sB C).pos + j))
    (val := (C.m (ofN ((sB C).pos + j))).zeroExtend 64) at_200 (by omega) (by decide) (by decide)
    rfl (by rw [add0]; exact g.encR1 hr0 hr1)
    (fun mem h => by rw [add0, g.encRd h.1 hr0 hr1])) (by rw [add0]; exact g.encQ hr0 hr1))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.addi (v := ofN ((sB C).pos + j))
    (val := ofN ((sB C).pos + (j + 1))) at_204 (by omega) (by decide) (by decide) rfl
    (by rw [← Nat.add_assoc]; exact addN _ 1)))
  have hb8 := (C.m (ofN ((sB C).pos + j))).isLt
  have R4 := RunC.snoc R3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF
    (vx := (C.m (ofN ((sB C).pos + j))).zeroExtend 64) (vy := 0) at_206 (by omega) (by decide)
    (by simp) (by simp)
    (by rw [ze_ofN]; simp only [Branch.taken, beq_eq_false_iff_ne, ne_eq]
        exact fun e => hb (ofN_inj (by omega) (by decide) (e.trans o0))))))
  have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.jump (T := 0x18e0) at_20a (by omega) (by decide)
    (pcAdd (k := 0x556) rfl)))
  exact (R5.trans (refuse (N := 0x18e0) (c := 14) at_760 at_762 (pcAdd (k := 0x1c) rfl) (by omega) (by decide)
    (by unfold viewOk keep; wkrB) (fun mem h => h.1))).le (by omega)

/-- The scan, past the last byte: NO_DELIMITER. -/
theorem scanEnd (hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a) :
    RunC C 0x137c (bY C (scope C.m C.a)) (MA C) 0x18fe (viewErr C 13) (Frm C) 3 := by
  have hsp := span_ge
  have hP := sB_pos C
  have hPL := g.posLtB (by omega)
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := bY C (scope C.m C.a)) (M := MA C) (T := 0x18dc)
    (vx := ofN ((sB C).pos + scope C.m C.a)) (vy := ofN ((sB C).pos + scope C.m C.a)) at_1fc
    (by omega) (by decide) rfl rfl
    (by rw [tk_geu hPL hPL]; simp) (pcAdd (k := 0x560) rfl))
  exact (R1.trans (refuse (N := 0x18dc) (c := 13) at_75c at_75e (pcAdd (k := 0x20) rfl) (by omega) (by decide)
    (keepY g _) (fun mem h => h.1)))

/-- The log2 loop, one turn at shift `i < d`. -/
theorem logStep (hl : (lastB C).toNat ≠ 0) (i : Nat) (hid : i < dB C) :
    RunC C 0x138e (bZ C i) (MA C) 0x138e (bZ C (i + 1)) (MA C) 4 := by
  have hsp := span_ge
  have h256 := lastLt C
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
  refine R4.mono (fun _ _ h => h) (fun _ h => h) (fun x v h => ?_) (fun _ h => h)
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

/-- The log2 loop, the last turn (shift `d`): out to 0x139a. -/
theorem logEnd (hl : (lastB C).toNat ≠ 0) :
    RunC C 0x138e (bZ C (dB C)) (MA C) 0x139a (bZE C) (MA C) 2 := by
  have hsp := span_ge
  have h256 := lastLt C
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

end

section
variable {C : Call}

theorem scanZ_u (g : Good C) (hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a) (j : Nat)
    (hjS : j < scope C.m C.a) (hb : (C.m (ofN ((sB C).pos + j))).toNat = 0) :
    RunCU C 0x137c (bY C j) (MA C) 0x137c (bY C (j + 1)) (MA C) 4 := scanZ g hPS j hjS hb

theorem scanNZ_u (g : Good C) (hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a) (j : Nat)
    (hjS : j < scope C.m C.a) (hb : ¬(C.m (ofN ((sB C).pos + j))).toNat = 0) :
    RunCU C 0x137c (bY C j) (MA C) 0x18fe (viewErr C 14) (Frm C) 7 := scanNZ g hPS j hjS hb

theorem scanEnd_u (g : Good C) (hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a) :
    RunCU C 0x137c (bY C (scope C.m C.a)) (MA C) 0x18fe (viewErr C 13) (Frm C) 3 := scanEnd g hPS

theorem logStep_u (g : Good C) (hl : (lastB C).toNat ≠ 0) (i : Nat) (hid : i < dB C) :
    RunCU C 0x138e (bZ C i) (MA C) 0x138e (bZ C (i + 1)) (MA C) 4 := logStep g hl i hid

theorem logEnd_u (g : Good C) (hl : (lastB C).toNat ≠ 0) :
    RunCU C 0x138e (bZ C (dB C)) (MA C) 0x139a (bZE C) (MA C) 2 := logEnd g hl

end

extract_lists scanZ_u as scanZ_acc
extract_lists scanNZ_u as scanNZ_acc
extract_lists scanEnd_u as scanEnd_acc
extract_lists logStep_u as logStep_acc
extract_lists logEnd_u as logEnd_acc

end Ssz.RISCV64.ssz_decode_value
