import SszProofs.RISCV64.ssz_decode_value.PathF5

/-! Group F, pass 1 as a whole: the exit at `k = length` (0x144c → 0x14b8), the loop by
induction on the fields left, and label 40 from the state after the pass.

- `J44 C b`: from 0x14b8 after the whole pass, the verdict of label 40 within `b`.
- `exit41`: `J44 C b → J41 C length (2 + b)`.
- `IterF C U`: one fixed field of pass 1 within `U` more instructions (from `PathF6`).
- `loop41`: `J41 C 0` from `IterF`, `J44` and the variable field step.
- `out40_of`: label 40 from `J44` (head, pass 1).
-/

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
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The state at 0x14b8 after pass 1. -/
def J44 (C : Call) (b : Nat) : Prop :=
  ∀ st, decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st →
    WalkStoresIn C.m C.a st → OutcomeP C 0x14b8 (V41 C (nd C).length) (M41 C (nd C).length st) (verdF C) b

/-- One fixed field of pass 1 within `U` more instructions. -/
def IterF (C : Call) (U : Nat) : Prop :=
  ∀ k b, (hk : k < (fRecs C).length) → fieldVariable (fRecs C)[k] = false → J41 C (k + 1) b → J41 C k (U + b)

section
variable {C : Call} (g : Good C)
include g

/-- The loop test at `k = length`: 0x144c → 0x14b8. -/
theorem exit41 {b : Nat} (hJ : J44 C b) : J41 C (nd C).length (2 + b) := by
  intro st hpre hSI
  have hs := span_ge
  rw [← fRecs_len, List.take_of_length_le (le_refl _)] at hpre
  have R1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := V41 C (nd C).length) (M := M41 C (nd C).length st)
    at_2cc (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 88) (by decide) (by decide)) (g.slotR (k := 88) (by decide))
    (fun mem H => g.locR H.2.2 (j := 88) (v := ofN (fAddr C (nd C).length)) (by simp [loc41]))) (g.qRd (j := 88) (by decide))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.brT (T := 0x14b8) at_2ce (by omega) (by decide) rfl rfl
    (by simp [Branch.taken, BitVec.ult]) (by decide)))
  have O := hJ st hpre hSI
  refine OutcomeP.pre (RunP.ofC R2) (O.weak (fun x v hx => ?_) (fun _ h => h))
  have h6 : x ≠ 6 := by rintro rfl; cases hx
  rw [Function.update_of_ne h6]; exact hx

/-- Pass 1 by induction on the fields left. -/
theorem loop41 {U b : Nat} (hU : 16 ≤ U) (hPP : PassPos) (h40 : Is40 C) (hI : IterF C U) (hJ : J44 C b) :
    J41 C 0 ((nd C).length * U + (2 + b)) := by
  have key : ∀ d k, k + d = (nd C).length → J41 C k (d * U + (2 + b)) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [Nat.add_zero] at hk; subst hk
      rw [Nat.zero_mul, Nat.zero_add]; exact exit41 g hJ
    | succ d ih =>
      intro k hk
      have hk' : k < (fRecs C).length := by rw [fRecs_len]; omega
      have hJ1 := ih (k + 1) (by omega)
      have e : (d + 1) * U + (2 + b) = U + (d * U + (2 + b)) := by rw [Nat.succ_mul]; omega
      rw [e]
      cases hv : fieldVariable (fRecs C)[k]
      · exact hI k _ hk' hv hJ1
      · intro st hpre hSI
        exact (iter41V g h40 hPP hk' hv hJ1 hpre hSI).le (by omega)
  exact key (nd C).length 0 (by omega)

/-- Label 40 from the state after pass 1. -/
theorem out40_of {U b : Nat} (hU : 16 ≤ U) (hPP : PassPos) (h40 : Is40 C) (hI : IterF C U) (hJ : J44 C b)
    (hb : 12 + ((nd C).length * U + (2 + b)) ≤ kL C) : Out40P C (kL C) := by
  have hS0 : WalkStoresIn C.m C.a (stA C) := by
    intro _ p x hx; rw [stA_writes] at hx; cases hx
  have O := loop41 g hU hPP h40 hI hJ (stA C) (by rw [List.take_zero]; rfl) hS0
  have H := head40C g h40
  refine (OutcomeP.pre (RunP.ofC H) O).weak (fun _ _ h => h) (fun mem M => ⟨M.1, ⟨M.2, sIn_of_walkF hS0⟩, ?_⟩) |>.le hb
  intro jv hj; cases hj

end

end Ssz.RISCV64.ssz_decode_value
