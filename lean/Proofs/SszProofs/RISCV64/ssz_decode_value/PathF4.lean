import SszProofs.RISCV64.ssz_decode_value.PathF3
import SszProofs.Reference.DecodeRequests

/-! Group F, pass 1 (label 41): the loop state, the branch tests, the refusal blocks, a
variable field (0x144c → 0x144c or `TRUNCATED`) and the exit (0x144c → 0x14b8).

- `J41 C k b`: from 0x144c after `k` fields in any accepted state of the walk whose stores lie
  in the value region (`WalkStoresIn`), the verdict of label 40 within `b` instructions.
- `tkF_eq`, `tkF_ne`, `tkF_ltu`, `tkF_geu`, `andi1F`: branch tests and `andi 1` on numbers.
- `refuseC`: `li a0, c; j 280` from any view that holds the kept registers.
- `sIn_of_walkF`: `WalkStoresIn` gives `SIn`.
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
open Ssz.RISCV64.MerkleRec (addZ)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt fields_err)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The loop state of pass 1 at 0x144c after `k` fields, with budget `b`. -/
def J41 (C : Call) (k b : Nat) : Prop :=
  ∀ st, decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) ((fRecs C).take k) (stA C) = .ok st →
    WalkStoresIn C.m C.a st → OutcomeP C 0x144c (V41 C k) (M41 C k st) (verdF C) b

/-- `WalkStoresIn` gives `SIn`. -/
theorem sIn_of_walkF {C : Call} {st : DState} (h : WalkStoresIn C.m C.a st) : SIn C st :=
  fun hw p x hp => (vr_iff C _).mpr (h hw p x hp).2

/-! ## Numbers and branch tests -/

theorem ofN_injF {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : ofN a = ofN b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [toNat_ofN_small ha, toNat_ofN_small hb] at this

theorem tkF_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .eq (ofN a) (ofN b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Branch.taken]
  · simp only [Branch.taken, h, decide_false, beq_eq_false_iff_ne, ne_eq]
    exact fun e => h (ofN_injF ha hb e)

theorem tkF_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .ne (ofN a) (ofN b) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Branch.taken]
  · simp only [Branch.taken, h, decide_false, Bool.not_false, bne_iff_ne, ne_eq]
    exact fun e => h (ofN_injF ha hb e)

theorem tkF_ltu {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .ltu (ofN a) (ofN b) = decide (a < b) := by
  simp only [Branch.taken, BitVec.ult, toNat_ofN_small ha, toNat_ofN_small hb]

theorem tkF_geu {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .geu (ofN a) (ofN b) = !decide (a < b) := by
  simp only [Branch.taken, BitVec.ult, toNat_ofN_small ha, toNat_ofN_small hb]

theorem andi1F (x : Nat) (hx : x < 2 ^ 64) : (ofN x &&& 0x1) = ofN (x % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofN_small hx, toNat_ofN_small (by omega)]
  show x &&& 1 = x % 2
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem u64F (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 := MerkleRec.u64_lt m x

/-! ## Refusal blocks -/

section
variable {C : Call}

theorem keep10 (C : Call) : MerkleRec.regsOf (keep C) 10 = none := rfl

/-- `li a0, c; j 280` from any view that holds the kept registers. -/
theorem refuseC {N : Nat} {w imm : Addr} {R : Regs} {M : Memory → Prop}
    (l1 : localAt N = some (.base (.scalar ⟨.addi 10 0 w, 2⟩)))
    (l2 : localAt (N + 2) = some (.base (.scalar ⟨.jump imm, 2⟩))) (hN : N + 4 ≤ imageSpan) (ev : N % 2 = 0)
    (ht : ofN (N + 2) + imm = ofN 0x18fe)
    (hR : ∀ x v, MerkleRec.regsOf (keep C) x = some v → R x = some v) (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M 0x18fe (MerkleRec.regsOf (keep C ++ [(10, w)])) (Frm C) 2 := by
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.li (R := R) (M := M) l1 (by omega) ev (by decide))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.jump l2 (by omega) (by omega) ht))
  refine R2.mono (fun _ _ h => h) (fun _ h => h) ?_ hM
  intro x v hx
  rcases regsOf_app_cases hx with h | h
  · have hx10 : x ≠ 10 := by
      rintro rfl; rw [keep10] at h; cases h
    rw [Function.update_of_ne hx10]; exact hR x v h
  · have e : x = 10 ∧ w = v := by
      unfold MerkleRec.regsOf at h
      simp only [List.lookup_cons, List.lookup_nil] at h
      split at h
      · rename_i hb
        simp only [beq_iff_eq] at hb
        refine ⟨?_, Option.some.inj h⟩
        apply BitVec.eq_of_toNat_eq; rw [hb]; rfl
      · cases h
    obtain ⟨rfl, rfl⟩ := e
    exact Function.update_self _ _ _

end

end Ssz.RISCV64.ssz_decode_value
