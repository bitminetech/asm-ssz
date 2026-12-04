import SszProofs.RISCV64.ssz_decode_value.PathE15

/-! Group E, **loop 68, head** (0x1824 → 0x187e) for entry `k < count`: `ld t2, 72(sp)`, the
start offset (`LOAD32 t4, 0, t3`), the stop (the next offset, `LOAD32 t6, 4, t3`, or the
scope), as the view `X68`. -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.CallSite.DecodeRel (nestedStop)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Where entry `k` starts. -/
def start68 (C : Call) (k : Nat) : Nat := u32At C.m (pos C.m C.a + 4 * k)

/-- Where entry `k` of `count` stops. -/
def stop68 (C : Call) (count k : Nat) : Nat := nestedStop C.m (pos C.m C.a) (scope C.m C.a) count k

/-- The view at 0x187e: t4 the start, t6 the stop. -/
def X68 (C : Call) (count k : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN k), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (25, ofN count), (29, ofN (start68 C k)), (31, ofN (stop68 C count k))])

theorem offE {a b c : Nat} (h : a + b = c) : ofN a + ofN b = ofN c := by
  rw [← h]; exact (BitVec.ofNat_add a b).symm

section
variable {C : Call} (g : Good C)
include g

/-- 0x1824 → 0x187e for entry `k`. -/
theorem head68 {count k : Nat} (cl : count < 2 ^ 62) (hk : k < count)
    (tf : pos C.m C.a + 4 * count ≤ endAddr C.m C.a) {st : DState} :
    RunC C 0x1824 (W68 C count k) (M68 C st) 0x187e (X68 C count k) (M68 C st) 30 := by
  have sp := span_ge
  have hM : ∀ mem, M68 C st mem → Frm C mem := fun _ h => h.1
  obtain ⟨hpe, he63, hlt⟩ := Good.encFitE g
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := W68 C count k) (M := M68 C st) at_6a4 (by omega)
    (by decide) rfl rfl (by rw [tk_geu (by omega) (by omega)]; simp only [decide_eq_false_iff_not]; omega))
  have S2 := RunC.snoc S1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (pos C.m C.a)) at_6a8 (by omega)
    (by decide) (by decide) rfl (g.slotAl (k := 72) (by decide) (by decide)) (g.slotR (k := 72) (by decide))
    (fun mem H => H.2.2 (72, _) (.head _)))
    (g.qSlot (k := 72) (by decide) .double (by decide) false))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.slli (val := ofN (4 * k)) at_6aa (by omega)
    (by decide) (by decide) rfl (shl2 (by omega))))
  have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + 4 * k)) at_6ae (by omega)
    (by decide) (by decide) rfl rfl (by rw [← BitVec.ofNat_add, Nat.add_comm])))
  have S5 := S4.trans (load32 g (q := pos C.m C.a + 4 * k) at_6b0 at_6b4 at_6b8 at_6ba at_6be at_6c2 at_6c4
    at_6c8 at_6cc at_6ce (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (by rw [MerkleRec.addZ]) (offE (b := 1) rfl) (offE (b := 2) rfl) (offE (b := 3) rfl)
    (by omega) (by omega) hM)
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (k + 1)) at_6d2 (by omega)
    (by decide) (by decide) rfl (offE (b := 1) rfl)))
  have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.mv at_6d6 (by omega) (by decide) (by decide) rfl))
  have scl : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  by_cases hl : k + 1 < count
  · have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.brF at_6d8 (by omega) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; simp only [decide_eq_false_iff_not]; omega)))
    have S9 := S8.trans (load32 g (q := pos C.m C.a + 4 * (k + 1)) at_6dc at_6e0 at_6e4 at_6e6 at_6ea at_6ee at_6f0
      at_6f4 at_6f8 at_6fa (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (offE (b := 4) (by omega)) (offE (b := 5) (by omega)) (offE (b := 6) (by omega)) (offE (b := 7) (by omega))
      (by omega) (by omega) hM)
    have e : stop68 C count k = u32At C.m (pos C.m C.a + 4 * (k + 1)) := by
      unfold stop68 nestedStop; rw [if_pos hl]
    refine (S9.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)).le (by omega)
    unfold X68 keep start68
    rw [e]
    wkrF
  · have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.brT (T := 0x187e) at_6d8 (by omega) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; simp only [decide_eq_true_eq]; omega) (by decide)))
    have e : stop68 C count k = scope C.m C.a := by
      unfold stop68 nestedStop; rw [if_neg hl]
    refine (S8.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)).le (by omega)
    unfold X68 keep start68
    rw [e]
    wkrF

end

end Ssz.RISCV64.ssz_decode_value.PathE
