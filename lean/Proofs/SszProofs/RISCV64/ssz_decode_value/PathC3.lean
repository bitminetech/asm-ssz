import SszProofs.RISCV64.ssz_decode_value.PathC2

/-! **Group C** (`groupC : … → GroupCP`): label 20 from 0x1260. The loop by induction on the
entries left (`c20Loop`), then the scope check and the run to the loop. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr nodeWords)

section
variable {C : Call} (g : Good C)
include g

/-- The loop from every entry. -/
theorem Good.c20Loop (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWrite) (hVF : VecFit)
    (h20 : Is20 C) (cf : CF C) (hsc : scope C.m C.a = (nd C).sszSize) :
    ∀ n k, (nd C).length - k = n → k ≤ (nd C).length → LoopC C k := by
  intro n
  induction n with
  | zero =>
    intro k hn hk
    have e : k = (nd C).length := by omega
    subst e
    exact g.c20Exit
  | succ n ih =>
    intro k hn hk
    exact g.c20Iter hHR hEP hKW hVF h20 cf hsc (by omega) (ih (k + 1) (by omega) (by omega))

end

/-- **Group C** (with per-state runs), from the call hypotheses (`HoldsOfResult` RC1,
`CallErrPos` RC3, `KidWrite` RC2 in group F's form) and `VecFit` (RC4). -/
theorem groupC (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWrite) (hVF : VecFit) : GroupCP := by
  intro C g h20
  have cf := g.cF h20
  have hb := budC C cf.len64
  unfold Out20P
  by_cases hsc : scope C.m C.a = (nd C).sszSize
  · have hv : vec20 C = restC C 0 (st0 C) := by
      unfold vec20
      rw [if_neg (not_not.mpr hsc)]
      exact vec_restC C (Nat.zero_le _) (preC_zero C)
    rw [hv]
    have O := g.c20Loop hHR hEP hKW hVF h20 cf hsc _ 0 rfl (Nat.zero_le _) (st0 C) (preC_zero C)
      (Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_nil _ _ _ _)
    rw [Nat.sub_zero] at O
    exact (OutcomeP.pre (RunP.ofC (g.c20Pre cf hsc)) O).le hb
  · have hv : vec20 C = .error 2 := by
      unfold vec20
      rw [if_pos hsc]
      rfl
    exact OutcomeP.ofErr hv (by decide) ((RunP.ofC (g.c20Scope cf hsc)).le (by omega))

end Ssz.RISCV64.ssz_decode_value
