import SszProofs.RISCV64.ssz_decode_value.PathF15
import SszProofs.Reference.DecodeRequests2

/-! Group F assembled: `GroupFP` (label 40 with per-state runs).

- `bud47 C`: the budget of labels 47 and 49; `rest47_all`: `Rest47 C (bud47 C)`.
- `budget40`: the whole label 40 fits `kL C`.
- `groupFP_of`: `GroupFP` from the call hypotheses `HoldsOfResult`, `CallErrPos`,
  `KidWriteW`, `KidFit`.
- The call hypotheses from the reference (`DecodeRequests2`): `holdsOfResultF`,
  `callErrPosF`, `kidWriteWF`, `kidFitF`; **`groupFP : GroupFP`**.
-/

namespace Ssz.RISCV64.ssz_decode_value

open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference

/-- The budget of labels 47 and 49. -/
def bud47 (C : Call) : Nat := (nd C).length * U47 C + (1 + (nd C).length * U49 C)

theorem stepsFor_succ' {r : Nat} (h : 1 ≤ r) : stepsFor r = stepsFor (r - 1) * 2 ^ 72 := by
  unfold stepsFor
  rw [← Nat.pow_add]; congr 1; omega

/-- Labels 47 and 49 within `bud47`. -/
theorem rest47_all (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWriteW) (hKF : KidFit)
    {C : Call} (g : Good C) (h40 : Is40 C) : Rest47 C (bud47 C) :=
  rest47_of g h40 (fun _ hpass hSI _ hi hv hb hfo hchk => g.b49 hHR hEP hKW hKF h40 hpass hSI hi hv hb hfo hchk)

/-- The whole of label 40 fits the budget of a path. -/
theorem budget40 {C : Call} (g : Good C) (h40 : Is40 C) :
    12 + ((nd C).length * callBudF C + (2 + (bud47 C + 30))) ≤ kL C := by
  obtain ⟨sEl, -, -, -⟩ := g.small h40.kind
  have hr := rank_pos C.m C.a
  have e := stepsFor_succ' hr
  generalize hS : stepsFor (rank C.m C.a - 1) = S at e
  have hS72 : 2 ^ 72 ≤ S := by
    rw [← hS]; unfold stepsFor; exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold kL bodyBudget stepBound bud47 callBudF U47 U49
  rw [e, hS]
  generalize (nd C).length = n at sEl ⊢
  have hn : n ≤ 2 ^ 59 := by omega
  have h1 : n * S ≤ 2 ^ 59 * S := Nat.mul_le_mul_right _ hn
  have h2 : n * n ≤ 2 ^ 59 * 2 ^ 59 := Nat.mul_le_mul hn hn
  have e1 : n * (40 + S) = 40 * n + n * S := by ring
  have e2 : n * (6 * n + 60) = 6 * (n * n) + 60 * n := by ring
  have e3 : n * (6 * n + 80 + S) = 6 * (n * n) + 80 * n + n * S := by ring
  rw [e1, e2, e3]
  omega

/-- **Group F** from the call hypotheses. -/
theorem groupFP_of (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWriteW) (hKF : KidFit) : GroupFP := by
  intro C g h40
  have hU : 16 ≤ callBudF C := by unfold callBudF; omega
  exact out40_of g hU passPos h40 (fun k b hk hv hJ => iter41F g hHR hEP hKW hKF h40 hk hv hJ)
    (j44_of g passPos h40 (rest47_all hHR hEP hKW hKF g h40)) (budget40 g h40)

/-! ## The call hypotheses from the reference -/

/-- RC1 (`DecodeRequests2.holds_of_result`). -/
theorem holdsOfResultF : HoldsOfResult := fun m a he hw m'' hres st hst =>
  Ssz.Proofs.Reference.DecodeRequests2.holds_of_result m a he hw m'' hres st hst

/-- RC3 (`DecodeRequests2.child_err`). -/
theorem callErrPosF : CallErrPos := fun m a j t sc st' c he h hw =>
  Ssz.Proofs.Reference.DecodeRequests2.child_err m a j t sc st' c he h hw

/-- RC2 with the store invariant (`DecodeRequests2.write_call_fresh`). -/
theorem kidWriteWF : KidWriteW := fun _ g hw _ _ _ _ hcall si _ _ hs =>
  Ssz.Proofs.Reference.DecodeRequests2.write_call_fresh g.ent hw hcall si hs

/-- RC4 (`DecodeRequests2.top_fit`). -/
theorem kidFitF : KidFit := fun C g _ _ _ _ hcall =>
  Ssz.Proofs.Reference.DecodeRequests2.top_fit C.m C.a g.ent hcall

/-- **Group F** (label 40, the container passes), with per-state runs. -/
theorem groupFP : GroupFP := groupFP_of holdsOfResultF callErrPosF kidWriteWF kidFitF

end Ssz.RISCV64.ssz_decode_value
