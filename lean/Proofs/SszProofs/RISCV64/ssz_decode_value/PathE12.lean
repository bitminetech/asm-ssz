import SszProofs.RISCV64.ssz_decode_value.PathE11
import SszProofs.RISCV64.ssz_decode_value.PathF2
import SszProofs.RISCV64.ssz_decode_value.SelfCall3
import SszProofs.Reference.DecodeRequests2

/-! Group E, the tools of the loops with calls (52 and 68).

- The served reference requests: `holdsOfResult` (RC1 `holds_of_result`), `callErrPos` (RC3
  `child_err`), `callFit` (`top_fit`: the numbers of a child call lie below 2^64). RC2
  `write_call_fresh` is used at each call with the loop's `WalkStoresIn`.
- `foldR_succ`, `foldR_err`: a fold over `List.range` one entry further.
- `sinOf`, `wsPR`: `SIn` from the reference's `WalkStoresIn`; the `PartRef` store in the value region
  (`walkStoresIn_call`).
- `decE`, `budE`: the decrement and the step budget of a loop. -/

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
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The bounds of a child call (served as `top_fit`): the numbers of a child call of the top step lie
below 2^64 (the slot words, the scope, and the cursor words of the walk state). -/
def CallFit : Prop :=
  ∀ (m : Bytes) (a : Args) (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState), entry m a →
    TopCall m a j t sc st' →
      (t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64) ∧ st'.pos < 2 ^ 64 ∧
        ((writes m a = true ∨ (nodeRec (D m a) j).sszSize = 0) → t.p < 2 ^ 64 ∧ st'.next < 2 ^ 64)

theorem callFit : CallFit := fun m a _ _ _ _ he h => Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he h

theorem holdsOfResult : HoldsOfResult := fun m a he hw m'' hres st hst =>
  Ssz.Proofs.Reference.DecodeRequests2.holds_of_result m a he hw m'' hres st hst

theorem callErrPos : CallErrPos := fun m a j t sc st' c he h hw =>
  Ssz.Proofs.Reference.DecodeRequests2.child_err m a j t sc st' c he h hw

/-! ## Folds over `List.range` -/

theorem foldR_succ {F : DState → Nat → Except Nat DState} {s0 st st2 : DState} {k : Nat}
    (h : (List.range k).foldlM F s0 = .ok st) (h2 : F st k = .ok st2) :
    (List.range (k + 1)).foldlM F s0 = .ok st2 := by
  rw [List.range_succ, List.foldlM_append, h]
  show List.foldlM F st [k] = _
  show (F st k >>= fun s => List.foldlM F s []) = _
  rw [h2]; rfl

theorem foldR_err {F : DState → Nat → Except Nat DState} {s0 st : DState} {k n c : Nat} (hk : k < n)
    (h : (List.range k).foldlM F s0 = .ok st) (h2 : F st k = .error c) :
    (List.range n).foldlM F s0 = .error c := by
  obtain ⟨rest, hr⟩ := Ssz.Proofs.Reference.CallSite.DecodeRel.range_split k n hk
  rw [hr, List.foldlM_append, h]
  show List.foldlM F st (k :: rest) = _
  show (F st k >>= fun s => List.foldlM F s rest) = _
  rw [h2]; rfl

/-! ## Numbers -/

theorem decE {a : Nat} (h : 0 < a) (ha : a < 2 ^ 64) : ofN a + 0xffffffffffffffff = ofN (a - 1) := by
  rw [show (0xffffffffffffffff : Addr) = ofN 18446744073709551615 from rfl, ← BitVec.ofNat_add,
    show a + 18446744073709551615 = (a - 1) + 2 ^ 64 by omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_right]

theorem ofN_ne0E {c : Nat} (h0 : c ≠ 0) (h : c < 2 ^ 64) : ofN c ≠ 0 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_ofN_small h] at this
  exact h0 this

/-- The budget of a loop with one call per turn. -/
theorem budE (C : Call) {j b : Nat} (hj : j ≤ 2 ^ 64) (hb : b ≤ 2 ^ 64) :
    j * (b + stepsFor (rank C.m C.a - 1)) + 1000 ≤ kL C - 200 := by
  obtain ⟨r, hr⟩ : ∃ r, rank C.m C.a = r + 1 := ⟨rank C.m C.a - 1, by have := rank_pos C.m C.a; omega⟩
  have e1 : stepsFor (rank C.m C.a) = 2 ^ 72 * stepsFor (rank C.m C.a - 1) := by
    rw [hr, show r + 1 - 1 = r by omega]
    unfold stepsFor
    rw [show 72 * (r + 1 + 1) = 72 + 72 * (r + 1) by omega, Nat.pow_add]
  have e2 : 2 ^ 72 ≤ stepsFor (rank C.m C.a - 1) := by
    unfold stepsFor; exact Nat.pow_le_pow_right (by decide) (by omega)
  have e3 : kL C = stepsFor (rank C.m C.a) - 50 - 16 := by unfold kL bodyBudget stepBound; rfl
  generalize stepsFor (rank C.m C.a - 1) = S at *
  have m1 : j * (b + S) ≤ 2 ^ 64 * b + 2 ^ 64 * S := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ hj
  omega

/-! ## Stores of an accepted child call -/

section
variable {C : Call} (g : Good C)
include g

/-- The reference's `WalkStoresIn` gives `SIn`. -/
theorem sinOf {st : DState} (h : Ssz.Proofs.Reference.DecodeRequests.WalkStoresIn C.m C.a st) : SIn C st := by
  intro hw p x hx
  obtain ⟨-, h2⟩ := h hw p x hx
  exact (vr_iff C (ofN p)).mpr h2

/-- The `PartRef` store of a part: its bytes lie below 2^64 and in the value region. -/
theorem wsPR (hP : PartW C) {st : DState} (c n : Nat)
    (hst : st.writes = [(rA C, partRefBytes (c - bA C) n)]) :
    Ssz.Proofs.Reference.DecodeRequests.WalkStoresIn C.m C.a st := by
  intro hw x b hx
  obtain ⟨_, hr, hreg, _⟩ := hP hw
  rw [hst, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    Ssz.Proofs.Reference.DecodeComposes.partRefBytes_size] at hx
  by_cases hin : rA C ≤ x ∧ x < rA C + 16
  · have := hreg (x - rA C) (by omega)
    rw [Nat.add_sub_cancel' hin.1, vr_iff] at this
    exact ⟨by omega, this⟩
  · rw [if_neg hin] at hx; cases hx

end

end Ssz.RISCV64.ssz_decode_value.PathE
