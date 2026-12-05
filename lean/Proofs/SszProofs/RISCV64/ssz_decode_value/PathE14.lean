import SszProofs.RISCV64.ssz_decode_value.PathE13

/-! Group E, **loop 52** by induction on the entries left, and `e52 : E52 C`. -/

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
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C : Call} (g : Good C)
include g

/-- After the call of entry `k`: a refusal goes to 280 (0x16b8 → 0x18fe). -/
theorem err52 {k x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) :
    RunC C 0x16b8 (A52 C k x) (AfterM C (.error x) (fun _ => True)) 0x18fe (viewErr C x) (Frm C) 1 := by
  have sp := span_ge
  have B1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (A52 C k x) 0 (some 0))
    (M := AfterM C (.error x) (fun _ => True)) (T := 0x18fe) (vx := ofN x) (vy := ofN 0) at_538 (by omega) (by decide)
    rfl rfl (by rw [tk_ne hx64 (by decide)]; simpa using hx0) (by decide)))
  exact B1.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewErr keep; wkrF) (fun _ h => h.1)

/-- After the call of entry `k`: on acceptance the next entry (0x16b8 → 0x169a). -/
theorem ok52 (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) {k : Nat} (hk : k < cnt C)
    {st2 : DState} :
    RunC C 0x16b8 (A52 C k 0) (AfterM C (.ok st2) (fun _ => True)) 0x169a (W52 C (k + 1))
      (AfterM C (.ok st2) (fun _ => True)) 5 := by
  have sp := span_ge
  have hel := Good.elemLtE g hs
  have cl : cnt C < 2 ^ 64 := by
    have := Good.scopeLtE g h30
    unfold cnt; have := Nat.div_le_self (scope C.m C.a) (en C).sszSize; omega
  have B1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (A52 C k 0) 0 (some 0))
    (M := AfterM C (.ok st2) (fun _ => True)) (vx := ofN 0) (vy := ofN 0) at_538 (by omega) (by decide)
    rfl rfl (by decide)))
  have B2 := RunC.snoc B1 (ldNode g (j := (nd C).element) (k := 32) at_53c (by omega) (by decide) (by decide) hel
    rfl rfl (by decide) (by decide) (fun _ h => h.1))
  have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.add (val := ofN ((stA C).next + (k + 1) * (en C).memSize))
    at_540 (by omega) (by decide) (by decide) rfl rfl
    (by
      show ofN ((stA C).next + k * (en C).memSize) + ofN (en C).memSize = _
      rw [← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc])))
  have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (cnt C - (k + 1))) at_542 (by omega)
    (by decide) (by decide) rfl
    (by rw [decE (by omega) (by omega), Nat.sub_sub])))
  have B5 := RunC.snoc B4 (RunC.f1 (ssz_encode_value.E.jump (T := 0x169a) at_544 (by omega) (by decide)
    (by decide)))
  exact B5.mono (fun _ _ h => h) (fun _ h => h) (by unfold W52 keep; wkrF) (fun _ h => h)

/-- **Loop 52**, by induction on the entries left. -/
theorem loop52 (hHR : HoldsOfResult) (hEP : CallErrPos) (hCF : CallFit) (h30 : Is30 C)
    (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) (hes : (en C).sszSize ≠ 0)
    (h0 : scope C.m C.a ≠ 0) (hm : scope C.m C.a % (en C).sszSize = 0) (hl : cnt C ≤ (nd C).length) :
    ∀ j k st, k + j = cnt C → (List.range k).foldlM (f52 C) (st52 C) = .ok st → WalkStoresIn C.m C.a st →
      OutcomeP C 0x169a (W52 C k) (M52 C st) (fixV C) (j * (20 + stepsFor (rank C.m C.a - 1)) + 10) := by
  have sp := span_ge
  intro j
  induction j with
  | zero =>
    intro k st hk hp _
    have e : k = cnt C := by omega
    subst e
    have B1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (W52 C (cnt C)) 0 (some 0))
      (M := M52 C st) (T := 0x18a2) (vx := ofN (cnt C - cnt C)) (vy := ofN 0) at_51a (by omega) (by decide)
      rfl rfl (by rw [Nat.sub_self]; decide) (by decide)))
    refine OutcomeP.ofOk (by rw [fixV_eq]; exact hp) ((RunP.ofC B1).mono (fun _ _ h => h) (fun _ h => h)
      (by unfold viewOk keep; wkrF) (fun _ h => ⟨h.1, h.2.1⟩) |>.le (by omega))
  | succ j ih =>
    intro k st hk hp hW
    have hkc : k < cnt C := by omega
    obtain ⟨hcall, S⟩ := call52 g hHR hCF h30 hs hes h0 hm hl hkc hp hW
    have bud := budStep (j := j) (S := stepsFor (rank C.m C.a - 1)) (a := 17 + stepsFor (rank C.m C.a - 1))
      (by omega)
    rcases hres : childOf C (nd C).element (sl52 C k) (en C).sszSize st with x | st2
    · rw [hres] at S
      obtain ⟨hx0, hx64⟩ := hEP C.m C.a _ _ _ st x g.ent hcall (by rw [← childOf_eq]; exact hres)
      have hv : fixV C = .error x := by rw [fixV_eq]; exact foldR_err hkc hp hres
      exact OutcomeP.ofErr hv hx64 ((S.trans (RunP.ofC (err52 g (k := k) hx0 hx64))).le (by omega))
    · rw [hres] at S
      have hW2 : WalkStoresIn C.m C.a st2 :=
        Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_call g.ent hcall (by rw [← childOf_eq]; exact hres) hW
      have O := ih (k + 1) st2 (by omega) (foldR_succ hp hres) hW2
      refine (OutcomeP.pre (S.trans (RunP.ofC (ok52 g h30 hs hkc))) (O.weak (fun _ _ h => h) ?_)).le (by omega)
      intro mem H
      exact ⟨H.1, H.2.1 st2 rfl, sinOf g hW2⟩

/-- **`E52`**: loop 52 from its entry state. -/
theorem e52 (hHR : HoldsOfResult) (hEP : CallErrPos) (hCF : CallFit) (h30 : Is30 C)
    (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) (hP : PartW C) : E52 C := by
  intro hes h0 hm hl
  have hW : WalkStoresIn C.m C.a (st52 C) := wsPR g hP _ _ (st52_writes C)
  have L := loop52 g hHR hEP hCF h30 hs hes h0 hm hl (cnt C) 0 (st52 C) (by omega) rfl hW
  have cl : cnt C ≤ 2 ^ 64 := by
    have := Good.scopeLtE g h30
    unfold cnt; have := Nat.div_le_self (scope C.m C.a) (en C).sszSize; omega
  have bd := budE C (j := cnt C) (b := 20) cl (by omega)
  refine (L.weak ?_ ?_).le (by omega)
  · unfold W52 keep
    simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    unfold V52 keep
    wkrF
  · intro mem H
    exact ⟨H.1, H.2, sinOf g hW⟩

end

end Ssz.RISCV64.ssz_decode_value.PathE
