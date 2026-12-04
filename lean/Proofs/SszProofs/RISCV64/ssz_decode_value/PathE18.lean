import SszProofs.RISCV64.ssz_decode_value.PathE17

/-! Group E, **loop 68** by induction on the entries left, and `e67 : E67 C`. -/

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
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The budget of a loop with one call per turn, below `kL − 2^70`. -/
theorem budE2 (C : Call) {j b : Nat} (hj : j ≤ 2 ^ 64) (hb : b ≤ 2 ^ 64) :
    j * (b + stepsFor (rank C.m C.a - 1)) + 1000 ≤ kL C - 2 ^ 70 := by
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

section
variable {C : Call} (g : Good C)
include g

/-- **Loop 68**, by induction on the entries left. -/
theorem loop68 (hHR : HoldsOfResult) (hEP : CallErrPos) (hCF : CallFit) (h30 : Is30 C)
    (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) (hes : (en C).sszSize = 0) {count : Nat}
    (vt : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok count) (cl : count < 2 ^ 62)
    (hc : checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count = .ok ()) :
    ∀ j k st, k + j = count → (List.range k).foldlM (g68 C count) (nst C count) = .ok st →
      WalkStoresIn C.m C.a st →
      OutcomeP C 0x1824 (W68 C count k) (M68 C st) (tabV C count) (j * (60 + stepsFor (rank C.m C.a - 1)) + 10) := by
  have sp := span_ge
  have tf := tab_fit vt
  have scl := Good.scopeLtE g h30
  intro j
  induction j with
  | zero =>
    intro k st hk hp _
    have e : k = count := by omega
    rw [e] at hp
    have B1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := W68 C count k) (M := M68 C st) (T := 0x18a2) at_6a4
      (by omega) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; simp only [decide_eq_true_eq]; omega) (by decide))
    refine OutcomeP.ofOk (by rw [tabV_eq hc]; exact hp) ((RunP.ofC B1).mono (fun _ _ h => h) (fun _ h => h)
      (by unfold viewOk keep; wkrF) (fun _ h => ⟨h.1, h.2.1.1⟩) |>.le (by omega))
  | succ j ih =>
    intro k st hk hp hW
    have hkc : k < count := by omega
    have hcall := call68T g h30 hs hes vt hc hkc hp
    have hle : start68 C k ≤ stop68 C count k := start_le_stop hc hkc
    have hst : stop68 C count k < 2 ^ 64 := by
      unfold stop68 Ssz.Proofs.Reference.CallSite.DecodeRel.nestedStop
      split
      · have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m (pos C.m C.a + 4 * (k + 1)); omega
      · omega
    have H := head68 g (st := st) cl hkc tf
    have S := (RunP.ofC H).trans (call68 g hHR hCF hcall hle hst hW)
    have bud2 : (j + 1) * (60 + stepsFor (rank C.m C.a - 1)) =
        j * (60 + stepsFor (rank C.m C.a - 1)) + (60 + stepsFor (rank C.m C.a - 1)) := by
      rw [Nat.add_mul, Nat.one_mul]
    rcases hres : childOf C (nd C).element (sl68 st) (stop68 C count k - start68 C k) st with x | st2
    · rw [hres] at S
      obtain ⟨hx0, hx64⟩ := hEP C.m C.a _ _ _ st x g.ent hcall (by rw [← childOf_eq]; exact hres)
      have hv : tabV C count = .error x := by rw [tabV_eq hc]; exact foldR_err hkc hp hres
      exact OutcomeP.ofErr hv hx64 ((S.trans (RunP.ofC (err68 g (count := count) (k := k) hx0 hx64))).le
        (by omega))
    · rw [hres] at S
      have hW2 : WalkStoresIn C.m C.a st2 :=
        Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_call g.ent hcall (by rw [← childOf_eq]; exact hres) hW
      have O := ih (k + 1) st2 (by omega) (foldR_succ hp hres) hW2
      refine (OutcomeP.pre (S.trans (RunP.ofC (ok68 g (count := count) (k := k) (st2 := st2))))
        (O.weak (fun _ _ h => h) ?_)).le (by omega)
      intro mem H
      exact ⟨H.1, ⟨H.2.1 st2 rfl, sinOf g hW2⟩, H.2.2⟩

/-- **`E67`**: label 67 and loop 68. -/
theorem e67 (hHR : HoldsOfResult) (hEP : CallErrPos) (hCF : CallFit) (h30 : Is30 C)
    (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) (hP : PartW C) : E67 C := by
  intro count hes vt cl hc
  have P := pre67 g hP cl
  have hW : WalkStoresIn C.m C.a (nst C count) := wsPR g hP _ _ (nst_writes C count)
  have L := loop68 g hHR hEP hCF h30 hs hes vt cl hc count 0 (nst C count) (by omega) rfl hW
  have bd := budE2 C (j := count) (b := 60) (by omega) (by omega)
  exact (OutcomeP.pre (RunP.ofC P) L).le (by omega)

end

/-- `NestedPart` from the reference (`nested_part`). -/
theorem nestedPart_of : NestedPart := fun C g hpl hk hw =>
  Ssz.Proofs.Reference.DecodeRequests.nested_part C.m C.a g.ent hw hpl hk

/-- **Group E** (labels 50 to 68, with the self calls of loops 52 and 68). No hypotheses:
the reference requests of the call are served (`holdsOfResult`, `callErrPos`, `callFit`,
`write_call_fresh`). -/
theorem groupE : GroupEP := by
  intro C g h30 k1 k2 k3
  have hHR := holdsOfResult
  have hEP := callErrPos
  have hCF := callFit
  have hs := (Good.seqKindE g) h30 k1 k2 k3
  have hkL := (Good.kLgeE g)
  have hP : PartW C := Good.partWE g h30 k1 placeBase_of nestedPart_of
  have HF : EFix C := eFix g h30 hs hP (e52 g hHR hEP hCF h30 hs hP)
  have HT : ETab C := eTab g (e67 g hHR hEP hCF h30 hs hP)
  show OutcomeP C 0x12a8 (V30 C) (ME C) (decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C)
    (scope C.m C.a) (endAddr C.m C.a) (stA C)) (kL C)
  rw [decPart_elems g k1 k2 k3]
  show OutcomeP C 0x12a8 (V30 C) (ME C) (vE C) (kL C)
  have P := pre50 g hs
  by_cases hes : (en C).sszSize = 0
  · rcases hs with hv | hl
    · exact (OutcomeP.preE P (vec60 g h30 hv hes HT)).leE (by omega)
    · exact (OutcomeP.preE P (list62 g h30 hl hes (e55 g hP) HT)).leE (by omega)
  · exact (OutcomeP.preE P (fix50 g h30 hs hes (e55 g hP) HF)).leE (by omega)

end Ssz.RISCV64.ssz_decode_value.PathE

