import SszProofs.RISCV64.ssz_decode_value.PubGF9

/-! Group F for two calls, part 10: `NEXT_END` for two calls (`pair_neNone`, `pair_neNext`, the loop by
induction `neLoopPair`), and the spans and bodies of the two calls are the same walk (`spF_same`,
`bodSame`, `gf_kid₂`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall FieldsAt fields_err fields_eq)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.Frame

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

set_option hygiene false in
local macro "endF" : tactic =>
  `(tactic| (rw [hA] at r₂; exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2))

set_option hygiene false in
local macro "agrF" : tactic =>
  `(tactic| (simp only [h.base, h.sp, Agree2.sp1 h, Agree2.cur h, Agree2.ctx h, Agree2.node h, fAddr_same g₁ h]))

section
variable {C₁ C₂ : Call}

/-! ## `NEXT_END` for two calls -/

theorem pair_nePre {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (g₁ : Good C₁)
    (g₂ : Good C₂) (h : Agree2 C₁ C₂) {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} (hM₁ : NM C₁ M₁) (hM₂ : NM C₂ M₂)
    {i : Nat} (r2₁ : R₁ 2 = some (sp1 C₁)) (r2₂ : R₂ 2 = some (sp1 C₂))
    (r26₁ : R₁ 26 = some (ofN (fAddr C₁ i))) (r26₂ : R₂ 26 = some (ofN (fAddr C₂ i))) :
    RunPair C₁ C₂ N R₁ R₂ M₁ M₂ (N + 6) (nlv R₁ (ofN (fAddr C₁ (i + 1))) (ofN (fAddr C₁ (nd C₁).length)))
      (nlv R₂ (ofN (fAddr C₂ (i + 1))) (ofN (fAddr C₂ (nd C₁).length))) M₁ M₂ := by
  have r₁ := nePre_acc g₁ L hN ev hM₁ r2₁ r26₁
  have r₂ := nePre_acc g₂ L hN ev hM₂ r2₂ r26₂
  rw [Agree2.nd g₁ h] at r₂
  have hA : nePre_acc_A (C := C₂) (N := N) = nePre_acc_A (C := C₁) (N := N) := by unfold nePre_acc_A; agrF
  endF

theorem neLoopPair {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (g₁ : Good C₁)
    (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop}
    (hM₁ : NM C₁ M₁) (hM₂ : NM C₂ M₂) {j : Nat} (hj : j ≤ (nd C₁).length) :
    ∀ d l, l + d = j → (∀ (m : Nat) (hm : m < (fRecs C₁).length), l ≤ m → m < j → fieldVariable (fRecs C₁)[m] = false) →
      RunPair C₁ C₂ (N + 6) (nlv R₁ (ofN (fAddr C₁ l)) (ofN (fAddr C₁ (nd C₁).length)))
        (nlv R₂ (ofN (fAddr C₂ l)) (ofN (fAddr C₂ (nd C₁).length))) M₁ M₂ (N + 6)
        (nlv R₁ (ofN (fAddr C₁ j)) (ofN (fAddr C₁ (nd C₁).length)))
        (nlv R₂ (ofN (fAddr C₂ j)) (ofN (fAddr C₂ (nd C₁).length))) M₁ M₂ := by
  intro d
  induction d with
  | zero =>
    intro l hl _
    rw [Nat.add_zero] at hl; subst hl
    exact RunPair.ofRun (by simp) (by simp) (ssz_encode_value.E.Run.refl _ _ _) (ssz_encode_value.E.Run.refl _ _ _)
  | succ d ih =>
    intro l hl hf
    have hln : l < (nd C₁).length := by omega
    have hlk : l < (fRecs C₁).length := by rw [fRecs_len]; exact hln
    have hfv : fieldVariable (fRecs C₁)[l] = false := hf l hlk (le_refl _) (by omega)
    have h40₂ := (Agree2.is40 g₁ h).mpr h40
    have hlk₂ := gf_k₂ g₁ h h40 hlk
    have r₁ := neIter_acc g₁ L hN ev h40 hM₁ hlk hfv (R := R₁)
    have r₂ := neIter_acc g₂ L hN ev h40₂ hM₂ hlk₂ (gf_var₂ g₁ h h40 hlk hfv) (R := R₂)
    rw [Agree2.nd g₁ h] at r₂
    have hA : neIter_acc_A (C := C₂) (N := N) (l := l) = neIter_acc_A (C := C₁) (N := N) (l := l) := by
      unfold neIter_acc_A; agrF
    rw [hA] at r₂
    exact (RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2).trans
      (ih (l + 1) (by omega) (fun m hm h1 h2 => hf m hm (by omega) h2))

theorem pair_neTailNone {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (g₁ : Good C₁)
    (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop}
    (r23₁ : R₁ 23 = some (ofN (scope C₁.m C₁.a))) (r23₂ : R₂ 23 = some (ofN (scope C₂.m C₂.a))) :
    RunPair C₁ C₂ (N + 6) (nlv R₁ (ofN (fAddr C₁ (nd C₁).length)) (ofN (fAddr C₁ (nd C₁).length)))
      (nlv R₂ (ofN (fAddr C₂ (nd C₁).length)) (ofN (fAddr C₂ (nd C₁).length))) M₁ M₂ (N + 76)
      (neOut R₁ 0 (ofN (scope C₁.m C₁.a))) (neOut R₂ 0 (ofN (scope C₂.m C₂.a))) M₁ M₂ := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have r₁ := neTailNone_acc g₁ L hN ev h40 r23₁ (R := R₁) (M := M₁)
  have r₂ := neTailNone_acc g₂ L hN ev h40₂ r23₂ (R := R₂) (M := M₂)
  rw [Agree2.nd g₁ h] at r₂
  have hA : neTailNone_acc_A (C := C₂) (N := N) = neTailNone_acc_A (C := C₁) (N := N) := by
    unfold neTailNone_acc_A; agrF
  endF

theorem pair_neTailNext {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (g₁ : Good C₁)
    (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop}
    (hM₁ : NM C₁ M₁) (hM₂ : NM C₂ M₂) {j : Nat} (hj : j < (fRecs C₁).length)
    (r2₁ : R₁ 2 = some (sp1 C₁)) (r2₂ : R₂ 2 = some (sp1 C₂)) (hv : fieldVariable (fR C₁ j hj) = true)
    (hq : pos C₁.m C₁.a + (fR C₁ j hj).sszOffset + 4 ≤ endAddr C₁.m C₁.a) :
    RunPair C₁ C₂ (N + 6) (nlv R₁ (ofN (fAddr C₁ j)) (ofN (fAddr C₁ (nd C₁).length)))
      (nlv R₂ (ofN (fAddr C₂ j)) (ofN (fAddr C₂ (nd C₁).length))) M₁ M₂ (N + 36 + 40)
      (neOut R₁ (ofN (fAddr C₁ j)) (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset))))
      (neOut R₂ (ofN (fAddr C₂ j)) (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)))) M₁ M₂ := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hj₂ := gf_k₂ g₁ h h40 hj
  have hf : fR C₂ j hj₂ = fR C₁ j hj := fR_same g₁ h h40 hj₂ hj
  have hu : u32At C₂.m (pos C₂.m C₂.a + (fR C₂ j hj₂).sszOffset) =
      u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset) := by
    rw [Agree2.pos g₁ h, hf]; exact gf_u32 g₁ h (by omega) hq
  have r₁ := neTailNext_acc g₁ L hN ev h40 hM₁ hj r2₁ hv hq (R := R₁)
  have r₂ := neTailNext_acc g₂ L hN ev h40₂ hM₂ hj₂ r2₂ (gf_var₂ g₁ h h40 hj hv)
    (by rw [Agree2.pos g₁ h, hf, Agree2.endAddr g₁ h]; exact hq) (R := R₂)
  rw [Agree2.nd g₁ h, hu] at r₂
  have hA : neTailNext_acc_A (C := C₂) (N := N) (j := j) hj₂ = neTailNext_acc_A (C := C₁) (N := N) (j := j) hj := by
    unfold neTailNext_acc_A; simp only [h.base, h.sp, Agree2.sp1 h, Agree2.pos g₁ h, hf, fAddr_same g₁ h]
  endF

/-- `NEXT_END` with no variable field after `i`, for two calls. -/
theorem pair_neNone {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (g₁ : Good C₁)
    (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop}
    (hM₁ : NM C₁ M₁) (hM₂ : NM C₂ M₂) {i : Nat} (hi : i < (fRecs C₁).length)
    (r2₁ : R₁ 2 = some (sp1 C₁)) (r2₂ : R₂ 2 = some (sp1 C₂))
    (r23₁ : R₁ 23 = some (ofN (scope C₁.m C₁.a))) (r23₂ : R₂ 23 = some (ofN (scope C₂.m C₂.a)))
    (r26₁ : R₁ 26 = some (ofN (fAddr C₁ i))) (r26₂ : R₂ 26 = some (ofN (fAddr C₂ i)))
    (hf : ∀ (m : Nat) (hm : m < (fRecs C₁).length), i < m → fieldVariable (fRecs C₁)[m] = false) :
    RunPair C₁ C₂ N R₁ R₂ M₁ M₂ (N + 76) (neOut R₁ 0 (ofN (scope C₁.m C₁.a)))
      (neOut R₂ 0 (ofN (scope C₂.m C₂.a))) M₁ M₂ := by
  have hil : i < (nd C₁).length := by rw [← fRecs_len]; exact hi
  have P := pair_nePre L hN ev g₁ g₂ h hM₁ hM₂ r2₁ r2₂ r26₁ r26₂
  have Lp := neLoopPair L hN ev g₁ g₂ h h40 hM₁ hM₂ (R₁ := R₁) (R₂ := R₂) (j := (nd C₁).length) (le_refl _)
    ((nd C₁).length - (i + 1)) (i + 1) (by omega) (fun m hm h1 _ => hf m hm (by omega))
  exact (P.trans Lp).trans (pair_neTailNone L hN ev g₁ g₂ h h40 r23₁ r23₂)

/-- `NEXT_END`, the next variable field `j` after `i`, for two calls. -/
theorem pair_neNext {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (g₁ : Good C₁)
    (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop}
    (hM₁ : NM C₁ M₁) (hM₂ : NM C₂ M₂) {i j : Nat} (hj : j < (fRecs C₁).length) (hij : i < j)
    (r2₁ : R₁ 2 = some (sp1 C₁)) (r2₂ : R₂ 2 = some (sp1 C₂))
    (r26₁ : R₁ 26 = some (ofN (fAddr C₁ i))) (r26₂ : R₂ 26 = some (ofN (fAddr C₂ i)))
    (hv : fieldVariable (fR C₁ j hj) = true)
    (hf : ∀ (m : Nat) (hm : m < (fRecs C₁).length), i < m → m < j → fieldVariable (fRecs C₁)[m] = false)
    (hq : pos C₁.m C₁.a + (fR C₁ j hj).sszOffset + 4 ≤ endAddr C₁.m C₁.a) :
    RunPair C₁ C₂ N R₁ R₂ M₁ M₂ (N + 36 + 40)
      (neOut R₁ (ofN (fAddr C₁ j)) (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset))))
      (neOut R₂ (ofN (fAddr C₂ j)) (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)))) M₁ M₂ := by
  have hjn : j < (nd C₁).length := by rw [← fRecs_len]; exact hj
  have P := pair_nePre L hN ev g₁ g₂ h hM₁ hM₂ r2₁ r2₂ r26₁ r26₂
  have Lp := neLoopPair L hN ev g₁ g₂ h h40 hM₁ hM₂ (R₁ := R₁) (R₂ := R₂) (j := j) hjn.le (j - (i + 1)) (i + 1) (by omega)
    (fun m hm h1 h2 => hf m hm (by omega) h2)
  exact (P.trans Lp).trans (pair_neTailNext L hN ev g₁ g₂ h h40 hM₁ hM₂ hj r2₁ r2₂ hv hq)

/-! ## The spans and the bodies of the two calls are the same walk -/

theorem posF_same (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {i k : Nat} (hP : PosF C₁ i k) :
    PosF C₂ i k := by
  obtain ⟨hi, hv, he⟩ := hP
  refine ⟨gf_k₂ g h h40 hi, gf_var₂ g h h40 hi hv, ?_⟩
  have e := fRecs_same g h h40
  have hVL : VL C₂ = VL C₁ := by unfold VL; rw [e]
  show ((fRecs C₂).drop i).filter fieldVariable = (VL C₂).drop k
  rw [hVL, e]; exact he

/-- Every variable field's offset lies in the bytes pass 1 read. -/
theorem vl_off (g : Good C₁) (h40 : Is40 C₁) {st1 : DState}
    (hpass : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {f : TypeField} (hf : f ∈ VL C₁) :
    pos C₁.m C₁.a + f.sszOffset + 4 ≤ st1.pos ∧ st1.pos ≤ endAddr C₁.m C₁.a := by
  have hf' := List.mem_filter.mp hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf'.1
  exact g.offFit h40 hpass hi hf'.2

theorem spF_same (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hpass : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1) :
    spF C₂ = spF C₁ := by
  rw [spF_eq, spF_eq]
  have hVL : VL C₂ = VL C₁ := by unfold VL; rw [fRecs_same g h h40]
  rw [hVL, Agree2.pos g h, Agree2.scope g h]
  apply Ssz.Proofs.Reference.DecodeAgree.varSpans_eq
  intro f hf
  have ho := vl_off g h40 hpass hf
  exact gf_u32 g h (by omega) (by omega)

theorem passSame_full (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) :
    decFixedPass (D C₂.m C₂.a) (childOf C₂) (sl C₂).p (endAddr C₂.m C₂.a) (fRecs C₂) (stA C₂) =
    decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) := by
  have e := passSame g h h40 (fRecs C₁).length (le_refl _)
  rw [List.take_of_length_le (le_refl _), List.take_of_length_le (by rw [fRecs_same g h h40])] at e
  exact e

theorem bodSame (g₁ : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hpass : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    (hchk : checkSpans (spF C₁) = .ok ()) {f0 : TypeField} {rest : List TypeField} (hfl : VL C₁ = f0 :: rest)
    (hfirst : u32At C₁.m (pos C₁.m C₁.a + f0.sszOffset) = st1.pos - pos C₁.m C₁.a) :
    ∀ k, k ≤ (spF C₁).length →
      decBodies (childOf C₂) (sl C₂).p ((spF C₂).take k) st1 = decBodies (childOf C₁) (sl C₁).p ((spF C₁).take k) st1 := by
  rw [spF_same g₁ h h40 hpass, Agree2.sl g₁ h]
  intro k
  induction k with
  | zero => intro _; unfold decBodies; simp
  | succ k ih =>
    intro hk
    have hkS : k < (spF C₁).length := by omega
    have ih := ih (by omega)
    rcases hp : decBodies (childOf C₁) (sl C₁).p ((spF C₁).take k) st1 with x | st
    · have e1 := bod_err (sp := (spF C₁).take (k + 1)) (k := k)
        (by rw [List.take_take, Nat.min_eq_left (by omega)]; exact hp)
      have e2 := bod_err (c := childOf C₂) (sp := (spF C₁).take (k + 1)) (k := k)
        (by rw [List.take_take, Nat.min_eq_left (by omega)]; rw [ih]; exact hp)
      rw [e1, e2]
    · have hcall := g₁.kidVar h40 hpass hfl hfirst hchk hkS hp
      rw [bod_succ hkS hp, bod_succ hkS (ih.trans hp)]
      exact childOfAgree g₁ h hcall

end

end Ssz.RISCV64.ssz_decode_value.Pub
