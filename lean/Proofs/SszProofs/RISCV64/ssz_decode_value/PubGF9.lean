import SszProofs.RISCV64.ssz_decode_value.PubGF8

/-! Group F for two calls, part 9: pass 1 by induction (`loop41Pair`), labels 44 and 46 for two calls
(`j44Pair`), and label 40 up to the state after pass 1 (`out40Pair_of`).

- `PJ44 C₁ C₂`: from 0x14b8 after an accepted pass 1, the outcome of label 40 for both calls.
- `PRest47 C₁ C₂`: from 0x14fc, the first variable field `i0` noted, the outcome of label 40 for both
  calls (labels 47 and 49; the hypothesis of `j44Pair`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall FieldsAt fields_err fields_eq)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)
open Ssz.Proofs.Reference.EncodeComposes (fw)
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

/-! ## Bytes of the encoding -/

theorem gf_byte (g : Good C₁) (h : Agree2 C₁ C₂) {x : Nat} (h1 : pos C₁.m C₁.a ≤ x)
    (h2 : x < endAddr C₁.m C₁.a) : C₂.m (ofN x) = C₁.m (ofN x) := by
  obtain ⟨_, _, hend⟩ := g.encFacts
  have hW : Ssz.Layout.Within (pos C₁.m C₁.a) (endAddr C₁.m C₁.a - pos C₁.m C₁.a) (ofN x) := by
    unfold Ssz.Layout.Within; rw [toNat_ofN_small (by omega)]; omega
  exact h.mem _ (Or.inr (Or.inr (Or.inr (Or.inr hW))))

theorem gf_u32 (g : Good C₁) (h : Agree2 C₁ C₂) {q : Nat} (h1 : pos C₁.m C₁.a ≤ q)
    (h2 : q + 4 ≤ endAddr C₁.m C₁.a) : u32At C₂.m q = u32At C₁.m q := by
  unfold u32At readLE readLE readLE readLE readLE
  simp only [byteAt, show ∀ x, addr x = ofN x from fun _ => rfl]
  rw [gf_byte g h (x := q) h1 (by omega), gf_byte g h (x := q + 1) (by omega) (by omega),
    gf_byte g h (x := q + 1 + 1) (by omega) (by omega), gf_byte g h (x := q + 1 + 1 + 1) (by omega) (by omega)]

/-! ## The definitions -/

/-- From 0x14b8 after an accepted pass 1, the outcome of label 40 for both calls. -/
def PJ44 (C₁ C₂ : Call) : Prop :=
  ∀ st1, decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1 →
    WalkStoresIn C₁.m C₁.a st1 → WalkStoresIn C₂.m C₂.a st1 →
    OutcomePair C₁ C₂ 0x14b8 (V41 C₁ (nd C₁).length) (V41 C₂ (nd C₁).length) (M41 C₁ (nd C₁).length st1)
      (M41 C₂ (nd C₁).length st1) (verdF C₁) (verdF C₁)

/-- From 0x14fc, the first variable field `i0` noted, after an accepted pass 1 whose first offset is
the bytes read: the outcome of label 40 for both calls. -/
def PRest47 (C₁ C₂ : Call) : Prop :=
  ∀ (st1 : DState) (i0 : Nat) (hi : i0 < (fRecs C₁).length),
    decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1 →
    WalkStoresIn C₁.m C₁.a st1 → WalkStoresIn C₂.m C₂.a st1 → fieldVariable (fR C₁ i0 hi) = true →
    (∀ (i : Nat) (h : i < (fRecs C₁).length), i < i0 → fieldVariable (fRecs C₁)[i] = false) →
    u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i0 hi).sszOffset) = st1.pos - pos C₁.m C₁.a →
    OutcomePair C₁ C₂ 0x14fc (V41 C₁ i0) (V41 C₂ i0) (M41 C₁ (nd C₁).length st1)
      (M41 C₂ (nd C₁).length st1) (verdF C₁) (verdF C₁)

/-! ## The blocks of labels 44 and 46 -/

theorem pair_j44pre (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) {st1 : DState}
    (hle : pos C₁.m C₁.a ≤ st1.pos) (hp64 : st1.pos < 2 ^ 64) :
    RunPair C₁ C₂ 0x14b8 (V41 C₁ (nd C₁).length) (V41 C₂ (nd C₁).length) (M41 C₁ (nd C₁).length st1)
      (M41 C₂ (nd C₁).length st1) 0x14c4 (V44 C₁ st1) (V44 C₂ st1) (M41 C₁ (nd C₁).length st1)
      (M41 C₂ (nd C₁).length st1) := by
  have r₁ := j44pre_acc g₁ (st1 := st1) hle hp64
  have r₂ := j44pre_acc g₂ (st1 := st1) (by rw [Agree2.pos g₁ h]; exact hle) hp64
  rw [Agree2.nd g₁ h] at r₂
  have hA : j44pre_acc_A (C := C₂) = j44pre_acc_A (C := C₁) := by unfold j44pre_acc_A; agrF
  endF

theorem pair_j44noneOk (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hp64 : st1.pos < 2 ^ 64) (hle : pos C₁.m C₁.a ≤ st1.pos) (h0 : fv C₁ (nd C₁).length = 0)
    (hsc : scope C₁.m C₁.a = st1.pos - pos C₁.m C₁.a) :
    RunPair C₁ C₂ 0x14c4 (V44 C₁ st1) (V44 C₂ st1) (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1)
      0x18a2 (viewOk C₁) (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ st1 mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ st1 mem) := by
  have r₁ := j44noneOk_acc g₁ hp64 hle h0 hsc
  have r₂ := j44noneOk_acc g₂ hp64 (by rw [Agree2.pos g₁ h]; exact hle)
    (by rw [Agree2.nd g₁ h, fv_same g₁ h h40]; exact h0)
    (by rw [Agree2.scope g₁ h, Agree2.pos g₁ h]; exact hsc)
  rw [Agree2.nd g₁ h] at r₂
  have hA : j44noneOk_acc_A (C := C₂) = j44noneOk_acc_A (C := C₁) := by unfold j44noneOk_acc_A; agrF
  endF

theorem pair_j44noneBad (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hp64 : st1.pos < 2 ^ 64) (hle : pos C₁.m C₁.a ≤ st1.pos) (h0 : fv C₁ (nd C₁).length = 0)
    (hsc : ¬scope C₁.m C₁.a = st1.pos - pos C₁.m C₁.a) :
    RunPair C₁ C₂ 0x14c4 (V44 C₁ st1) (V44 C₂ st1) (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1)
      0x18fe (viewErr C₁ Status.SCOPE) (viewErr C₂ Status.SCOPE) (Frm C₁) (Frm C₂) := by
  have r₁ := j44noneBad_acc g₁ hp64 hle h0 hsc
  have r₂ := j44noneBad_acc g₂ hp64 (by rw [Agree2.pos g₁ h]; exact hle)
    (by rw [Agree2.nd g₁ h, fv_same g₁ h h40]; exact h0)
    (by rw [Agree2.scope g₁ h, Agree2.pos g₁ h]; exact hsc)
  rw [Agree2.nd g₁ h] at r₂
  have hA : j44noneBad_acc_A (C := C₂) = j44noneBad_acc_A (C := C₁) := by unfold j44noneBad_acc_A; agrF
  endF

theorem pair_j46Ok (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hle : pos C₁.m C₁.a ≤ st1.pos) (hp64 : st1.pos < 2 ^ 64) {i0 : Nat} (hi0 : i0 < (fRecs C₁).length)
    (hv0 : fieldVariable (fR C₁ i0 hi0) = true) (hfv : fv C₁ (nd C₁).length = fAddr C₁ i0)
    (hq : pos C₁.m C₁.a + (fR C₁ i0 hi0).sszOffset + 4 ≤ endAddr C₁.m C₁.a)
    (hfo : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i0 hi0).sszOffset) = st1.pos - pos C₁.m C₁.a) :
    RunPair C₁ C₂ 0x14c4 (V44 C₁ st1) (V44 C₂ st1) (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1)
      0x14fc (V41 C₁ i0) (V41 C₂ i0) (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hi0₂ := gf_k₂ g₁ h h40 hi0
  have hf : fR C₂ i0 hi0₂ = fR C₁ i0 hi0 := fR_same g₁ h h40 hi0₂ hi0
  have hu : u32At C₂.m (pos C₂.m C₂.a + (fR C₂ i0 hi0₂).sszOffset) =
      u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i0 hi0).sszOffset) := by
    rw [Agree2.pos g₁ h, hf]; exact gf_u32 g₁ h (by omega) hq
  have r₁ := j46Ok_acc g₁ h40 hle hp64 hi0 hv0 hfv hq hfo (st1 := st1)
  have r₂ := j46Ok_acc g₂ h40₂ (by rw [Agree2.pos g₁ h]; exact hle) hp64 hi0₂ (gf_var₂ g₁ h h40 hi0 hv0)
    (by rw [Agree2.nd g₁ h, fv_same g₁ h h40, fAddr_same g₁ h]; exact hfv)
    (by rw [Agree2.pos g₁ h, hf, Agree2.endAddr g₁ h]; exact hq)
    (by rw [hu, Agree2.pos g₁ h]; exact hfo) (st1 := st1)
  rw [Agree2.nd g₁ h] at r₂
  have hA : j46Ok_acc_A (C := C₂) (i0 := i0) hi0₂ = j46Ok_acc_A (C := C₁) (i0 := i0) hi0 := by
    unfold j46Ok_acc_A; simp only [h.base, Agree2.pos g₁ h, hf, fAddr_same g₁ h]
  endF

theorem pair_j46Bad (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hle : pos C₁.m C₁.a ≤ st1.pos) (hp64 : st1.pos < 2 ^ 64) {i0 : Nat} (hi0 : i0 < (fRecs C₁).length)
    (hv0 : fieldVariable (fR C₁ i0 hi0) = true) (hfv : fv C₁ (nd C₁).length = fAddr C₁ i0)
    (hq : pos C₁.m C₁.a + (fR C₁ i0 hi0).sszOffset + 4 ≤ endAddr C₁.m C₁.a)
    (hfo : ¬u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i0 hi0).sszOffset) = st1.pos - pos C₁.m C₁.a) :
    RunPair C₁ C₂ 0x14c4 (V44 C₁ st1) (V44 C₂ st1) (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1)
      0x18fe (viewErr C₁ Status.FIRST_OFFSET) (viewErr C₂ Status.FIRST_OFFSET) (Frm C₁) (Frm C₂) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hi0₂ := gf_k₂ g₁ h h40 hi0
  have hf : fR C₂ i0 hi0₂ = fR C₁ i0 hi0 := fR_same g₁ h h40 hi0₂ hi0
  have hu : u32At C₂.m (pos C₂.m C₂.a + (fR C₂ i0 hi0₂).sszOffset) =
      u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i0 hi0).sszOffset) := by
    rw [Agree2.pos g₁ h, hf]; exact gf_u32 g₁ h (by omega) hq
  have r₁ := j46Bad_acc g₁ h40 hle hp64 hi0 hv0 hfv hq hfo (st1 := st1)
  have r₂ := j46Bad_acc g₂ h40₂ (by rw [Agree2.pos g₁ h]; exact hle) hp64 hi0₂ (gf_var₂ g₁ h h40 hi0 hv0)
    (by rw [Agree2.nd g₁ h, fv_same g₁ h h40, fAddr_same g₁ h]; exact hfv)
    (by rw [Agree2.pos g₁ h, hf, Agree2.endAddr g₁ h]; exact hq)
    (by rw [hu, Agree2.pos g₁ h]; exact hfo) (st1 := st1)
  rw [Agree2.nd g₁ h] at r₂
  have hA : j46Bad_acc_A (C := C₂) (i0 := i0) hi0₂ = j46Bad_acc_A (C := C₁) (i0 := i0) hi0 := by
    unfold j46Bad_acc_A; simp only [h.base, Agree2.pos g₁ h, hf, fAddr_same g₁ h]
  endF

/-- Labels 44 and 46 for two calls. -/
theorem j44Pair (hPP : PassPos) (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) (hR : PRest47 C₁ C₂) : PJ44 C₁ C₂ := by
  intro st1 hpass hSI₁ hSI₂
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hkd := h40.kind
  obtain ⟨-, -, -, he63⟩ := g₁.small hkd
  obtain ⟨hpos, hpe⟩ := hPP C₁ g₁ h40 (fRecs C₁).length (le_refl _) st1
    (by rw [List.take_of_length_le (le_refl _)]; exact hpass)
  rw [List.take_of_length_le (le_refl _)] at hpos
  have hsp := stA_pos C₁
  have hle : pos C₁.m C₁.a ≤ st1.pos := by omega
  have hp64 : st1.pos < 2 ^ 64 := by omega
  have P := pair_j44pre g₁ g₂ h hle hp64
  rcases fv_spec g₁.ent (fRecs C₁).length (le_refl _) with ⟨h0, hall⟩ | ⟨i0, hi0, hv0, hb0, hfv⟩
  · have h0' : fv C₁ (nd C₁).length = 0 := by rw [← fRecs_len]; exact h0
    have hfil := filter_nil hall
    have hv : verdF C₁ = if scope C₁.m C₁.a ≠ st1.pos - (stA C₁).pos then .error Status.SCOPE else .ok st1 := by
      unfold verdF; rw [fields_eq, hpass]; dsimp only
      rw [show fieldRecs (D C₁.m C₁.a) (nd C₁) = fRecs C₁ from rfl, hfil]
    by_cases hsc : scope C₁.m C₁.a = st1.pos - pos C₁.m C₁.a
    · have hv' : verdF C₁ = .ok st1 := by
        rw [hv]; exact if_neg (stA_gen C₁ (fun x => ¬(scope C₁.m C₁.a ≠ st1.pos - x)) (fun h => h hsc))
      exact OutcomePair.preF P (OutcomePair.okF rfl hv' (pair_j44noneOk g₁ g₂ h h40 hp64 hle h0' hsc))
    · have hv' : verdF C₁ = .error Status.SCOPE := by
        rw [hv]; exact if_pos (stA_gen C₁ (fun x => scope C₁.m C₁.a ≠ st1.pos - x) hsc)
      exact OutcomePair.preF P (OutcomePair.errF rfl hv' (pair_j44noneBad g₁ g₂ h h40 hp64 hle h0' hsc))
  · have hfv' : fv C₁ (nd C₁).length = fAddr C₁ i0 := by rw [← fRecs_len]; exact hfv
    have hq : pos C₁.m C₁.a + (fR C₁ i0 hi0).sszOffset + 4 ≤ endAddr C₁.m C₁.a := by
      obtain ⟨-, hvz, hoff⟩ := fFacts g₁.ent hkd hi0
      have hv1 := hv0
      rw [hvz] at hv1
      have hfw : fw (D C₁.m C₁.a) (fR C₁ i0 hi0) = 4 := by
        unfold fw Ssz.Proofs.Reference.EncodeComposes.headOf; rw [if_pos (by simpa using hv1)]
      have hs := sum_split (fRecs C₁) hi0 (fw (D C₁.m C₁.a))
      rw [hfw] at hs
      have hoff2 : (fR C₁ i0 hi0).sszOffset = (((fRecs C₁).take i0).map (fw (D C₁.m C₁.a))).sum := hoff
      have hle2 := hpe
      omega
    have hb : ∀ (i : Nat) (h : i < (fRecs C₁).length), i < i0 → fieldVariable (fR C₁ i h) = false :=
      fun i _ h2 => hb0 i h2
    by_cases hfo : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i0 hi0).sszOffset) = st1.pos - pos C₁.m C₁.a
    · exact OutcomePair.preF (P.trans (pair_j46Ok g₁ g₂ h h40 hle hp64 hi0 hv0 hfv' hq hfo))
        (hR st1 i0 hi0 hpass hSI₁ hSI₂ hv0 (fun i _ h2 => hb0 i h2) hfo)
    · have hfil := filter_first hi0 hv0 hb
      have hv : verdF C₁ = .error Status.FIRST_OFFSET := by
        unfold verdF; rw [fields_eq, hpass]; dsimp only
        rw [show fieldRecs (D C₁.m C₁.a) (nd C₁) = fRecs C₁ from rfl, hfil]; dsimp only
        exact if_pos (stA_gen C₁ (fun x => u32At C₁.m (x + (fR C₁ i0 hi0).sszOffset) ≠ st1.pos - x) hfo)
      exact OutcomePair.preF P (OutcomePair.errF rfl hv (pair_j46Bad g₁ g₂ h h40 hle hp64 hi0 hv0 hfv' hq hfo))

/-! ## Pass 1 by induction -/

theorem exit41Pair (gp : GoodPair C₁ C₂) (hJ : PJ44 C₁ C₂) : PJ41 C₁ C₂ (nd C₁).length := by
  intro st hpre hSI₁ hSI₂
  rw [← fRecs_len, List.take_of_length_le (le_refl _)] at hpre
  exact OutcomePair.preF (pair_exit41 gp.g₁ gp.g₂ gp.agree) (hJ st hpre hSI₁ hSI₂)

theorem loop41Pair (hPP : PassPos) (gp : GoodPair C₁ C₂) (h40 : Is40 C₁)
    (hI : ∀ (k : Nat) (hk : k < (fRecs C₁).length), fieldVariable (fR C₁ k hk) = false →
      PJ41 C₁ C₂ (k + 1) → PJ41 C₁ C₂ k) (hJ : PJ44 C₁ C₂) : PJ41 C₁ C₂ 0 := by
  have key : ∀ d k, k + d = (nd C₁).length → PJ41 C₁ C₂ k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [Nat.add_zero] at hk; subst hk
      exact exit41Pair gp hJ
    | succ d ih =>
      intro k hk
      have hk' : k < (fRecs C₁).length := by rw [fRecs_len]; omega
      have hJ1 := ih (k + 1) (by omega)
      cases hv : fieldVariable (fR C₁ k hk')
      · exact hI k hk' hv hJ1
      · exact iter41VPair hPP gp h40 hk' hv hJ1
  exact key (nd C₁).length 0 (by omega)

/-- Label 40 for two calls from the loop and the state after pass 1. -/
theorem out40Pair_of (hPP : PassPos) (gp : GoodPair C₁ C₂) (h40 : Is40 C₁)
    (hI : ∀ (k : Nat) (hk : k < (fRecs C₁).length), fieldVariable (fR C₁ k hk) = false →
      PJ41 C₁ C₂ (k + 1) → PJ41 C₁ C₂ k) (hJ : PJ44 C₁ C₂) : Out40Pair C₁ C₂ := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hS0₁ : WalkStoresIn C₁.m C₁.a (stA C₁) := by
    intro _ p x hx; rw [stA_writes] at hx; cases hx
  have hS0₂ : WalkStoresIn C₂.m C₂.a (stA C₁) := by
    intro _ p x hx; rw [stA_writes] at hx; cases hx
  have O := loop41Pair hPP gp h40 hI hJ (stA C₁) (by rw [List.take_zero]; rfl) hS0₁ hS0₂
  have H := pair_head40 g₁ g₂ h h40
  rw [Agree2.stA g₁ h] at H
  have hv : verdF C₁ = verdF C₂ := Agree2.verdF g₁ h h40
  unfold Out40Pair
  rw [← hv, Agree2.stA g₁ h]
  exact (OutcomePair.preF H O).weakF (fun _ _ h => h) (fun _ _ h => h)
    (fun mem M => ⟨M.1, ⟨M.2, sIn_of_walkF hS0₁⟩, fun jv hj => by cases hj⟩)
    (fun mem M => ⟨M.1, ⟨M.2, sIn_of_walkF hS0₂⟩, fun jv hj => by cases hj⟩)

end

end Ssz.RISCV64.ssz_decode_value.Pub
