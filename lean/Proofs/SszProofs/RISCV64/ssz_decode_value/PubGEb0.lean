import SszProofs.RISCV64.ssz_decode_value.PubGD2
import SszProofs.RISCV64.ssz_decode_value.PubGE1

/-! Group E for two calls (public trace), loops part 0: the pair forms of the continuations of
group E that contain the loops (`E52Pair`, `E67Pair`) and of the continuations the straight pieces
of group E take (`EFixPair`, `ETabPair`), and the tools for outcomes of two calls
(`OutcomePair.preB`, `weakB`, `ofOkB`, `ofErrB`).

The forms are the pair forms of the single-call `E52`, `E67`, `EFix`, `ETab` (PathE3, PathE4, PathE10,
PathE11) without the step bound (a pair run has none). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.RISCV64.ssz_decode_value.PathE
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

local notation "ofN" => BitVec.ofNat 64

/-- Loop 52 (0x1a5a), two calls (pair form of `E52`). -/
def E52Pair (C₁ C₂ : Call) : Prop :=
  (en C₁).sszSize ≠ 0 → scope C₁.m C₁.a ≠ 0 → scope C₁.m C₁.a % (en C₁).sszSize = 0 → cnt C₁ ≤ (nd C₁).length →
    OutcomePair C₁ C₂ 0x1a5a (V52 C₁) (V52 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (st52 C₁) mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ (st52 C₂) mem) (fixV C₁) (fixV C₂)

/-- Label 67 and loop 68 (0x1bbe), two calls (pair form of `E67`). -/
def E67Pair (C₁ C₂ : Call) : Prop :=
  ∀ count, (en C₁).sszSize = 0 →
    varTable C₁.m (nd C₁) (scope C₁.m C₁.a) (endAddr C₁.m C₁.a) (pos C₁.m C₁.a) = .ok count → count < 2 ^ 62 →
    checkOffsets C₁.m (pos C₁.m C₁.a) (scope C₁.m C₁.a) count = .ok () →
    OutcomePair C₁ C₂ 0x1bbe (VT C₁ count) (VT C₂ count) (ME C₁) (ME C₂) (tabV C₁ count) (tabV C₂ count)

/-- Fixed-size elements after the checks (0x1a2e), two calls (pair form of `EFix`). -/
def EFixPair (C₁ C₂ : Call) : Prop :=
  (en C₁).sszSize ≠ 0 → scope C₁.m C₁.a ≠ 0 → scope C₁.m C₁.a % (en C₁).sszSize = 0 → cnt C₁ ≤ (nd C₁).length →
    OutcomePair C₁ C₂ 0x1a2e (VF C₁) (VF C₂) (ME C₁) (ME C₂) (fixV C₁) (fixV C₂)

/-- Label 64 (0x1b50), two calls (pair form of `ETab`). -/
def ETabPair (C₁ C₂ : Call) : Prop :=
  ∀ count, (en C₁).sszSize = 0 → ¬((nd C₁).kind ≠ kindVector ∧ scope C₁.m C₁.a = 0) →
    varTable C₁.m (nd C₁) (scope C₁.m C₁.a) (endAddr C₁.m C₁.a) (pos C₁.m C₁.a) = .ok count → count < 2 ^ 62 →
    OutcomePair C₁ C₂ 0x1b50 (VT C₁ count) (VT C₂ count) (ME C₁) (ME C₂) (tabV C₁ count) (tabV C₂ count)

/-! ## Outcomes of two calls -/

section
variable {C₁ C₂ : Call}

/-- A run of both calls, then an outcome of both. -/
theorem OutcomePair.preB {N N1 : Nat} {R₁ R₂ R₁1 R₂1 : Regs} {M₁ M₂ M₁1 M₂1 : Memory → Prop}
    {v₁ v₂ : Except Nat DState}
    (h1 : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ N1 R₁1 R₂1 M₁1 M₂1) (h2 : OutcomePair C₁ C₂ N1 R₁1 R₂1 M₁1 M₂1 v₁ v₂) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨h2.1, fun st hv => h1.trans (h2.2.1 st hv), fun c hv => h1.trans (h2.2.2 c hv)⟩

/-- Weaken the start views and memories of an outcome. -/
theorem OutcomePair.weakB {N : Nat} {R₁ R₂ R₁1 R₂1 : Regs} {M₁ M₂ M₁1 M₂1 : Memory → Prop}
    {v₁ v₂ : Except Nat DState}
    (h : OutcomePair C₁ C₂ N R₁1 R₂1 M₁1 M₂1 v₁ v₂) (hR₁ : ∀ x w, R₁1 x = some w → R₁ x = some w)
    (hR₂ : ∀ x w, R₂1 x = some w → R₂ x = some w) (hM₁ : ∀ mem, M₁ mem → M₁1 mem)
    (hM₂ : ∀ mem, M₂ mem → M₂1 mem) : OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨h.1, fun st hv => (h.2.1 st hv).mono hR₁ hR₂ hM₁ hM₂ (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
    (fun _ h => h),
    fun c hv => (h.2.2 c hv).mono hR₁ hR₂ hM₁ hM₂ (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)⟩

/-- Both verdicts accept with the same walk state, and both reach label 288. -/
theorem OutcomePair.ofOkB {N : Nat} {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} {v₁ v₂ : Except Nat DState}
    {st : DState} (hv₁ : v₁ = .ok st) (hv₂ : v₂ = .ok st)
    (h : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x1c62 (viewOk C₁) (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ st mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ st mem)) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ := by
  subst hv₁; subst hv₂
  refine ⟨rfl, fun st' hst => ?_, fun c' hc' => (by cases hc')⟩
  injection hst with e; subst e; exact h

/-- Both verdicts refuse with the same code, and both reach label 280. -/
theorem OutcomePair.ofErrB {N : Nat} {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} {v₁ v₂ : Except Nat DState}
    {c : Nat} (hv₁ : v₁ = .error c) (hv₂ : v₂ = .error c)
    (h : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x1cbe (viewErr C₁ c) (viewErr C₂ c) (Frm C₁) (Frm C₂)) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ := by
  subst hv₁; subst hv₂
  refine ⟨rfl, fun st hst => (by cases hst), fun c' hc' => ?_⟩
  injection hc' with e; subst e; exact h

end

end Ssz.RISCV64.ssz_decode_value.Pub
