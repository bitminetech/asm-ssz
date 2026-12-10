import SszProofs.RISCV64.ssz_decode_value.PubGD2

/-! **Group D for two calls**: `groupDT : GroupDT`, the pair version of `groupDP` (a container at
label 30). The run before the call (`pair_dPre`), the self call (`selfCallAnyPair`, the child
trace is the same for both calls), then the refusal (`pair_dErr`) or the acceptance (`pair_dOk`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- **Group D**, two calls. -/
theorem groupDT : GroupDT := by
  intro C₁ C₂ gp h30 hk
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have ag := gp.agree
  have h30₂ : Is30 C₂ := (Agree2.is30 g₁ ag).mpr h30
  have hk₂ : (nd C₂).kind = kindContainer := by rw [Agree2.nd g₁ ag]; exact hk
  have d₁ := g₁.dFacts h30 hk
  have d₂ := g₂.dFacts h30₂ hk₂
  unfold Out30Pair OutcomePair
  refine ⟨Agree2.decPart g₁ ag h30, ?_⟩
  rw [d₁.stA, d₂.stA]
  have hv : decPart (D C₁.m C₁.a) C₁.m (childOf C₁) (nodeIndex C₁.m C₁.a) (nd C₁) (rA C₁) (bA C₁)
      (scope C₁.m C₁.a) (endAddr C₁.m C₁.a) (st0 C₁) =
      (match childOf C₁ (nodeIndex C₁.m C₁.a) ⟨next C₁.m C₁.a, next C₁.m C₁.a, formNested⟩ (scope C₁.m C₁.a) (st0 C₁) with
        | .error code => .error code
        | .ok st1 => .ok (st1.store (partRefWrite (sl C₁).p (next C₁.m C₁.a) (sl C₁).b 1))) := by
    unfold decPart; rw [if_pos hk, d₁.rA, d₁.bA]; rfl
  rw [hv]
  have hcall₂ : TopCall C₂.m C₂.a (nodeIndex C₁.m C₁.a) (tD C₁) (scope C₁.m C₁.a) (st0 C₁) := by
    have := d₂.call
    rw [Agree2.nodeIndex g₁ ag, Agree2.next g₁ ag d₁.pl, Agree2.scope g₁ ag, Agree2.st0 g₁ ag d₁.pl] at this
    exact this
  have hn₂ : C₂.a.node = (D C₂.m C₂.a).nodeAddr (nodeIndex C₁.m C₁.a) := by
    rw [← Agree2.nodeIndex g₁ ag]; exact g₂.node_eq.1
  have pre := pair_dPre g₁ g₂ ag d₁ d₂ hk hk₂
  have cl := selfCallAnyPair PathE.holdsOfResult gp (N := 0x1684) at_144 (by have := span_ge; omega) (by decide)
    (by decide) d₁.call hcall₂ (fun hw => writeCallF_nil g₁.ent hw d₁.call rfl)
    (fun hw => writeCallF_nil g₂.ent hw hcall₂ rfl)
    ⟨d₁.nx, show formNested < 2 ^ 64 by unfold formNested; omega, d₁.sc⟩ d₁.ps (fun _ => ⟨d₁.nx, d₁.nx⟩)
    (P₁ := fun _ => True) (P₂ := fun _ => True) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (R₁ := VD C₁) (R₂ := VD C₂) rfl rfl (by rw [← g₁.node_eq.1]; rfl) rfl rfl
    rfl rfl (by rw [← hn₂]; rfl) rfl rfl
  have eC := childOfAgree g₁ ag d₁.call
  rw [eC] at cl
  rcases hW : childOf C₁ (nodeIndex C₁.m C₁.a) ⟨next C₁.m C₁.a, next C₁.m C₁.a, formNested⟩ (scope C₁.m C₁.a) (st0 C₁) with c | st1
  · rw [hW] at cl
    obtain ⟨c0, c64⟩ := PathE.callErrPos C₁.m C₁.a _ _ _ _ c g₁.ent d₁.call (by rw [← childOf_eq]; exact hW)
    refine ⟨fun st h => by simp at h, fun c' h => ?_⟩
    simp only [Except.error.injEq] at h
    subst h
    exact (pre.trans cl).trans (pair_dErr g₁ g₂ ag c ⟨c0, c64⟩)
  · rw [hW] at cl
    refine ⟨fun st h => ?_, fun c' h => by simp at h⟩
    simp only [Except.ok.injEq] at h
    subst h
    exact (pre.trans cl).trans (pair_dOk g₁ g₂ ag d₁ d₂ st1)

end Ssz.RISCV64.ssz_decode_value.Pub
