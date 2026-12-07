import SszProofs.RISCV64.ssz_decode_value.PubGC3

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 4000
set_option maxHeartbeats 700000

section
variable {C₁ C₂ : Call}

theorem loopCPair (gp : GoodPair C₁ C₂)
    (h20₁ : Is20 C₁) (cf₁ : CF C₁) (cf₂ : CF C₂)
    (hsc₁ : scope C₁.m C₁.a = (nd C₁).sszSize) (hsc₂ : scope C₂.m C₂.a = (nd C₂).sszSize) :
    ∀ n k, (nd C₁).length - k = n → k ≤ (nd C₁).length → LoopCPair C₁ C₂ k := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have ag := gp.agree
  have lenEq : (nd C₂).length = (nd C₁).length := by rw [Agree2.nd g₁ ag]
  intro n
  induction n with
  | zero =>
    intro k hn hk
    have e : k = (nd C₁).length := by omega
    subst k
    intro st _ _ _ _
    have right : restC C₂ (nd C₁).length st = .ok st := by rw [← lenEq, restC_end]
    rw [right, restC_end]
    exact ⟨rfl, fun _ e => by cases e; exact pair_c20Exit g₁ g₂ ag st, fun _ e => by cases e⟩
  | succ n ih =>
    intro k hn hk st hp₁ hp₂ ws₁ ws₂
    have hk₁ : k < (nd C₁).length := by omega
    have hk₂ : k < (nd C₂).length := by omega
    have hcall₁ : KidF C₁ (nd C₁).element (tC C₁ k) (en C₁).sszSize st :=
      DecCall.vec cf₁.pl cf₁.ss cf₁.kc cf₁.kv hsc₁ k hk₁ st hp₁
    have hcall₂ : KidF C₂ (nd C₂).element (tC C₂ k) (en C₂).sszSize st :=
      DecCall.vec cf₂.pl cf₂.ss cf₂.kc cf₂.kv hsc₂ k hk₂ st hp₂
    have same := agr_fC g₁ ag cf₁.eLt hcall₁
    have call := c20CallPair gp h20₁ cf₁ cf₂ hsc₁ hsc₂ hk₁ hk₂ hp₁ hp₂ ws₁ ws₂
    rw [restC_succ C₁ hk₁ st, restC_succ C₂ hk₂ st, same]
    cases hres : fC C₁ st k with
    | error c =>
      simp only [bind, Except.bind]
      rw [hres] at call
      obtain ⟨hc0, hc64⟩ := PathE.callErrPos C₁.m C₁.a _ _ _ _ c g₁.ent hcall₁
        (by rw [← childOf_eq]; exact hres)
      have run := call.trans (pair_c20Bnez g₁ g₂ ag hc0 hc64
        (by rfl) (by rfl))
      refine ⟨rfl, ?_, ?_⟩
      · intro _ e
        cases e
      · intro _ e
        cases e
        exact run.mono (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
          (by unfold viewErr keep; wkrF) (by unfold viewErr keep; wkrF) (fun _ h => h.1) (fun _ h => h.1)
    | ok st' =>
      simp only [bind, Except.bind]
      rw [hres] at call
      have hres₂ : fC C₂ st k = .ok st' := same.trans hres
      have next₁ : preC C₁ (k + 1) = .ok st' := (preC_succ C₁ k hp₁).trans hres
      have next₂ : preC C₂ (k + 1) = .ok st' := (preC_succ C₂ k hp₂).trans hres₂
      have loop := ih (k + 1) (by omega) (by omega) st' next₁ next₂
        (g₁.walkCall hcall₁ ws₁ hres) (g₂.walkCall hcall₂ ws₂ hres₂)
      have run := call.trans (pair_c20Next g₁ g₂ ag cf₁ cf₂ hk₁ hk₂ rfl rfl rfl rfl (fun _ h => h.1)
        rfl rfl rfl rfl (fun _ h => h.1))
      have run' : RunPair C₁ C₂ 0x127c (VLc C₁ k) (VLc C₂ k) (MLc C₁ st) (MLc C₂ st)
          0x127c (VLc C₁ (k + 1)) (VLc C₂ (k + 1)) (MLc C₁ st') (MLc C₂ st') :=
        run.mono (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
          (by unfold VLc keep; wkrF) (by unfold VLc keep; wkrF)
          (fun _ h => ⟨h.1, h.2.1 st' rfl⟩) (fun _ h => ⟨h.1, h.2.1 st' rfl⟩)
      exact ⟨loop.1, fun s h => run'.trans (loop.2.1 s h), fun c h => run'.trans (loop.2.2 c h)⟩

end

theorem groupCT : GroupCT := by
  intro C₁ C₂ gp h20
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have ag := gp.agree
  have h20₂ := (Agree2.is20 g₁ ag).mpr h20
  have cf₁ := g₁.cF h20
  have cf₂ := g₂.cF h20₂
  have vSame := Agree2.vec20 g₁ ag h20
  have scSame : (scope C₂.m C₂.a = (nd C₂).sszSize) ↔
      (scope C₁.m C₁.a = (nd C₁).sszSize) := by rw [Agree2.scope g₁ ag, Agree2.nd g₁ ag]
  unfold Out20Pair OutcomePair
  refine ⟨vSame, ?_⟩
  by_cases hs : scope C₁.m C₁.a = (nd C₁).sszSize
  · have hv : vec20 C₁ = restC C₁ 0 (st0 C₁) := by
      unfold vec20
      rw [if_neg (not_not.mpr hs)]
      exact vec_restC C₁ (Nat.zero_le _) (preC_zero C₁)
    have hs₂ := scSame.mpr hs
    have pre := pair_c20Pre g₁ g₂ ag cf₁ cf₂ hs hs₂
    have ps : preC C₂ 0 = .ok (st0 C₁) := by rw [preC_zero, Agree2.st0 g₁ ag cf₁.pl]
    have loop := loopCPair gp h20 cf₁ cf₂ hs hs₂ _ 0 rfl (Nat.zero_le _)
      (st0 C₁) (preC_zero C₁) ps (Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_nil _ _ _ _)
      (by rw [← Agree2.st0 g₁ ag cf₁.pl]; exact Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_nil _ _ _ _)
    have pre' := pre.mono (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
      (M₂0 := MLc C₂ (st0 C₁)) (fun mem h => by rw [← Agree2.st0 g₁ ag cf₁.pl]; exact h)
    rw [hv]
    exact ⟨fun st h => pre'.trans (loop.2.1 st h), fun c h => pre'.trans (loop.2.2 c h)⟩
  · have hv : vec20 C₁ = .error 2 := by unfold vec20; rw [if_pos hs]; rfl
    rw [hv]
    constructor
    · intro _ e
      cases e
    · intro _ e
      cases e
      exact pair_c20Scope g₁ g₂ ag cf₁ cf₂ hs (fun h => hs (scSame.mp h))

end Ssz.RISCV64.ssz_decode_value.Pub
