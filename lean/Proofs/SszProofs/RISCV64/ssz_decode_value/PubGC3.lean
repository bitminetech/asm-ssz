import SszProofs.RISCV64.ssz_decode_value.PubGC2
import SszProofs.RISCV64.ssz_decode_value.PubGD2

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C₁ C₂ : Call}

def LoopCPair (C₁ C₂ : Call) (k : Nat) : Prop :=
  ∀ st, preC C₁ k = .ok st → preC C₂ k = .ok st →
    WalkStoresIn C₁.m C₁.a st → WalkStoresIn C₂.m C₂.a st →
    OutcomePair C₁ C₂ 0x163c (VLc C₁ k) (VLc C₂ k) (MLc C₁ st) (MLc C₂ st)
      (restC C₁ k st) (restC C₂ k st)

theorem mCall_to_CallM {C : Call} {st : DState} {k : Nat} {mem : Memory} (h : mCall C st k mem) :
    CallM C (tC C k) (en C).sszSize st (fun _ => True) mem := by
  obtain ⟨frame, cur, locals⟩ := h
  refine ⟨frame, cur.1, ?_, ?_, ?_, ?_, trivial⟩
  · exact locals (0, ofN ((sl C).p + k * (en C).memSize)) (by simp)
  · exact locals (8, ofN (sl C).b) (by simp)
  · exact locals (16, 0) (by simp)
  · exact locals (24, ofN (en C).sszSize) (by simp)

theorem c20CallPair (gp : GoodPair C₁ C₂)
    (h20₁ : Is20 C₁) (cf₁ : CF C₁) (cf₂ : CF C₂)
    (hsc₁ : scope C₁.m C₁.a = (nd C₁).sszSize) (hsc₂ : scope C₂.m C₂.a = (nd C₂).sszSize)
    {k : Nat} (hk₁ : k < (nd C₁).length) (hk₂ : k < (nd C₂).length)
    {st : DState} (hp₁ : preC C₁ k = .ok st) (hp₂ : preC C₂ k = .ok st)
    (ws₁ : WalkStoresIn C₁.m C₁.a st) (ws₂ : WalkStoresIn C₂.m C₂.a st) :
    RunPair C₁ C₂ 0x163c (VLc C₁ k) (VLc C₂ k) (MLc C₁ st) (MLc C₂ st)
      0x165a (callView (vCall C₁ k) (codeOf (fC C₁ st k)))
      (callView (vCall C₂ k) (codeOf (fC C₁ st k)))
      (AfterM C₁ (fC C₁ st k) (fun _ => True)) (AfterM C₂ (fC C₁ st k) (fun _ => True)) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have ag := gp.agree
  have hcall₁ : KidF C₁ (nd C₁).element (tC C₁ k) (en C₁).sszSize st :=
    DecCall.vec cf₁.pl cf₁.ss cf₁.kc cf₁.kv hsc₁ k hk₁ st hp₁
  have hcall₂ : KidF C₂ (nd C₁).element (tC C₁ k) (en C₁).sszSize st := by
    have hcall : KidF C₂ (nd C₂).element (tC C₂ k) (en C₂).sszSize st := DecCall.vec cf₂.pl cf₂.ss cf₂.kc cf₂.kv hsc₂ k hk₂ st hp₂
    rw [Agree2.nd g₁ ag, agr_tC g₁ ag cf₁.eLt, agr_en g₁ ag cf₁.eLt] at hcall
    exact hcall
  have hps : st.pos < 2 ^ 64 := by
    obtain ⟨⟨⟨_, _, _, hpe, _⟩, _, _, he63, _⟩, _⟩ :=
      (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g₁.ent hcall₁).1
    omega
  have hpre := pair_c20Pre1 g₁ g₂ ag cf₁ cf₂ hk₁ hk₂ st
  have preCall : RunPair C₁ C₂ 0x163c (VLc C₁ k) (VLc C₂ k) (MLc C₁ st) (MLc C₂ st)
      0x1656 (vCall C₁ k) (vCall C₂ k)
      (CallM C₁ (tC C₁ k) (en C₁).sszSize st (fun _ => True))
      (CallM C₂ (tC C₁ k) (en C₁).sszSize st (fun _ => True)) :=
    hpre.mono (fun _ _ h => h) (fun _ _ h => h)
      (fun _ h => ⟨h.1, ⟨h.2, sIn_of_walk ws₁⟩, fun _ h => by simp at h⟩)
      (fun _ h => ⟨h.1, ⟨h.2, sIn_of_walk ws₂⟩, fun _ h => by simp at h⟩)
      (fun _ _ h => h) (fun _ _ h => h) (fun _ h => mCall_to_CallM h)
      (fun mem h => by rw [← agr_tC g₁ ag cf₁.eLt, ← agr_en g₁ ag cf₁.eLt]; exact mCall_to_CallM h)
  have hR₂ : vCall C₂ k 11 = some (ofN ((D C₂.m C₂.a).nodeAddr (nd C₁).element)) := by
    unfold vCall PathE.eAddr
    rw [Agree2.nd g₁ ag]
    rfl
  have cl := selfCallAnyPair PathE.holdsOfResult gp (N := 0x1656) at_116 (by have := span_ge; omega)
    (by decide) (by decide) hcall₁ hcall₂ (fun hw => kidWriteC C₁ g₁ hw _ _ _ _ hcall₁ ws₁)
    (fun hw => kidWriteC C₂ g₂ hw _ _ _ _ hcall₂ ws₂)
    ⟨cf₁.b64, show formPlace < 2 ^ 64 by unfold formPlace; omega, cf₁.esz64⟩ hps
    (fun hc => vecFit C₁ g₁ h20₁ hsc₁ k st hk₁ hp₁ (hc.resolve_right (g₁.elemFixed cf₁)))
    (P₁ := fun _ => True) (P₂ := fun _ => True) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (R₁ := vCall C₁ k) (R₂ := vCall C₂ k) rfl rfl rfl rfl rfl rfl rfl hR₂ rfl rfl
  rw [childOfAgree g₁ ag hcall₁] at cl
  exact preCall.trans cl

end

end Ssz.RISCV64.ssz_decode_value.Pub
