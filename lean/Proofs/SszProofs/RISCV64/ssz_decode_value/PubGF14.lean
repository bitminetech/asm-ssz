import SszProofs.RISCV64.ssz_decode_value.PubGF13

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

section
variable {C₁ C₂ : Call}

theorem run49Pair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {st1 st : DState}
    (hp : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {i : Nat} (hi : i < (fRecs C₁).length) (hv : fieldVariable (fR C₁ i hi) = true)
    {a₁ a₂ : Addr} {stop : Nat} (hstop : stop < 2 ^ 64)
    (hle : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) ≤ stop)
    (prefixRun : RunPair C₁ C₂ 0x1586 (V41 C₁ i) (V41 C₂ i)
      (M41 C₁ (nd C₁).length st) (M41 C₂ (nd C₁).length st) 0x15d2
      (neOut (V41 C₁ i) a₁ (ofN stop)) (neOut (V41 C₂ i) a₂ (ofN stop))
      (M41 C₁ (nd C₁).length st) (M41 C₂ (nd C₁).length st))
    (hSI₁ : WalkStoresIn C₁.m C₁.a st) (hSI₂ : WalkStoresIn C₂.m C₂.a st)
    (hcall₁ : KidF C₁ (fR C₁ i hi).node ⟨(sl C₁).p + (fR C₁ i hi).memOffset, (sl C₁).p, formPlace⟩
      (stop - u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)) st)
    (hcall₂ : KidF C₂ (fR C₁ i hi).node ⟨(sl C₁).p + (fR C₁ i hi).memOffset, (sl C₁).p, formPlace⟩
      (stop - u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)) st) :
    let v := childOf C₁ (fR C₁ i hi).node ⟨(sl C₁).p + (fR C₁ i hi).memOffset, (sl C₁).p, formPlace⟩
      (stop - u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)) st
    RunPair C₁ C₂ 0x1586 (V41 C₁ i) (V41 C₂ i) (M41 C₁ (nd C₁).length st) (M41 C₂ (nd C₁).length st) 0x1630
      (callView (WJ C₁ (ofN (fAddr C₁ i)) (fR C₁ i hi).node) (codeOf v))
      (callView (WJ C₂ (ofN (fAddr C₂ i)) (fR C₁ i hi).node) (codeOf v))
      (AfterMW C₁ v (LocW C₁ ((64, a₁) :: loc41 C₁ (nd C₁).length)))
      (AfterMW C₂ v (LocW C₂ ((64, a₂) :: loc41 C₂ (nd C₂).length))) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  obtain ⟨ht, hpos, hfp⟩ := kidFitF C₁ g₁ _ _ _ _ hcall₁
  have P := prefixRun.trans (pair_pre49 g₁ g₂ h h40 hp (st := st) hi hv hstop hle)
  have hl₁ : ∀ jv ∈ (64, a₁) :: loc41 C₁ (nd C₁).length, jv.1 + 8 ≤ 192 := by simp [loc41]
  have hl₂ : ∀ jv ∈ (64, a₂) :: loc41 C₂ (nd C₂).length, jv.1 + 8 ≤ 192 := by simp [loc41]
  have S := selfCallWAnyPair holdsOfResultF gp at_4ac (by have := span_ge; omega) (by decide) (by decide)
    hcall₁ hcall₂ (fun hw => kidWriteWF C₁ g₁ hw _ _ _ _ hcall₁ hSI₁)
    (fun hw => kidWriteWF C₂ g₂ hw _ _ _ _ hcall₂ hSI₂) ht hpos hfp hSI₁ hSI₂
    (locW_frame hl₁) (locW_frame hl₂)
    (R₁ := WJ C₁ (ofN (fAddr C₁ i)) (fR C₁ i hi).node)
    (R₂ := WJ C₂ (ofN (fAddr C₂ i)) (fR C₁ i hi).node)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [childOfAgree g₁ h hcall₁] at S
  exact P.trans S

theorem kidVarPair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {st1 st : DState}
    (hp : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {f0 : TypeField} {rest : List TypeField} (hfl : VL C₁ = f0 :: rest)
    (hfirst : u32At C₁.m (pos C₁.m C₁.a + f0.sszOffset) = st1.pos - pos C₁.m C₁.a)
    (hchk : checkSpans (spF C₁) = .ok ()) {k : Nat} (hk : k < (spF C₁).length)
    (hpre : decBodies (childOf C₁) (sl C₁).p ((spF C₁).take k) st1 = .ok st) :
    KidF C₂ (spF C₁)[k].1.node ⟨(sl C₁).p + (spF C₁)[k].1.memOffset, (sl C₁).p, formPlace⟩
      ((spF C₁)[k].2.2 - (spF C₁)[k].2.1) st := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hp₂ := (passSame_full g₁ h h40).trans hp
  have hsp := spF_same g₁ h h40 hp
  have hfl₂ : VL C₂ = f0 :: rest := by unfold VL; rw [fRecs_same g₁ h h40]; exact hfl
  have hf0 : f0 ∈ VL C₁ := by rw [hfl]; exact List.mem_cons_self
  obtain ⟨hq, he⟩ := vl_off g₁ h40 hp hf0
  have hu := gf_u32 g₁ h (by omega) (hq.trans he)
  have hfirst₂ : u32At C₂.m (pos C₂.m C₂.a + f0.sszOffset) = st1.pos - pos C₂.m C₂.a := by
    rw [Agree2.pos g₁ h, hu]
    exact hfirst
  have hchk₂ : checkSpans (spF C₂) = .ok () := by rw [hsp]; exact hchk
  have hk₂ : k < (spF C₂).length := by rw [hsp]; exact hk
  have hpre₂ := (bodSame g₁ h h40 hp hchk hfl hfirst k hk.le).trans hpre
  have cl := g₂.kidVar h40₂ hp₂ hfl₂ hfirst₂ hchk₂ hk₂ hpre₂
  rw [List.getElem_of_eq hsp hk₂, Agree2.sl g₁ h] at cl
  exact cl

end

end Ssz.RISCV64.ssz_decode_value.Pub
