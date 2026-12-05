import SszProofs.RISCV64.ssz_decode_value.PubGF14

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

section
variable {C₁ C₂ : Call}

def J49Pair (C₁ C₂ : Call) (st1 : DState) (k i : Nat) : Prop :=
  ∀ st, decBodies (childOf C₁) (sl C₁).p ((spF C₁).take k) st1 = .ok st →
    WalkStoresIn C₁.m C₁.a st → WalkStoresIn C₂.m C₂.a st →
    OutcomePair C₁ C₂ 0x1586 (V41 C₁ i) (V41 C₂ i) (M41 C₁ (nd C₁).length st) (M41 C₂ (nd C₁).length st)
      (decBodies (childOf C₁) (sl C₁).p (spF C₁) st1) (decBodies (childOf C₁) (sl C₁).p (spF C₁) st1)

theorem step49NPair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hp : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {f0 : TypeField} {rest : List TypeField} (hfl : VL C₁ = f0 :: rest)
    (hfirst : u32At C₁.m (pos C₁.m C₁.a + f0.sszOffset) = st1.pos - pos C₁.m C₁.a)
    (hchk : checkSpans (spF C₁) = .ok ()) {k i : Nat} (hP : PosF C₁ i k)
    (hf : ∀ (m : Nat) (hm : m < (fRecs C₁).length), i < m → fieldVariable (fRecs C₁)[m] = false) :
    J49Pair C₁ C₂ st1 k i := by
  intro st hpre hSI₁ hSI₂
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hspan := span_ge
  have hkV := posF_lt hP
  obtain ⟨hi, hv, -⟩ := id hP
  have hlast := posF_last hP hf
  have hlen := spF_len C₁
  have hk : k < (spF C₁).length := by omega
  have hstop := spF_last hi hP hf hk
  have hok := chk_all (spF C₁) hchk k hk
  rw [hstop] at hok
  simp only at hok
  have hcall₁ := g₁.kidVar h40 hp hfl hfirst hchk hk hpre
  have hcall₂ := kidVarPair gp h40 hp hfl hfirst hchk hk hpre
  rw [hstop] at hcall₁ hcall₂
  dsimp only at hcall₁ hcall₂
  have hsc64 : scope C₁.m C₁.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  have NE := pair_neNone ne8fa (by omega) (by decide) g₁ g₂ h h40 (R₁ := V41 C₁ i) (R₂ := V41 C₂ i) (g₁.nm41 st) (hM₂_of g₁ g₂ h st)
    hi rfl rfl rfl rfl rfl rfl hf
  rw [Agree2.scope g₁ h] at NE
  have S := run49Pair gp h40 hp hi hv hsc64 (Nat.le_of_not_gt hok) NE hSI₁ hSI₂ hcall₁ hcall₂
  dsimp only at S
  rcases hres : childOf C₁ (fR C₁ i hi).node ⟨(sl C₁).p + (fR C₁ i hi).memOffset, (sl C₁).p, formPlace⟩
      (scope C₁.m C₁.a - u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)) st with x | st2
  · rw [hres] at S
    obtain ⟨hx0, hx64⟩ := callErrPosF C₁.m C₁.a _ _ _ st x g₁.ent hcall₁ (by rw [← childOf_eq]; exact hres)
    have result := bod_errK g₁ hk hpre (by rw [hstop]; exact hres)
    exact OutcomePair.errF rfl result (S.trans (pair_fErr49 g₁ g₂ h hx0 hx64))
  · rw [hres] at S
    have result : decBodies (childOf C₁) (sl C₁).p (spF C₁) st1 = .ok st2 := by
      rw [← bod_all, ← (show k + 1 = (spF C₁).length by omega), bod_succ hk hpre, hstop]
      exact hres
    exact OutcomePair.okF rfl result (S.trans (pair_f49Nok g₁ g₂ h))

theorem step49JPair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hp : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {f0 : TypeField} {rest : List TypeField} (hfl : VL C₁ = f0 :: rest)
    (hfirst : u32At C₁.m (pos C₁.m C₁.a + f0.sszOffset) = st1.pos - pos C₁.m C₁.a)
    (hchk : checkSpans (spF C₁) = .ok ()) {k i j : Nat} (hP : PosF C₁ i k)
    (hj : j < (fRecs C₁).length) (hij : i < j) (hvj : fieldVariable (fR C₁ j hj) = true)
    (hfj : ∀ (m : Nat) (hm : m < (fRecs C₁).length), i < m → m < j → fieldVariable (fRecs C₁)[m] = false)
    (next : J49Pair C₁ C₂ st1 (k + 1) j) : J49Pair C₁ C₂ st1 k i := by
  intro st hpre hSI₁ hSI₂
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hspan := span_ge
  obtain ⟨sEl, sEnd, -, -⟩ := g₁.small h40.kind
  have hkV := posF_lt hP
  obtain ⟨hi, hv, -⟩ := id hP
  have hPj := posF_next hP hj hij hvj hfj
  have hlen := spF_len C₁
  have hk : k < (spF C₁).length := by omega
  have hstop := spF_next hP hi hPj hj hk
  have hok := chk_all (spF C₁) hchk k hk
  rw [hstop] at hok
  simp only at hok
  have hcall₁ := g₁.kidVar h40 hp hfl hfirst hchk hk hpre
  have hcall₂ := kidVarPair gp h40 hp hfl hfirst hchk hk hpre
  rw [hstop] at hcall₁ hcall₂
  dsimp only at hcall₁ hcall₂
  have hqj := g₁.offFit h40 hp hj hvj
  have hjn : j < (nd C₁).length := by rw [← fRecs_len]; exact hj
  have hfa64 : fAddr C₁ j < 2 ^ 64 := by
    have : fAddr C₁ j < fAddr C₁ (nd C₁).length := by rw [fAddr_k C₁ j, fAddr_k C₁ (nd C₁).length]; omega
    omega
  have hstop64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)
    omega
  have NE := pair_neNext ne8fa (by omega) (by decide) g₁ g₂ h h40 (R₁ := V41 C₁ i) (R₂ := V41 C₂ i) (g₁.nm41 st) (hM₂_of g₁ g₂ h st)
    hj hij rfl rfl rfl rfl hvj hfj (hqj.1.trans hqj.2)
  have S := run49Pair gp h40 hp hi hv hstop64 (Nat.le_of_not_gt hok) NE hSI₁ hSI₂ hcall₁ hcall₂
  dsimp only at S
  rcases hres : childOf C₁ (fR C₁ i hi).node ⟨(sl C₁).p + (fR C₁ i hi).memOffset, (sl C₁).p, formPlace⟩
      (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset) - u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)) st
      with x | st2
  · rw [hres] at S
    obtain ⟨hx0, hx64⟩ := callErrPosF C₁.m C₁.a _ _ _ st x g₁.ent hcall₁ (by rw [← childOf_eq]; exact hres)
    have result := bod_errK g₁ hk hpre (by rw [hstop]; exact hres)
    exact OutcomePair.errF rfl result (S.trans (pair_fErr49 g₁ g₂ h hx0 hx64))
  · rw [hres] at S
    have hs1 := g₁.walkCall hcall₁ hSI₁ hres
    have hs2 := g₂.walkCall hcall₂ hSI₂ (by rw [childOfAgree g₁ h hcall₁]; exact hres)
    have hpre2 : decBodies (childOf C₁) (sl C₁).p ((spF C₁).take (k + 1)) st1 = .ok st2 := by
      rw [bod_succ hk hpre, hstop]; exact hres
    have R := S.trans (pair_f49Jok g₁ g₂ h h40 hj hs1 hs2 hfa64)
    have hlen₂ : (nd C₂).length = (nd C₁).length := by rw [Agree2.nd g₁ h]
    exact (next st2 hpre2 hs1 hs2).weakF (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
      (fun mem hm => by rw [← hlen₂]; exact hm) |> OutcomePair.preF R

end

end Ssz.RISCV64.ssz_decode_value.Pub
