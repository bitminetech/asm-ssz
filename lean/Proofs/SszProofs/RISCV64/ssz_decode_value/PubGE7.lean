import SszProofs.RISCV64.ssz_decode_value.PubGE5
import SszProofs.RISCV64.ssz_decode_value.PubGE6
import SszProofs.RISCV64.ssz_decode_value.PubGEb6

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value.PathE
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable {C₁ C₂ : Call}

theorem fixed50Pair (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) (hes : (en C₁).sszSize ≠ 0)
    (hP₁ : PartW C₁) (hP₂ : PartW C₂) (same : vE C₁ = vE C₂) :
    OutcomePair C₁ C₂ 0x1a12 (V50 C₁) (V50 C₂) (ME C₁) (ME C₂) (vE C₁) (vE C₂) := by
  have P := pair_fixedDispatch gp h30 hs hes
  by_cases h0 : scope C₁.m C₁.a = 0
  · have hd : fixedDispatch C₁ = .empty := by unfold fixedDispatch; rw [if_pos h0]
    rw [hd] at P
    have hv := vE_55 hes h0
    exact OutcomePair.ofOkB hv (same.symm.trans hv) (P.trans (pair_e55 gp hP₁ hP₂))
  · by_cases hm : scope C₁.m C₁.a % (en C₁).sszSize ≠ 0
    · have hd : fixedDispatch C₁ = .refuse Status.SCOPE_UNDIVIDED := by
        unfold fixedDispatch
        rw [if_neg h0, if_pos hm]
      rw [hd] at P
      have hv := vE_209 hes h0 hm
      exact OutcomePair.ofErrB hv (same.symm.trans hv) P
    · by_cases hl : (nd C₁).length < cnt C₁
      · have hd : fixedDispatch C₁ = .refuse Status.LIMIT := by unfold fixedDispatch; rw [if_neg h0, if_neg hm, if_pos hl]
        rw [hd] at P
        have hv := vE_205 hes h0 hm hl
        exact OutcomePair.ofErrB hv (same.symm.trans hv) P
      · have hd : fixedDispatch C₁ = .fixed := by unfold fixedDispatch; rw [if_neg h0, if_neg hm, if_neg hl]
        rw [hd] at P
        have hv := vE_fix hes h0 hm hl
        have H := OutcomePair.preB P (eFixPair gp h30 hs hP₁ hP₂ hes h0 (not_not.mp hm) (Nat.le_of_not_gt hl))
        refine ⟨same, ?_⟩
        rw [hv]
        exact H.2

theorem var50Pair (gp : GoodPair C₁ C₂) (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList)
    (hes : (en C₁).sszSize = 0) (h30 : Is30 C₁)
    (hP₁ : PartW C₁) (hP₂ : PartW C₂) (same : vE C₁ = vE C₂) :
    OutcomePair C₁ C₂ 0x1a12 (V50 C₁) (V50 C₂) (ME C₁) (ME C₂) (vE C₁) (vE C₂) := by
  have P : PairDispatch50 C₁ C₂ (variableDispatch C₁) :=
    hs.elim (fun hv => pair_vec60Dispatch gp h30 hv hes) (fun hl => pair_list62Dispatch gp h30 hl hes)
  by_cases hz : (nd C₁).kind ≠ kindVector ∧ scope C₁.m C₁.a = 0
  · have hd : variableDispatch C₁ = .empty := by unfold variableDispatch; rw [if_pos hz]
    rw [hd] at P
    have hv := vE_55' hes hz.1 hz.2
    exact OutcomePair.ofOkB hv (same.symm.trans hv) (P.trans (pair_e55 gp hP₁ hP₂))
  · have vv := vE_var hes hz
    cases ht : varTable C₁.m (nd C₁) (scope C₁.m C₁.a) (endAddr C₁.m C₁.a) (pos C₁.m C₁.a) with
    | error c =>
      have hd : variableDispatch C₁ = .refuse c := by unfold variableDispatch; rw [if_neg hz, ht]
      rw [hd] at P
      have hv : vE C₁ = .error c := by rw [vv, ht]
      exact OutcomePair.ofErrB hv (same.symm.trans hv) P
    | ok count =>
      have hd : variableDispatch C₁ = .table count := by unfold variableDispatch; rw [if_neg hz, ht]
      rw [hd] at P
      have hv : vE C₁ = tabV C₁ count := by rw [vv, ht]
      have tf := tab_fit ht
      obtain ⟨-, he, -⟩ := PathE.Good.encFitE gp.g₁
      have cl : count < 2 ^ 62 := by omega
      have H := OutcomePair.preB P (eTabPair gp (e67Pair gp h30 hs hP₁ hP₂) count hes hz ht cl)
      refine ⟨same, ?_⟩
      rw [hv]
      exact H.2

end

theorem groupET : GroupET := by
  intro C₁ C₂ gp h30 k1 k2 k3
  have g := gp.g₁
  have h := gp.agree
  have hs := PathE.Good.seqKindE g h30 k1 k2 k3
  have h30₂ := (Agree2.is30 g h).mpr h30
  have hn := Agree2.nd g h
  have k1₂ : (nd C₂).kind ≠ kindContainer := by rw [hn]; exact k1
  have k2₂ : (nd C₂).kind ≠ kindByteList := by rw [hn]; exact k2
  have k3₂ : (nd C₂).kind ≠ kindBitList := by rw [hn]; exact k3
  have p₁ := PathE.Good.partWE g h30 k1 placeBase_of nestedPart_of
  have p₂ := PathE.Good.partWE gp.g₂ h30₂ k1₂ placeBase_of nestedPart_of
  have same := Agree2.vE g gp.g₂ h h30 k1 k2 k3
  unfold Out30Pair
  rw [decPart_elems g k1 k2 k3, decPart_elems gp.g₂ k1₂ k2₂ k3₂]
  apply OutcomePair.preB (pair_pre50 gp hs)
  by_cases hes : (en C₁).sszSize = 0
  · exact var50Pair gp hs hes h30 p₁ p₂ same
  · exact fixed50Pair gp h30 hs hes p₁ p₂ same

end Ssz.RISCV64.ssz_decode_value.Pub
