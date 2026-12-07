import SszProofs.RISCV64.ssz_decode_value.PubGF11

/-! Group F for two calls, part 12: label 47 for two calls: one span check (`step47NPair`,
`step47JPair`), the loop by induction (`loop47Pair`) and `PRest47` from label 49 (`rest47Pair`). -/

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
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)
open Ssz.Proofs.Reference.Frame

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C₁ C₂ : Call}

/-- Label 49 from 0x1584 for both calls (the hypothesis of the label 47 steps). -/
def P49 (C₁ C₂ : Call) (st1 : DState) : Prop :=
  checkSpans (spF C₁) = .ok () →
    OutcomePair C₁ C₂ 0x1584 (V49 C₁) (V49 C₂) (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1)
      (decBodies (childOf C₁) (sl C₁).p (spF C₁) st1) (decBodies (childOf C₁) (sl C₁).p (spF C₁) st1)

/-- One span check, the last variable field. -/
theorem step47NPair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hpass : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {k i : Nat} (hP : PosF C₁ i k)
    (hf : ∀ (m : Nat) (hm : m < (fRecs C₁).length), i < m → fieldVariable (fRecs C₁)[m] = false)
    (h49 : P49 C₁ C₂ st1) : PJ47 C₁ C₂ st1 k i := by
  intro hck
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hs := span_ge
  have hkV := posF_lt hP
  obtain ⟨hi, hvi, -⟩ := id hP
  have hlast := posF_last hP hf
  have hlen := spF_len C₁
  have hkS : k < (spF C₁).length := by rw [hlen]; exact hkV
  have hstop := spF_last hi hP hf hkS
  have hq := g₁.offFit h40 hpass hi hvi
  have hq' : pos C₁.m C₁.a + (fR C₁ i hi).sszOffset + 4 ≤ endAddr C₁.m C₁.a := by omega
  have hstart64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset); omega
  have NE := pair_neNone (R₁ := V41 C₁ i) (R₂ := V41 C₂ i) (M₁ := M41 C₁ (nd C₁).length st1)
    (M₂ := M41 C₂ (nd C₁).length st1) ne870 (by omega) (by decide) g₁ g₂ h h40 (g₁.nm41 st1)
    (hM₂_of g₁ g₂ h st1) hi rfl rfl rfl rfl rfl rfl hf
  have R0 := NE.trans (pair_pre47 g₁ g₂ h h40 hpass hi hvi 0 (ofN (scope C₁.m C₁.a)) 0 (ofN (scope C₂.m C₂.a)))
  by_cases hok : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) ≤ scope C₁.m C₁.a
  · have hck2 : checkSpans (spF C₁) = .ok () := by
      rw [hck, chk_ok (spF C₁) hkS (by rw [hstop]; simp only; omega), List.drop_eq_nil_of_le (by omega)]
      try rfl
    have hv : rest47 C₁ st1 = decBodies (childOf C₁) (sl C₁).p (spF C₁) st1 := by
      unfold rest47; rw [hck2]
    rw [hv]
    exact OutcomePair.preF (R0.trans (pair_s47Nok g₁ g₂ h h40 hi hq' hstart64 hok)) (h49 hck2)
  · have hv : rest47 C₁ st1 = .error Status.OFFSET_PAST_SCOPE := by
      unfold rest47
      rw [hck, chk_bad (spF C₁) hkS (by rw [hstop]; simp only; omega), if_pos (by omega)]
    exact OutcomePair.errF rfl hv (R0.trans (pair_s47Nbad g₁ g₂ h h40 hi hq' hstart64 hok))

/-- One span check, followed by the variable field `j`. -/
theorem step47JPair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hpass : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {k i j : Nat} (hP : PosF C₁ i k) (hj : j < (fRecs C₁).length) (hij : i < j)
    (hvj : fieldVariable (fR C₁ j hj) = true)
    (hfj : ∀ (m : Nat) (hm : m < (fRecs C₁).length), i < m → m < j → fieldVariable (fRecs C₁)[m] = false)
    (hnext : PJ47 C₁ C₂ st1 (k + 1) j) : PJ47 C₁ C₂ st1 k i := by
  intro hck
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hs := span_ge
  have hkV := posF_lt hP
  obtain ⟨hi, hvi, -⟩ := id hP
  have hPj := posF_next hP hj hij hvj hfj
  have hkV1 := posF_lt hPj
  have hlen := spF_len C₁
  have hkS : k < (spF C₁).length := by rw [hlen]; exact hkV
  have hstop := spF_next hP hi hPj hj hkS
  have hqi := g₁.offFit h40 hpass hi hvi
  have hqj := g₁.offFit h40 hpass hj hvj
  have hqi' : pos C₁.m C₁.a + (fR C₁ i hi).sszOffset + 4 ≤ endAddr C₁.m C₁.a := by omega
  have hqj' : pos C₁.m C₁.a + (fR C₁ j hj).sszOffset + 4 ≤ endAddr C₁.m C₁.a := by omega
  have hstart64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset); omega
  have hstop64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset); omega
  have NE := pair_neNext (R₁ := V41 C₁ i) (R₂ := V41 C₂ i) (M₁ := M41 C₁ (nd C₁).length st1)
    (M₂ := M41 C₂ (nd C₁).length st1) ne870 (by omega) (by decide) g₁ g₂ h h40 (g₁.nm41 st1)
    (hM₂_of g₁ g₂ h st1) hj hij rfl rfl rfl rfl hvj hfj hqj'
  have R0 := NE.trans (pair_pre47 g₁ g₂ h h40 hpass hi hvi (ofN (fAddr C₁ j))
    (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset))) (ofN (fAddr C₂ j))
    (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset))))
  by_cases hok : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) ≤
      u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)
  · have hck' : checkSpans (spF C₁) = checkSpans ((spF C₁).drop (k + 1)) := by
      rw [hck, chk_ok (spF C₁) hkS (by rw [hstop]; simp only; omega)]
    exact OutcomePair.preF (R0.trans (pair_s47Jok g₁ g₂ h h40 hi hj hqi' hqj' hstart64 hstop64 hok)) (hnext hck')
  · have hv : rest47 C₁ st1 = .error Status.OFFSET_UNORDERED := by
      unfold rest47
      rw [hck, chk_bad (spF C₁) hkS (by rw [hstop]; simp only; omega), if_neg (by omega)]
    exact OutcomePair.errF rfl hv (R0.trans (pair_s47Jbad g₁ g₂ h h40 hi hj hqi' hqj' hstart64 hstop64 hok))

/-- Label 47 by induction on the spans left. -/
theorem loop47Pair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hpass : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    (h49 : P49 C₁ C₂ st1) :
    ∀ d k i, k + d = (VL C₁).length → PosF C₁ i k → PJ47 C₁ C₂ st1 k i := by
  intro d
  induction d with
  | zero =>
    intro k i hk hP
    have := posF_lt hP
    omega
  | succ d ih =>
    intro k i hk hP
    obtain ⟨hi, -, -⟩ := id hP
    rcases next_or (fRecs C₁) i with hf | ⟨j, hj, hij, hvj, hfj⟩
    · exact step47NPair gp h40 hpass hP hf h49
    · exact step47JPair gp h40 hpass hP hj hij hvj hfj (ih (k + 1) j (by omega) (posF_next hP hj hij hvj hfj))

/-- **`PRest47`** from label 49. -/
theorem rest47Pair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁)
    (h49 : ∀ st1, decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1 →
      WalkStoresIn C₁.m C₁.a st1 → WalkStoresIn C₂.m C₂.a st1 →
      ∀ (i0 : Nat) (hi : i0 < (fRecs C₁).length), fieldVariable (fR C₁ i0 hi) = true →
      (∀ (i : Nat) (h : i < (fRecs C₁).length), i < i0 → fieldVariable (fRecs C₁)[i] = false) →
      u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i0 hi).sszOffset) = st1.pos - pos C₁.m C₁.a → P49 C₁ C₂ st1) :
    PRest47 C₁ C₂ := by
  intro st1 i0 hi hpass hSI₁ hSI₂ hv hb hfo
  have hP := posF_first hi hv hb
  have J := loop47Pair gp h40 hpass (h49 st1 hpass hSI₁ hSI₂ i0 hi hv hb hfo) (VL C₁).length 0 i0 (by omega) hP
  rw [gp.g₁.verdF_rest h40 hpass hi hv hb hfo]
  exact J (by rw [List.drop_zero])

end

end Ssz.RISCV64.ssz_decode_value.Pub
