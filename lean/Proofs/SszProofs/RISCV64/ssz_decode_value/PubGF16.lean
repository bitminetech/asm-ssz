import SszProofs.RISCV64.ssz_decode_value.PubGF15

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

section
variable {C₁ C₂ : Call}

theorem loop49Pair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hp : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {f0 : TypeField} {rest : List TypeField} (hfl : VL C₁ = f0 :: rest)
    (hfirst : u32At C₁.m (pos C₁.m C₁.a + f0.sszOffset) = st1.pos - pos C₁.m C₁.a)
    (hchk : checkSpans (spF C₁) = .ok ()) :
    ∀ d k i, k + d = (VL C₁).length → PosF C₁ i k → J49Pair C₁ C₂ st1 k i := by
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
    · exact step49NPair gp h40 hp hfl hfirst hchk hP hf
    · exact step49JPair gp h40 hp hfl hfirst hchk hP hj hij hvj hfj
        (ih (k + 1) j (by omega) (posF_next hP hj hij hvj hfj))

theorem b49Pair (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hp : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    (hs1 : WalkStoresIn C₁.m C₁.a st1) (hs2 : WalkStoresIn C₂.m C₂.a st1)
    (i : Nat) (hi : i < (fRecs C₁).length) (hv : fieldVariable (fR C₁ i hi) = true)
    (hb : ∀ (j : Nat) (hj : j < (fRecs C₁).length), j < i → fieldVariable (fRecs C₁)[j] = false)
    (hfirst : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) = st1.pos - pos C₁.m C₁.a) :
    P49 C₁ C₂ st1 := by
  intro hchk
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hP := posF_first hi hv hb
  have hfl : VL C₁ = (fR C₁ i hi) :: ((fRecs C₁).drop (i + 1)).filter fieldVariable := filter_first hi hv hb
  have hfv := g₁.fv_first hi hv hb
  have hfv₂ : fv C₂ (nd C₂).length = fAddr C₂ i := by
    rw [Agree2.nd g₁ h, fv_same g₁ h h40, fAddr_same g₁ h]
    exact hfv
  have R := pair_e49 g₁ g₂ h (st1 := st1) hfv hfv₂
  have hlen : (nd C₂).length = (nd C₁).length := by rw [Agree2.nd g₁ h]
  rw [hlen] at R
  have J := loop49Pair gp h40 hp hfl hfirst hchk (VL C₁).length 0 i (by omega) hP st1
    (by rw [List.take_zero]; rfl) hs1 hs2
  exact OutcomePair.preF R J

end

theorem groupFT : GroupFT := by
  intro C₁ C₂ gp h40
  have rest := rest47Pair gp h40 (fun _ => b49Pair gp h40)
  have jump := j44Pair passPos gp h40 rest
  exact out40Pair_of passPos gp h40
    (fun _ hk hv next => iter41FPair holdsOfResultF callErrPosF kidWriteWF kidFitF gp h40 hk hv next) jump

end Ssz.RISCV64.ssz_decode_value.Pub
