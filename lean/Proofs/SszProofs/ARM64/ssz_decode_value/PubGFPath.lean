import SszProofs.ARM64.ssz_decode_value.PubGFSpanPair
import SszProofs.ARM64.ssz_decode_value.PubGF8

namespace Ssz.ARM64.ssz_decode_value.Pub.PF

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (pev)
open Ssz.Layout (TypeField)
open Ssz.Reference (u32At fieldVariable)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem callPairP : CallPairP := by
  intro e₁ e₂ m₁ m₂ a pr ih u₁ u₂ evs₁ evs₂ c₁ c₂ o rp rb rs rn f dc pc₁ pc₂ ho ho' off cbl hd hs hn hn'
    j t sc st vp₁ vb₁ vf vs₁ vn₁ vp₂ vb₂ vs₂ vn₂ cur₁ cur₂ si₁ si₂ h₁ h₂
  obtain ⟨g₁, g₂, L₁, L₂, tw, cg₁, cg₂, pcg₁, pcg₂, kept₁, kept₂, fr₁, fr₂, res₁, res₂⟩ :=
    pge_de_call errNZ callStores pr ih c₁ c₂ dc pc₁ pc₂ ho ho' cbl hd hs hn hn'
      vp₁ vb₁ vf vs₁ vn₁ vp₂ vb₂ vs₂ vn₂ cur₁ si₁ h₁ cur₂ si₂ h₂
  exact ⟨g₁, g₂, L₁, L₂, cg₁, cg₂, tw, pcg₁, pcg₂, kept₁, kept₂, fr₁, fr₂, res₁, res₂⟩

/-- Start the span checks at the first variable field. -/
theorem path47P {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a) : J47P e₁ e₂ m₁ m₂ a := by
  intro u₁ evs₁ u₂ evs₂ v stf st i P
  have hk₁ := P.p₁.hF.1
  have hk₂ := P.p₂.hF.1
  have hL := fsl_len (m := m₁) (a := a)
  have fEq := fsl_same pr hk₁
  rcases fv_spec pr.he₁ (nd m₁ a).length hL.symm.le with ⟨hz, _⟩ | ⟨j, hj, hv, skip, jf⟩
  · exfalso
    have := fa_ge pr.he₁ i
    rw [P.fv₁] at hz
    omega
  have hj' : j = i := fa_inj (by rw [← jf, P.fv₁])
  subst j
  let f0 := (fsl m₁ a)[i]'P.hi₁
  let rest := ((fsl m₁ a).drop (i + 1)).filter fieldVariable
  have fl₁ : (fsl m₁ a).filter fieldVariable = f0 :: rest := P.fl₁
  have fl₂ : (fsl m₂ a).filter fieldVariable = f0 :: rest := by rw [fEq]; exact fl₁
  have fieldEq : (fsl m₂ a)[i]'P.hi₂ = f0 := List.getElem_of_eq fEq P.hi₂
  have first₂ : u32At m₂ (stf.pos + f0.sszOffset) = st.pos - stf.pos := by
    rw [← fieldEq]
    exact P.fo₂
  have pos₁ : PosF (fsl m₁ a) (f0 :: rest) i 0 := posF_first fl₁ P.hi₁ hv (fun i0 _ h => skip i0 h)
  have pos₂ : PosF (fsl m₂ a) (f0 :: rest) i 0 := by rw [fEq]; exact pos₁
  obtain ⟨v₁, sg₁, c₁, r₁⟩ := step_mov (ret := ret e₁) P.c₁.ctx P.pc₁ (by decide) i6256 rfl (by decide)
  obtain ⟨v₂, sg₂, c₂, r₂⟩ := step_mov (ret := ret e₂) P.c₂.ctx P.pc₂ (by decide) i6256 rfl (by decide)
  have a₁ := (Pub.Acc.start P.c₁).regE sg₁ c₁ (good_pev1 pr.A₁ 6256) r₁
  have a₂ := (Pub.Acc.start P.c₂).regE sg₂ c₂ (good_pev1 pr.A₂ 6256) r₂
  have ls₁ := (LS.of_PS P.p₁).kp r₁.mem (r₁.other _ (by decide)) (r₁.other _ (by decide))
  have ls₂ := (LS.of_PS P.p₂).kp r₂.mem (r₂.other _ (by decide)) (r₂.other _ (by decide))
  rw [P.fv₁] at ls₁
  rw [P.fv₂, fa_same pr] at ls₂
  exact (two_of_pr sg₁ sg₂ (by rw [pr.base, pge_T0 pr])).rest
    (span_loop_pair pr ihp J hk₁ hk₂ fl₁ fl₂ P.fo₁ first₂ rfl (fa_same pr i).symm pos₁ pos₂
      (f0 :: rest).length 0 i v₁ _ v₂ _ (Nat.sub_zero _) a₁.core a₂.core r₁.pc r₂.pc ls₁ ls₂
      (by rw [r₁.val, P.x13₁]) (by rw [r₂.val, P.x13₂]) pos₁ pos₂
      (fun j h => absurd h (by omega)) (fun j h => absurd h (by omega)))

/-- The container's fixed-field pass, offset checks, and variable-field recursion. -/
theorem pathFP : PathFP := by
  intro e₁ e₂ m₁ m₂ a pr ihp J
  exact head40P pr (pass1P callPairP pr ihp (path44P pr (path46P pr (path47P pr ihp J)) J))

end Ssz.ARM64.ssz_decode_value.Pub.PF
