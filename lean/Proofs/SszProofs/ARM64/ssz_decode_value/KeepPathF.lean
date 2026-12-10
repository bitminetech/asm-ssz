import SszProofs.ARM64.ssz_decode_value.PathF47I
import SszProofs.ARM64.ssz_decode_value.KeepFSpans
import SszProofs.ARM64.ssz_decode_value.KeepFA
import SszProofs.ARM64.ssz_decode_value.KeepF9
import SszProofs.ARM64.ssz_decode_value.KeepF8
import SszProofs.ARM64.ssz_decode_value.KeepF1

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState nodeRec fieldRecs fieldVariable decFixedPass decFields decFinish varSpans
  checkSpans decBodies decStep)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq fields_bodies step_fields)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem path47_keeping (en : ErrNZ) (cs : CallStores) :
    ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → KeepIH m a →
      J288K stB e m a → J47K stB e m a := by
  intro e m a he adm ih keep j288 u evs v stf st i hi core hl pc p hfl hfv hfo x11 x12 x13 before
  have A : Adm e m a := adm
  have hk := p.hF.1
  have fend := fend_of he hk
  have hb := bud (fun m a => stB_ge m a) he hk
  have hL := fsl_len (m := m) (a := a)
  -- the first variable field is `i`
  rcases fv_spec he (nd m a).length hL.symm.le with ⟨hz, _⟩ | ⟨i', hi', hv, hbf, hfv'⟩
  · exfalso
    have := fa_ge he i
    rw [hfv] at hz
    omega
  have hii : i' = i := fa_inj (by rw [← hfv', hfv])
  subst hii
  have pf0 : PosF (fsl m a) ((fsl m a)[i'] :: ((fsl m a).drop (i' + 1)).filter fieldVariable) i' 0 :=
    posF_first hfl hi hv (fun i0 _ hlt => hbf i0 hlt)
  -- 7504: X28 = the first variable field's record
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret e) core.ctx pc (by decide) i7504 rfl (by decide)
  have core1 := core.reg s1 c1 (good_pev1 A _) r1
  have x28 : u1.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i') := by rw [r1.val, x13]
  have p0 := LS.of_PS p
  have p1' := p0.kp (x := u1) (by rw [r1.mem]) (by rw [r1.other _ (by decide)]) (by rw [r1.other _ (by decide)])
  rw [hfv] at p1'
  refine spans_loop_keeping en cs ih keep he A fend hk j288 hfl hfo rfl pf0 _ 0 i' u1 _ rfl core1 ?_ r1.pc p1' x28 pf0
    (fun j hj => absurd hj (by omega)) (before.mem_eq r1.mem)
  have e1 : (nd m a).length * (Cb m a + 64) = (nd m a).length * Cb m a + (nd m a).length * 64 := Nat.mul_add _ _ _
  have e2 : (nd m a).length * (Cb m a + 40) = (nd m a).length * Cb m a + (nd m a).length * 40 := Nat.mul_add _ _ _
  have e3 : ((nd m a).length - i') * (Cb m a + 40) ≤ (nd m a).length * (Cb m a + 40) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem path_f_keeping (en : ErrNZ) (cs : CallStores) :
    ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → KeepIH m a →
      J288K stB e m a → J40K stB e m a := by
  intro e m a he adm ih keep j288
  by_cases hk : (nd m a).kind = Ssz.Layout.kindContainer
  · exact head40_keeping he adm (pass1_keeping en cs ih keep stB_ge he adm (fend_of he hk)
      (path44_keeping stB_ge he adm (path46_keeping stB_ge he adm (path47_keeping en cs e m a he adm ih keep j288)) j288))
  · intro u evs v stf _ _ _ hF
    exact absurd hF.1 hk

end
end Ssz.ARM64.ssz_decode_value
