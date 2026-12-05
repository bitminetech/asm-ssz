import SszProofs.ARM64.ssz_decode_value.PathF47H

/-!
Group (f), label 47 (6256 to 6512): `path47 : PathF47 stB`.

`mov x28, x13` (6256), then `spans_loop` from the first variable field.
-/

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
set_option maxHeartbeats 4000000

theorem fa_inj {m : Bytes} {a : Args} {i j : Nat} (h : fa m a i = fa m a j) : i = j := by
  unfold fa Ssz.Layout.Descriptor.fieldAddr at h
  simp only [Ssz.Layout.fieldStride] at h
  omega

/-- Label 47: the span checks and the bodies of the variable fields. -/
theorem path47 (en : ErrNZ) (cs : CallStores) : PathF47 stB := by
  intro e m a he adm ih j288 u evs v stf st i hi core hl pc p hfl hfv hfo x11 x12 x13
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
  -- 6256: X28 = the first variable field's record
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret e) core.ctx pc (by decide) i6256 rfl (by decide)
  have core1 := core.reg s1 c1 (good_pev1 A _) r1
  have x28 : u1.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i') := by rw [r1.val, x13]
  have p0 := LS.of_PS p
  have p1' := p0.kp (x := u1) (by rw [r1.mem]) (by rw [r1.other _ (by decide)]) (by rw [r1.other _ (by decide)])
  rw [hfv] at p1'
  refine spans_loop en cs ih he A fend hk j288 hfl hfo rfl pf0 _ 0 i' u1 _ rfl core1 ?_ r1.pc p1' x28 pf0
    (fun j hj => absurd hj (by omega))
  have e1 : (nd m a).length * (Cb m a + 64) = (nd m a).length * Cb m a + (nd m a).length * 64 := Nat.mul_add _ _ _
  have e2 : (nd m a).length * (Cb m a + 40) = (nd m a).length * Cb m a + (nd m a).length * 40 := Nat.mul_add _ _ _
  have e3 : ((nd m a).length - i') * (Cb m a + 40) ≤ (nd m a).length * (Cb m a + 40) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

end Ssz.ARM64.ssz_decode_value
