import SszProofs.ARM64.ssz_decode_value.PathF47C

/-!
Group (f), labels 47 and 49, the walk side with the call's state.

- `fields_bodies_eq`, `wv_chk_err`, `wv_bodies_err`, `step_bodies_ok`: the verdict of label 40
  once pass 1 and the first offset are checked.
- `bod_step`: one more body of label 49 (the child call of variable field `i`, number `k`).
- `var_call`: the child call as a `DecCall`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState nodeRec fieldRecs fieldVariable decFixedPass decFields decFinish varSpans
  checkSpans decBodies decStep)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq fields_bodies step_fields)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childFuel)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem fields_bodies_eq {v : Nat} {stf s1 : DState}
    (hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok s1)
    {f0 : TypeField} {rest : List TypeField} (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ()) :
    decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf =
      decBodies (kid m a) v (varSpans m stf.pos (scope m a) (f0 :: rest)) s1 :=
  fields_bodies (kid m a) (nd m a) v stf s1 hpass f0 rest hfl hfirst hchk

theorem wv_chk_err {v : Nat} {stf s1 : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok s1)
    {f0 : TypeField} {rest : List TypeField} (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = s1.pos - stf.pos) {c : Nat}
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .error c) : wv m a = .error c := by
  have hfe : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf = .error c := by
    rw [fields_eq, hpass]
    dsimp only
    rw [hfl]
    dsimp only
    rw [if_neg (fun h => h hfirst), hchk]
  rw [wv_fields hF, hfe]; rfl

theorem wv_bodies_err {v : Nat} {stf s1 : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok s1)
    {f0 : TypeField} {rest : List TypeField} (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ()) {c : Nat}
    (h : decBodies (kid m a) v (varSpans m stf.pos (scope m a) (f0 :: rest)) s1 = .error c) : wv m a = .error c := by
  rw [wv_fields hF, fields_bodies_eq hpass hfl hfirst hchk, h]; rfl

theorem step_bodies_ok {v : Nat} {stf s1 st : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok s1)
    {f0 : TypeField} {rest : List TypeField} (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ())
    (h : decBodies (kid m a) v (varSpans m stf.pos (scope m a) (f0 :: rest)) s1 = .ok st) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st) := by
  rw [step_fields hF, fields_bodies_eq hpass hfl hfirst hchk, h]

/-- One more body of label 49. -/
theorem bod_step {v : Nat} {stf s1 st : DState} {f0 : TypeField} {rest : List TypeField} {i k : Nat}
    (hi : i < (fsl m a).length) (pf : PosF (fsl m a) (f0 :: rest) i k)
    (hpre : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take k) s1 = .ok st) :
    decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take (k + 1)) s1 =
      kid m a (fsl m a)[i].node ⟨v + (fsl m a)[i].memOffset, v, Ssz.Layout.formPlace⟩
        (stopOf m stf.pos (scope m a) (f0 :: rest) k - u32At m (stf.pos + (fsl m a)[i].sszOffset)) st := by
  have hkV := posF_lt pf
  have hkl : k < (varSpans m stf.pos (scope m a) (f0 :: rest)).length := by rw [vs_len]; exact hkV
  have hV : (f0 :: rest)[k] = (fsl m a)[i] := posF_get pf hkV hi
  rw [bod_succ hkl hpre, vs_get _ _ _ _ k hkV, hV]

/-- The child call of variable field `i` (number `k`) as a `DecCall`. -/
theorem var_call {v : Nat} {stf s1 st : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok s1)
    {f0 : TypeField} {rest : List TypeField} (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ()) {i k : Nat}
    (hi : i < (fsl m a).length) (pf : PosF (fsl m a) (f0 :: rest) i k)
    (hpre : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take k) s1 = .ok st) :
    DecCall (D m a) m (endAddr m a) (childFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a)
      (fsl m a)[i].node ⟨v + (fsl m a)[i].memOffset, v, Ssz.Layout.formPlace⟩
      (stopOf m stf.pos (scope m a) (f0 :: rest) k - u32At m (stf.pos + (fsl m a)[i].sszOffset)) st := by
  have hkV := posF_lt pf
  have hkl : k < (varSpans m stf.pos (scope m a) (f0 :: rest)).length := by rw [vs_len]; exact hkV
  have hV : (f0 :: rest)[k] = (fsl m a)[i] := posF_get pf hkV hi
  have h := DecCall.varField (m := m) (e := endAddr m a) (F := childFuel (D m a)) (scope := scope m a)
    v stf s1 hF hpass f0 rest hfl hfirst hchk k hkl st hpre
  rw [vs_get _ _ _ _ k hkV, hV] at h
  exact h

end

end Ssz.ARM64.ssz_decode_value
