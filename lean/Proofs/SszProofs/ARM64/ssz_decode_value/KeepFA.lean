import SszProofs.ARM64.ssz_decode_value.PathFA
import SszProofs.ARM64.ssz_decode_value.KeepFDefs

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState nodeRec fieldRecs fieldVariable decFixedPass decFields decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt fields_eq)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem path46_keeping (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (he : entry m a) (A : Adm e m a) (j47 : J47K stB e m a) :
    J46K stB e m a := by
  intro u evs v stf st core hl pc p h0 x11 x12 x13 before
  have hk := p.hF.1
  have hb := fsl_len (m := m) (a := a)
  rcases fv_spec he (nd m a).length (by omega) with ⟨hz, _⟩ | ⟨i, hi, hv, hbf, hfv⟩
  · exact absurd hz h0
  have hil : i < (fsl m a).length := by omega
  have hil2 : i < (nd m a).length := by omega
  obtain ⟨hlo, hhi⟩ := off_in he p hil hv
  have hfl := filter_first hil hv hbf
  generalize hf0 : (fsl m a)[i] = f0 at hlo hhi hfl
  have hpe := p.pe
  have h63 := e63 he
  -- 7488: x14 = the field's ssz_offset
  obtain ⟨ok1, val1, g1⟩ := frec he A hk hil2 (c := 16) (by omega) 7488
  rw [← ofNat_add] at ok1 val1 g1
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i7488 rfl (by decide)
    (by rw [x13, ← hfv]) ok1
  have v14 : u1.readReg64 (.gpr 14#5) = BitVec.ofNat 64 f0.sszOffset := by
    rw [r1.val, val1, ← hf0, fsl_get hil]; rfl
  -- 7492: w15 = the offset word
  obtain ⟨cr, vr, gr⟩ := pe_word he A c1 hlo (by omega) 7492
  have ad : u1.readReg64 (.gpr 11#5) + (u1.readReg64 (.gpr 14#5) <<< 0) =
      BitVec.ofNat 64 (stf.pos + f0.sszOffset) := by
    rw [r1.other 11#5 (by decide), x11, v14, BitVec.shiftLeft_zero, ofNat_add]
  obtain ⟨u2, s2, c2, r2⟩ := step_ldrw_reg (ret := ret e) c1 r1.pc (by decide) i7492 rfl (by decide)
    (by rw [ad]; exact cr)
  rw [ad] at s2
  have v15 : u2.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (u32At m (stf.pos + f0.sszOffset)) := by
    rw [r2.val, ad]; exact vr
  -- 7496, 7500: the compare
  obtain ⟨u3, s3, c3, f3⟩ := step_cmp (ret := ret e) c2 r2.pc (by decide) i7496
  have ult := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (stf.pos + f0.sszOffset)
  have hne : ConditionHolds .NE u3.pstate =
      !decide (u32At m (stf.pos + f0.sszOffset) = st.pos - stf.pos) := by
    rw [f3.pstate, ne_iff', v15, r2.other 12#5 (by decide), r1.other 12#5 (by decide), x12]
    simp only [ofNat_eq_iff (show u32At m (stf.pos + f0.sszOffset) < 2 ^ 64 by omega)
      (show st.pos - stf.pos < 2 ^ 64 by omega)]
  have k3 : ∀ j, j ≠ 14#5 → j ≠ 15#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 => by
    rw [f3.regs, r2.other _ a2, r1.other _ a1]
  have m3 : u3.mem = u.mem := by rw [f3.mem, r2.mem, r1.mem]
  have g4 := g1.append (gr.append ((good_pev1 A 7496).append (good_pev1 A 7500)))
  have keepC : ∀ {y : State}, (∀ j, j ≠ 14#5 → j ≠ 15#5 → y.readReg64 (.gpr j) = u.readReg64 (.gpr j)) →
      ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → y.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun h j hj => h j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
  by_cases hfo : u32At m (stf.pos + f0.sszOffset) = st.pos - stf.pos
  · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := ret e) c3 f3.pc (by decide) i7500 (by rw [hne]; simp [hfo])
    have core4 := core.ext (s1.trans (s2.trans (s3.trans s4))) c4 g4
      (keepC fun j a1 a2 => by rw [j4.regs, k3 j a1 a2]) (fun q _ => by rw [j4.mem, m3])
    have k4 : ∀ j, j ≠ 14#5 → j ≠ 15#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 => by
      rw [j4.regs, k3 j a1 a2]
    refine j47 u4 _ v stf st i hil core4 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j4.pc (PSx.keep he A p (fun j hj => k4 j (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [j4.mem, m3]) (fun q _ => by rw [j4.mem, m3]))
      (by rw [hf0]; exact hfl) hfv (by rw [hf0]; exact hfo) (by rw [k4 _ (by decide) (by decide)]; exact x11) (by rw [k4 _ (by decide) (by decide)]; exact x12)
      (by rw [k4 _ (by decide) (by decide), x13, hfv]) (before.mem_eq (by rw [j4.mem, m3]))
  · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := ret e) (d := 8424) c3 f3.pc (by decide) i7500 (by decide)
      (by rw [hne]; simp [hfo])
    have core4 := core.ext (s1.trans (s2.trans (s3.trans s4))) c4 g4
      (keepC fun j a1 a2 => by rw [j4.regs, k3 j a1 a2]) (fun q _ => by rw [j4.mem, m3])
    have hb2 := bud hB he hk
    refine done_err_keeping A core4 j4.pc (c := 7) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have hfe : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf =
        .error Ssz.Status.FIRST_OFFSET := by
      rw [fields_eq, pass_all p, hfl]; exact if_pos hfo
    rw [wv_fields p.hF, hfe]; rfl

end
end Ssz.ARM64.ssz_decode_value
