import SszProofs.ARM64.ssz_decode_value.PathF9
import SszProofs.ARM64.ssz_decode_value.PathE3

/-!
Group (f), label 46 (7488 to 7500): the `FIRST_OFFSET` check.

- `filter_first`: the variable fields of a list whose first variable field is `i`.
- `J47`: the state at 7504 (the span checks), the first offset equal to the bytes read.
- `path46 : J47 → J46`.
- `PathF47`: label 47 for every call of the group; `path_f46`, `path_f47` (`PathF` from it).
-/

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
set_option maxHeartbeats 4000000

theorem filter_first {l : List TypeField} {i : Nat} (hi : i < l.length) (hv : fieldVariable l[i] = true)
    (hb : ∀ i' (h : i' < i), fieldVariable (l[i']'(by omega)) = false) :
    l.filter fieldVariable = l[i] :: (l.drop (i + 1)).filter fieldVariable := by
  have ht : (l.take i).filter fieldVariable = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < i := by simp at hj; omega
    rw [List.getElem_take, hb j hj']
    decide
  conv => lhs; rw [← List.take_append_drop i l]
  rw [List.filter_append, ht, List.nil_append, List.drop_eq_getElem_cons hi, List.filter_cons_of_pos hv]

/-- 7504 (label 47): the first offset is the bytes read; field `i` is the first variable one. -/
def J47 (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs v stf st (i : Nat) (hi : i < (fsl m a).length), Core e m a u evs →
    evs.length ≤ 160 + (nd m a).length * (Cb m a + 64) →
    u.pc = e.base + BitVec.ofNat 64 7504 → PS e m a v stf (nd m a).length st u →
    (fsl m a).filter fieldVariable = (fsl m a)[i] :: ((fsl m a).drop (i + 1)).filter fieldVariable →
    fv m a (nd m a).length = fa m a i →
    u32At m (stf.pos + (fsl m a)[i].sszOffset) = st.pos - stf.pos →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos →
    u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos) →
    u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fa m a i) → Done e m a stB

/-- Label 47 for every call of the group. -/
def PathF47 (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J288 stB e m a → J47 stB e m a

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- The first variable field's offset word lies in the bytes read by pass 1. -/
theorem off_in (he : entry m a) {v : Nat} {stf st : DState} {u : State} (p : PS e m a v stf (nd m a).length st u)
    {i : Nat} (hi : i < (fsl m a).length) (hv : fieldVariable (fsl m a)[i] = true) :
    pos m a ≤ stf.pos + (fsl m a)[i].sszOffset ∧ stf.pos + (fsl m a)[i].sszOffset + 4 ≤ st.pos := by
  have hk := p.hF.1
  obtain ⟨_, hfv, ho⟩ := ffacts he hk hi
  have hp0 : stf.pos = pos m a := by
    obtain ⟨_, _, h⟩ := p.hF
    rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have h4 : fw (D m a) (fsl m a)[i] = 4 := by
    rw [hv] at hfv
    rw [fw_eq, if_pos (by simpa using hfv.symm)]
  have hs := sum_succ (D m a) hi
  have hall : (((fsl m a).take (i + 1)).map (fw (D m a))).sum ≤
      (((fsl m a).take (nd m a).length).map (fw (D m a))).sum := by
    rw [← fsl_len, List.take_length]
    have := congrArg (fun l => (l.map (fw (D m a))).sum) (List.take_append_drop (i + 1) (fsl m a))
    simp only [List.map_append, List.sum_append] at this
    omega
  have hpos := p.pos
  omega

/-- 7488 to 7500: the `FIRST_OFFSET` check. -/
theorem path46 (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (he : entry m a) (A : Adm e m a) (j47 : J47 stB e m a) :
    J46 stB e m a := by
  intro u evs v stf st core hl pc p h0 x11 x12 x13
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
      (by rw [k4 _ (by decide) (by decide), x13, hfv])
  · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := ret e) (d := 8424) c3 f3.pc (by decide) i7500 (by decide)
      (by rw [hne]; simp [hfo])
    have core4 := core.ext (s1.trans (s2.trans (s3.trans s4))) c4 g4
      (keepC fun j a1 a2 => by rw [j4.regs, k3 j a1 a2]) (fun q _ => by rw [j4.mem, m3])
    have hb2 := bud hB he hk
    refine done_err A core4 j4.pc (c := 7) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have hfe : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf =
        .error Ssz.Status.FIRST_OFFSET := by
      rw [fields_eq, pass_all p, hfl]; exact if_pos hfo
    rw [wv_fields p.hF, hfe]; rfl

theorem path_f46 (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a) (h47 : PathF47 stB) : PathF46 stB :=
  fun e m a he adm ih j288 => path46 hB he adm (h47 e m a he adm ih j288)

end

/-- Group (f) for the instruction bound of `Paths`, from label 47. -/
theorem path_f47 (en : ErrNZ) (cs : CallStores) (h47 : PathF47 stB) : PathF stB :=
  path_f en cs (path_f46 (fun m a => stB_ge m a) h47)

end Ssz.ARM64.ssz_decode_value
