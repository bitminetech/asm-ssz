import SszProofs.ARM64.ssz_decode_value.PubGF7

/-!
Public trace, group F, label 46 (7488 to 7500, the `FIRST_OFFSET` check) for two runs:
`path46P : J47P → J46P`.

- `u32_same`: the encoded bytes of the two memories agree.
- `path46S`: one run, with the events written out.
- `P47`, `J47P`: the state at 7504 for two runs.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub.PF

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState nodeRec fieldRecs fieldVariable decFixedPass decFields decStep decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq step_fields)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The encoded bytes agree: a `u32` inside `[pos, end)` is the same in both memories. -/
theorem u32_same (p : Pr e₁ e₂ m₁ m₂ a) {x : Nat} (hl : pos m₁ a ≤ x) (hr : x + 4 ≤ endAddr m₁ a) :
    u32At m₂ x = u32At m₁ x := by
  obtain ⟨hco, -, -⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m₁ a p.he₁ []
  have h2 : pos m₁ a ≤ endAddr m₁ a := hco.1.1.2.2.2.1
  have h3 : endAddr m₁ a ≤ 2 ^ 56 := hco.1.2.2.2.1
  have hb : Ssz.Proofs.Reference.DecodeAgree.EncSame m₁ m₂ (pos m₁ a) (endAddr m₁ a) :=
    Ssz.Proofs.Reference.Frame.sameBytes_of_agree
      (fun q hq => (agreeOn_pr p) q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq))))))
      (by have : 2 ^ 56 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega); omega)
  exact Ssz.Proofs.Reference.DecodeAgree.enc_u32 hb hl hr

end

/-- The events of 7488 to 6248. -/
def ev46h (base sp : BitVec 64) (fai x : Nat) : List Event :=
  [aev base 7488 sp false (BitVec.ofNat 64 fai + BitVec.ofNat 64 16), bev base 7492 sp false (BitVec.ofNat 64 x) 4,
    pev base 7496 sp]

/-- The events of 7488 to 7500, passing. -/
def ev46o (base sp : BitVec 64) (fai x : Nat) : List Event := ev46h base sp fai x ++ [pev base 7500 sp]

/-- The events of 7488 to 8428, refused. -/
def ev46e (base sp : BitVec 64) (fai x : Nat) : List Event :=
  ev46h base sp fai x ++ [pev base 7500 sp, pev base 8424 sp, pev base 8428 sp]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- 7488 to 7500: the first offset word is the bytes read by pass 1, or `FIRST_OFFSET`. -/
theorem path46S (he : entry m a) (A : Adm e m a) {v : Nat} {stf st : DState} {u : State} {evs : List Event}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 7488)
    (p : PS e m a v stf (nd m a).length st u) {i : Nat} (hil : i < (fsl m a).length)
    (hv : fieldVariable (fsl m a)[i] = true) {f0 : TypeField} (hf0 : (fsl m a)[i] = f0)
    (hfl : (fsl m a).filter fieldVariable = f0 :: ((fsl m a).drop (i + 1)).filter fieldVariable)
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos)
    (x12 : u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos))
    (x13 : u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fa m a i)) :
    (¬u32At m (stf.pos + f0.sszOffset) = st.pos - stf.pos ∧
      ErrOut e m a u evs (ev46e e.base (T0 e).sp (fa m a i) (stf.pos + f0.sszOffset)) 7) ∨
    (u32At m (stf.pos + f0.sszOffset) = st.pos - stf.pos ∧
      ∃ w, Acc e m a u evs w (ev46o e.base (T0 e).sp (fa m a i) (stf.pos + f0.sszOffset)) ∧
        w.pc = e.base + BitVec.ofNat 64 7504 ∧ PS e m a v stf (nd m a).length st w ∧
        w.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos ∧
        w.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos) ∧
        w.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fa m a i)) := by
  have hk := p.hF.1
  have hb := fsl_len (m := m) (a := a)
  have hil2 : i < (nd m a).length := by omega
  obtain ⟨hlo, hhi⟩ := off_in he p hil hv
  rw [hf0] at hlo hhi
  have hpe := p.pe
  have h63 := e63 he
  -- 7488: x14 = the field's ssz_offset
  obtain ⟨ok1, val1, g1⟩ := frec he A hk hil2 (c := 16) (by omega) 7488
  rw [← ofNat_add] at ok1 val1 g1
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i7488 rfl (by decide) x13 ok1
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
  have core3 := (Acc.start core).ext (s1.trans (s2.trans s3)) c3
    (g1.append (gr.append (good_pev1 A 7496)))
    (fun j hj => k3 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun q _ => by rw [m3])
  by_cases hfo : u32At m (stf.pos + f0.sszOffset) = st.pos - stf.pos
  · refine Or.inr ⟨hfo, ?_⟩
    obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := ret e) c3 f3.pc (by decide) i7500 (by rw [hne]; simp [hfo])
    have core4 := core3.ext s4 c4 (good_pev1 A 7500) (fun j _ => j4.regs j) (fun q _ => by rw [j4.mem])
    have k4 : ∀ j, j ≠ 14#5 → j ≠ 15#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 => by
      rw [j4.regs, k3 j a1 a2]
    have m4 : u4.mem = u.mem := by rw [j4.mem, m3]
    refine ⟨u4, Acc.of_eq (by simp [ev46o, ev46h]) core4, j4.pc,
      PSx.keep he A p (fun j hj => k4 j (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [m4]) (fun q _ => by rw [m4]),
      by rw [k4 _ (by decide) (by decide)]; exact x11, by rw [k4 _ (by decide) (by decide)]; exact x12,
      by rw [k4 _ (by decide) (by decide)]; exact x13⟩
  · refine Or.inl ⟨hfo, ?_⟩
    obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := ret e) (d := 8424) c3 f3.pc (by decide) i7500 (by decide)
      (by rw [hne]; simp [hfo])
    have core4 := core3.ext s4 c4 (good_pev1 A 7500) (fun j _ => j4.regs j) (fun q _ => by rw [j4.mem])
    have hfe : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf =
        .error Ssz.Status.FIRST_OFFSET := by
      rw [fields_eq, pass_all p, hfl]; exact if_pos hfo
    have hw : wv m a = .error 7 := by rw [wv_fields p.hF, hfe]; rfl
    exact ErrOut.of_eq (by simp [ev46e, ev46h])
      (done_err_ev A core4 j4.pc (c := 7) (by simp [refusals]) hw)

end

/-! ## Two runs -/

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The facts of both runs at 7504 (label 47): field `i` is the first variable field. -/
structure P47 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (v : Nat) (stf st : DState) (i : Nat)
    (u₁ : State) (evs₁ : List Event) (u₂ : State) (evs₂ : List Event) : Prop where
  hi₁ : i < (fsl m₁ a).length
  hi₂ : i < (fsl m₂ a).length
  c₁ : Core e₁ m₁ a u₁ evs₁
  c₂ : Core e₂ m₂ a u₂ evs₂
  pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 7504
  pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 7504
  p₁ : PS e₁ m₁ a v stf (nd m₁ a).length st u₁
  p₂ : PS e₂ m₂ a v stf (nd m₂ a).length st u₂
  fl₁ : (fsl m₁ a).filter fieldVariable = (fsl m₁ a)[i] :: ((fsl m₁ a).drop (i + 1)).filter fieldVariable
  fl₂ : (fsl m₂ a).filter fieldVariable = (fsl m₂ a)[i] :: ((fsl m₂ a).drop (i + 1)).filter fieldVariable
  fv₁ : fv m₁ a (nd m₁ a).length = fa m₁ a i
  fv₂ : fv m₂ a (nd m₂ a).length = fa m₂ a i
  fo₁ : u32At m₁ (stf.pos + (fsl m₁ a)[i].sszOffset) = st.pos - stf.pos
  fo₂ : u32At m₂ (stf.pos + (fsl m₂ a)[i].sszOffset) = st.pos - stf.pos
  x11₁ : u₁.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos
  x11₂ : u₂.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos
  x12₁ : u₁.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos)
  x12₂ : u₂.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos)
  x13₁ : u₁.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fa m₁ a i)
  x13₂ : u₂.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fa m₂ a i)

/-- 7504 (label 47) for two runs. -/
def J47P (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ u₁ evs₁ u₂ evs₂ v stf st i, P47 e₁ e₂ m₁ m₂ a v stf st i u₁ evs₁ u₂ evs₂ → RestTwo e₁ e₂ u₁ u₂

theorem path46P (p : Pr e₁ e₂ m₁ m₂ a) (j47 : J47P e₁ e₂ m₁ m₂ a) : J46P e₁ e₂ m₁ m₂ a := by
  intro u₁ evs₁ u₂ evs₂ v stf st P
  have rc := refAgree_of_pr p
  have hk := P.p₁.hF.1
  have hl₂ : (nd m₂ a).length = (nd m₁ a).length := by rw [rc.nd]
  have hb := fsl_len (m := m₁) (a := a)
  rcases fv_spec p.he₁ (nd m₁ a).length (by omega) with ⟨hz, _⟩ | ⟨i, hi, hv, hbf, hfv⟩
  · exact absurd hz P.nz₁
  have hil : i < (fsl m₁ a).length := by omega
  have hil₂ : i < (fsl m₂ a).length := by rw [fsl_same p hk]; exact hil
  have hfe : (fsl m₂ a)[i]'hil₂ = (fsl m₁ a)[i]'hil := fsl_get_same p hk hil hil₂
  have hv₂ : fieldVariable (fsl m₂ a)[i] = true := by rw [hfe]; exact hv
  have hfv₂ : fv m₂ a (nd m₂ a).length = fa m₂ a i := by
    rw [hl₂, fv_same p hk, fa_same p]; exact hfv
  have hfl := filter_first hil hv hbf
  obtain ⟨hlo, hhi⟩ := off_in p.he₁ P.p₁ hil hv
  generalize hf0 : (fsl m₁ a)[i] = f0 at hlo hhi hfl hfe
  have hfl₂ : (fsl m₂ a).filter fieldVariable = f0 :: ((fsl m₂ a).drop (i + 1)).filter fieldVariable := by
    rw [fsl_same p hk]; exact hfl
  have x13₁ : u₁.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fa m₁ a i) := by rw [P.x13₁, hfv]
  have x13₂ : u₂.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fa m₂ a i) := by rw [P.x13₂, hfv₂]
  have hu : u32At m₂ (stf.pos + f0.sszOffset) = u32At m₁ (stf.pos + f0.sszOffset) :=
    u32_same p hlo (by have := P.p₁.pe; omega)
  have hpos : pos m₁ a ≤ stf.pos + f0.sszOffset := hlo
  have R₁ := path46S p.he₁ p.A₁ P.c₁ P.pc₁ P.p₁ hil hv hf0 hfl P.x11₁ P.x12₁ x13₁
  have R₂ := path46S p.he₂ p.A₂ P.c₂ P.pc₂ P.p₂ hil₂ hv₂ hfe hfl₂ (f0 := f0) P.x11₂ P.x12₂ x13₂
  have hL : ev46o e₂.base (T0 e₂).sp (fa m₂ a i) (stf.pos + f0.sszOffset) =
      ev46o e₁.base (T0 e₁).sp (fa m₁ a i) (stf.pos + f0.sszOffset) := by
    rw [p.base, T0sp_eq p, fa_same p]
  have hLe : ev46e e₂.base (T0 e₂).sp (fa m₂ a i) (stf.pos + f0.sszOffset) =
      ev46e e₁.base (T0 e₁).sp (fa m₁ a i) (stf.pos + f0.sszOffset) := by
    rw [p.base, T0sp_eq p, fa_same p]
  rcases R₁ with ⟨hfo, E₁⟩ | ⟨hfo, w₁, a₁, pcw₁, q₁, y11₁, y12₁, y13₁⟩
  · rcases R₂ with ⟨-, E₂⟩ | ⟨hfo₂, -⟩
    · exact err_pair p E₁ E₂ hLe
    · exact absurd (hu.symm.trans hfo₂) hfo
  · rcases R₂ with ⟨hfo₂, -⟩ | ⟨hfo₂, w₂, a₂, pcw₂, q₂, y11₂, y12₂, y13₂⟩
    · exact absurd (hu.trans hfo) hfo₂
    · rw [hL] at a₂
      refine (Two.of_eq a₁.seg a₂.seg).rest ?_
      exact j47 w₁ _ w₂ _ v stf st i
        ⟨hil, hil₂, a₁.core, a₂.core, pcw₁, pcw₂, q₁, q₂, by rw [hf0]; exact hfl, by rw [hfe]; exact hfl₂,
          hfv, hfv₂, by rw [hf0]; exact hfo, by rw [hfe]; exact hfo₂, y11₁, y11₂, y12₁, y12₂, y13₁, y13₂⟩

end

end Ssz.ARM64.ssz_decode_value.Pub.PF
