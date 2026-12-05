import SszProofs.X86_64.ssz_decode_value.PathF11

/-! Group (f) on x86-64: label 46 (offsets 1072 to 1096), the check of the first variable offset.

- `PF.stf_pos`, `PF.sum_mono`, `PF.offFit`: the offsets of the variable fields lie in the bytes pass 1 read.
- `P47`: the state at 1097 (label 47) with the walk facts of the spans loop.
- `Setup.pf_l46`: from `P46`: the `FIRST_OFFSET` refusal, or `P47` for the first variable field. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err step_fields fields_eq)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem PF.stf_pos {m : Bytes} {a : Args} {v : Nat} {stf : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf) : stf.pos = pos m a := by
  obtain ⟨_, _, h⟩ := hF
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem PF.sum_mono (D : Descriptor) (fs : List TypeField) {n : Nat} :
    ∀ k, n ≤ k → k ≤ fs.length → ((fs.take n).map (fw D)).sum ≤ ((fs.take k).map (fw D)).sum := by
  intro k hnk
  induction k, hnk using Nat.le_induction with
  | base => intro _; exact le_refl _
  | succ k hk ih =>
    intro hl
    rw [PF.sum_succ D (by omega)]
    have := ih (by omega)
    omega

/-- The offset of a variable field lies in the bytes pass 1 read. -/
theorem PF.offFit {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a)
    (hk : (nd m a).kind = kindContainer) {v : Nat} {stf st1 : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (hpos : st1.pos = stf.pos + (((fsl m a).take (nd m a).length).map (fw (D m a))).sum)
    (hpe : st1.pos ≤ endAddr m a) :
    ∀ j, ∀ hj : j < (fsl m a).length, fieldVariable (fsl m a)[j] = true →
      pos m a ≤ stf.pos + (fsl m a)[j].sszOffset ∧ stf.pos + (fsl m a)[j].sszOffset + 4 ≤ endAddr m a := by
  intro j hj hv
  obtain ⟨-, hvz, hoff⟩ := PF.ffacts he hk hj
  have hz : (nodeRec (D m a) (fsl m a)[j].node).sszSize = 0 := of_decide_eq_true (hvz.symm.trans hv)
  have hfw : fw (D m a) (fsl m a)[j] = 4 := by rw [PF.fw_eq, if_pos hz]
  have hs := PF.sum_succ (D m a) hj
  rw [hfw] at hs
  have hm := PF.sum_mono (D m a) (fsl m a) (n := j + 1) (nd m a).length (by rw [← PF.fsl_len]; omega)
    (by rw [PF.fsl_len])
  have hp := PF.stf_pos hF
  rw [hoff]
  constructor <;> omega

/-- The state at 1097 (label 47): the record `i` is the variable field number `q`; the spans before are
in order. -/
structure P47 (e : Env) (m : Bytes) (a : Args) (u : Cpu) (V : Nat → Val) (v : Nat) (stf st1 : DState)
    (f0 : TypeField) (rest : List TypeField) (i0 i q : Nat) : Prop where
  fs : FSt e m a u V st1
  rip : u.rip = pcOf dv e.link 1097
  hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf
  pass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1
  hfl : (fsl m a).filter fieldVariable = f0 :: rest
  hfirst : u32At m (stf.pos + f0.sszOffset) = st1.pos - stf.pos
  hP0 : PosF (fsl m a) (f0 :: rest) i0 0
  hP : PosF (fsl m a) (f0 :: rest) i q
  chk : ∀ j (hj : j < q) (hjl : j < (f0 :: rest).length),
    ¬ stopOf m stf.pos (scope m a) (f0 :: rest) j < u32At m (stf.pos + ((f0 :: rest)[j]).sszOffset)
  hoff : ∀ j, ∀ hj : j < (fsl m a).length, fieldVariable (fsl m a)[j] = true →
    pos m a ≤ stf.pos + (fsl m a)[j].sszOffset ∧ stf.pos + (fsl m a)[j].sszOffset + 4 ≤ endAddr m a
  r14 : u.regs.get .r14 = nv v
  rbp : u.regs.get .rbp = nv (scope m a)
  l48 : V 0x48 = nv (fa m a i)
  l58 : V 0x58 = nv stf.pos
  l60 : V 0x60 = nv (fa m a i0)
  l68 : V 0x68 = nv (fa m a (nd m a).length)

theorem PF.fields_first {m : Bytes} {a : Args} {n : TypeNode} {v scope : Nat} {stf st1 : DState}
    {f0 : TypeField} {rest : List TypeField}
    (hp : decFixedPass (D m a) (kid m a) v (endAddr m a) (fieldRecs (D m a) n) stf = .ok st1)
    (hfl : (fieldRecs (D m a) n).filter fieldVariable = f0 :: rest)
    (hbad : ¬ u32At m (stf.pos + f0.sszOffset) = st1.pos - stf.pos) :
    decFields (D m a) m (kid m a) n v scope (endAddr m a) stf = .error Ssz.Status.FIRST_OFFSET := by
  rw [fields_eq, hp]; dsimp only; rw [hfl]; dsimp only; rw [if_pos hbad]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 16000000 in
/-- Label 46: the first offset is the bytes read, else `FIRST_OFFSET`. -/
theorem pf_l46 (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val}
    {v : Nat} {stf st1 : DState} {i0 : Nat} (P : P46 e m a u V v stf st1 i0) {n : Nat} (hr : Reach e m a u n)
    (hn : n + 64 ≤ stepBound m a)
    (go : ∀ u' V' n' f0 rest, P47 e m a u' V' v stf st1 f0 rest i0 i0 0 → Reach e m a u' n' → n' ≤ n + 8 →
      Fin stepBound e m a) : Fin stepBound e m a := by
  have he := h.entry
  have hi0 := P.hi
  have hi2 : i0 < (nd m a).length := by rw [← PF.fsl_len]; exact hi0
  have hread : st1.pos - stf.pos < 2 ^ 64 := by have := PF.end_le he; have := P.pe; omega
  have hsog : (fsl m a)[i0] = fieldAt m (fa m a i0) := PF.fsl_get hi0
  have hoff := PF.offFit he hk P.hF P.pos P.pe
  have hfl0 := PF.filter_first hi0 P.hv P.hb
  have hP00 := posF_first (fs := fsl m a) hfl0 hi0 P.hv P.hb
  have hoffi0 := hoff i0 hi0 P.hv
  obtain ⟨f, hf⟩ : ∃ f, (fsl m a)[i0] = f := ⟨_, rfl⟩
  rw [hf] at hsog hfl0 hP00 hoffi0
  have hso : f.sszOffset = u64At m (fa m a i0 + 16) := by rw [hsog]; rfl
  -- 1072: rdx := [rcx + 0x10]
  have w1 := h.pf_recWord P.fs.cur hk hi2 16 (by omega)
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op P.fs (j := 1072) i1072_l P.rip rfl rfl
    (h.pf_safe_of (accessOf_load u 4 .rdx .rcx 0x10#64)
      (fun k hk => Or.inr (by rw [P.rcx, PF.nv_addl]; exact w1.2 k hk)))
    (movLoad_step u P.fs.core.fr.live .rdx .rcx 0x10#64 4) (rk (R := u.regs) (by decide))
  have x1 : s1.regs.get .rdx = nv f.sszOffset := by
    rw [rg1, Regs.get_set_same, P.rcx, PF.nv_addl, w1.1, hso]
  -- 1076: rdx += [SP + 0x58]
  have ha2 := h.pf_addr F1.core 0x58
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := 1076) i1076_l rp1 rfl rfl
    (h.pf_safe_of (accessOf_addRMd s1 5 .rdx .rsp 0x58#64)
      (fun k hk => by rw [ha2]; exact h.pf_safeLoc F1.core 0x58 (by omega) false k hk))
    (addRMd_step s1 F1.core.fr.live .rdx .rsp 0x58#64 5) (rk (R := s1.regs) (by decide))
  have x2 : s2.regs.get .rdx = nv (stf.pos + f.sszOffset) := by
    rw [rg2, Regs.get_set_same, x1, ha2, F1.loc 0x58 (by decide), P.l58, ← BitVec.ofNat_add, Nat.add_comm]
  -- 1081: edx := [rdx]
  have w3 := h.pf_enc32 F2.cur hoffi0
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 1081) i1081_l rp2 rfl rfl
    (h.pf_safe_of (accessOf_loadD s2 2 .rdx .rdx 0x0#64)
      (fun k hk => Or.inr (by rw [x2, BitVec.add_zero]; exact w3.2 k hk)))
    (movLoadD_step s2 F2.core.fr.live .rdx .rdx 0x0#64 2) (rk (R := s2.regs) (by decide))
  have x3 : s3.regs.get .rdx = nv (u32At m (stf.pos + f.sszOffset)) := by
    rw [rg3, Regs.get_set_same, x2, BitVec.add_zero, w3.1]
    exact PF.and_mask32 _ (PF.u32_lt _ _)
  have y3 : s3.regs.get .rax = nv (st1.pos - stf.pos) := by
    rw [rg3, rk_other (by decide), rg2, rk_other (by decide), rg1, rk_other (by decide)]; exact P.rax
  -- 1083: cmp rdx, rax
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 1083) i1083_l rp3 rfl rfl
    (PF.safe_nil (accessOf_binRegReg s3 3 .cmp .q .rdx .rax)) (cmpRegReg_step s3 F3.core.fr.live .rdx .rax 3)
    (fun _ _ => rfl)
  have hdd : decide (nv (u32At m (stf.pos + f.sszOffset)) = nv (st1.pos - stf.pos)) =
      decide (u32At m (stf.pos + f.sszOffset) = st1.pos - stf.pos) :=
    decide_eq_decide.mpr (nv_eq_lit (by have := PF.u32_lt m (stf.pos + f.sszOffset); omega) hread)
  have hne : Cc.ne.eval s4.flags = !decide (u32At m (stf.pos + f.sszOffset) = st1.pos - stf.pos) := by
    rw [fl4, ssz_value_level.ne_sub, x3, y3, hdd]
  have R4 := (((hr.append p1).append p2).append p3).append p4
  by_cases hfo : u32At m (stf.pos + f.sszOffset) = st1.pos - stf.pos
  · have hold : Cc.ne.eval s4.flags = false := by rw [hne, decide_eq_true hfo]; rfl
    obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_jf F4 (j := 1086) i1086_l rp4 hold
    obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_stR rs F5 (j := 1092) (len := 5) (d := 0x48) (by decide)
      i1092_l rp5
    have R6 := (R4.append p5).append p6
    have rr : ∀ g, g ≠ .rdx → s6.regs.get g = u.regs.get g := fun g hg => by
      rw [rg6, rg5, rg4, rg3, rk_other hg, rg2, rk_other hg, rg1, rk_other hg]
    have rcx6 : s5.regs.get .rcx = nv (fa m a i0) := by
      rw [rg5, rg4, rg3, rk_other (by decide), rg2, rk_other (by decide), rg1, rk_other (by decide)]; exact P.rcx
    refine go s6 _ _ f (((fsl m a).drop (i0 + 1)).filter fieldVariable)
      ⟨F6, rp6, P.hF, P.pass, hfl0, hfo, hP00, hP00, fun j hj => absurd hj (by omega), hoff, ?_, ?_, ?_, ?_, ?_, ?_⟩ R6
      (by omega)
    · rw [rr .r14 (by decide)]; exact P.r14
    · rw [rr .rbp (by decide)]; exact P.rbp
    · simp only [upd_same]; exact rcx6
    · simp [upd, P.l58]
    · simp [upd, P.l60]
    · simp [upd, P.l68]
  · have hold : Cc.ne.eval s4.flags = true := by rw [hne, decide_eq_false hfo]; rfl
    obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_jt F4 (j := 1086) (T := 2098) i1086_l (by decide)
      (by rw [offset_eq]; rfl) rp4 hold
    have hfd := PF.fields_first (m := m) (a := a) (n := nd m a) (scope := scope m a) P.pass hfl0 hfo
    have hwk : walk m a = .error Ssz.Status.FIRST_OFFSET := by rw [walk_fields P.hF, hfd]; rfl
    exact h.pf_ref F5 (R4.append p5) (by omega) i2098_l i2103_l (by rw [offset_eq]; rfl) rp5 (by decide)
      (by decide) hwk

end Setup

end Ssz.X86_64.ssz_decode_value
