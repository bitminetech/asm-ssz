import SszProofs.X86_64.ssz_decode_value.PathF13

/-! Group (f) on x86-64: the bodies of the variable fields (label 49, offsets 1190 to 1355), the
walk side and the setup of the child call.

- `PF.fields_bodies`: with the span checks passed, the verdict of label 40 is the bodies.
- `childIn_var`: the stores of a body's child are the caller's.
- `Setup.pf_f49_setup`: 1251 to 1321: the child slot `(v + mem_offset, v, place, end - start)`
  and the arguments of the `call` at 1322 (18 steps). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err step_fields fields_eq)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {m : Bytes} {a : Args}

theorem PF.fields_bodies {v : Nat} {stf st1 : DState} {f0 : TypeField} {rest : List TypeField}
    (pass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1)
    (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = st1.pos - stf.pos)
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ()) :
    decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf =
      decBodies (kid m a) v (varSpans m stf.pos (scope m a) (f0 :: rest)) st1 := by
  rw [PF.fields_spans pass hfl hfirst, hfl, hchk]

/-- A body's child stores are the caller's. -/
theorem childIn_var (he : Ssz.Contract.DecodeValue.entry m a) {v : Nat} {stf st1 : DState} {f0 : TypeField}
    {rest : List TypeField}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (pass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1)
    (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = st1.pos - stf.pos)
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ()) {k : Nat}
    (hkl : k < (varSpans m stf.pos (scope m a) (f0 :: rest)).length) {st' : DState}
    (hpre : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take k) st1 = .ok st') :
    ChildIn m a (varSpans m stf.pos (scope m a) (f0 :: rest))[k].1.node
      ⟨v + (varSpans m stf.pos (scope m a) (f0 :: rest))[k].1.memOffset, v, formPlace⟩
      ((varSpans m stf.pos (scope m a) (f0 :: rest))[k].2.2 - (varSpans m stf.pos (scope m a) (f0 :: rest))[k].2.1)
      st' := by
  intro hw r hkid p hp
  obtain ⟨fin, hfin, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a he hw
  have hwk0 : walk m a = .ok fin := by rw [walk_eq]; exact hfin
  have bs := PF.bod_succ hkl hpre
  rw [hkid] at bs
  have hwk := hwk0
  rw [walk_fields hF, PF.fields_bodies pass hfl hfirst hchk] at hwk
  cases hfld : decBodies (kid m a) v (varSpans m stf.pos (scope m a) (f0 :: rest)) st1 with
  | error c => rw [hfld] at hwk; unfold decFinish at hwk; cases hwk
  | ok final =>
    rw [hfld] at hwk
    obtain ⟨ws1, e1⟩ := PF.bodies_grows v _ st1 (k + 1) bs hfld
    have hfin' : ∃ ws, fin.writes = final.writes ++ ws := by
      unfold decFinish at hwk
      dsimp only at hwk
      by_cases hf : (slotRef m a).form = formNested
      · rw [if_pos hf] at hwk; cases hwk
        exact ⟨[((slotRef m a).p, u64Bytes (final.next - (slotRef m a).p))], by simp [DState.store]⟩
      · rw [if_neg hf] at hwk; cases hwk; exact ⟨[], by simp⟩
    obtain ⟨ws2, e2⟩ := hfin'
    right
    refine ⟨hw, fin, hwk0, ?_⟩
    obtain ⟨w, hwm, c1, c2⟩ := hp
    exact ⟨w, by rw [e2, e1, List.append_assoc]; exact List.mem_append_left _ hwm, c1, c2⟩

end


namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 16000000 in
/-- 1251 to 1321: the child slot and the arguments of the `call` at 1322 for the body of the variable
field `f` (record `i`) with the span `stop - start`. -/
theorem pf_f49_setup_observed (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {s : Cpu}
    {V : Nat → Val} {st : DState} {i v stop : Nat} {stf : DState} {f : TypeField}
    (hf : f = fieldAt m (PF.fa m a i)) (hil : i < (nd m a).length) (hj : f.node < (D m a).nodesCount)
    (hs : FSt e m a s V st) (pc : s.rip = pcOf dv e.link 1251) (r9 : s.regs.get .r9 = nv stop)
    (r14 : s.regs.get .r14 = nv v) (l48 : V 0x48 = nv (PF.fa m a i)) (l58 : V 0x58 = nv stf.pos)
    (hoff : pos m a ≤ stf.pos + f.sszOffset ∧ stf.pos + f.sszOffset + 4 ≤ endAddr m a)
    (hss : u32At m (stf.pos + f.sszOffset) ≤ stop) (hstop : stop < 2 ^ 64)
    (top : TopCall m a f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - u32At m (stf.pos + f.sszOffset)) st)
    (hfit : v + f.memOffset < 2 ^ 64 ∧ v < 2 ^ 64 ∧ formPlace < 2 ^ 64 ∧ stop - u32At m (stf.pos + f.sszOffset) < 2 ^ 64) :
    ∃ tr s' V', DPiece e m a s s' tr 18 ∧
      CallAt e m a s' 1322 f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - u32At m (stf.pos + f.sszOffset)) st ∧
      FSt e m a s' V' st ∧ V' 0x48 = V 0x48 ∧ V' 0x50 = V 0x50 ∧ V' 0x58 = V 0x58 ∧ V' 0x60 = V 0x60 ∧
      V' 0x68 = V 0x68 ∧ (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .r9 → g ≠ .r8 → g ≠ .rsi → g ≠ .rdi →
        s'.regs.get g = s.regs.get g) ∧
      tr.map Prod.snd = [i1251, i1256, i1260, i1265, i1267, i1270, i1274, i1277, i1280,
        i1284, i1287, i1291, i1296, i1305, i1310, i1313, i1316, i1319] ∧
      accessList (observe s (tr.map Prod.snd)) =
        [⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv (PF.fa m a i) + 0x10#64, 8⟩, ⟨false, SP e + 0x58#64, 8⟩,
          ⟨false, nv (stf.pos + f.sszOffset) + 0#64, 4⟩, ⟨false, nv (PF.fa m a i) + 8#64, 8⟩, ⟨false, nv (PF.fa m a i) + 0#64, 8⟩,
          ⟨false, nv a.ctx + 0#64, 8⟩, ⟨true, SP e + 0#64, 8⟩, ⟨true, SP e + 8#64, 8⟩,
          ⟨true, SP e + 0x10#64, 8⟩, ⟨true, SP e + 0x18#64, 8⟩] := by
  have he := h.entry
  have hmo : f.memOffset = u64At m (PF.fa m a i + 8) := by rw [hf]; rfl
  have hnd : f.node = u64At m (PF.fa m a i) := by rw [hf]; rfl
  have hso : f.sszOffset = u64At m (PF.fa m a i + 16) := by rw [hf]; rfl
  have hn72 := PF.node_fit' he hj
  have hnA := PF.nodeAddr_eq he f.node
  have hnA' : 72 * f.node < 2 ^ 64 := by
    have := Nat.zero_le (ctxNodes m a.ctx); omega
  -- 1251: rcx := [SP + 0x48]
  obtain ⟨tr1, s1, p1, F1, rp1, x1, o1, fl1, mm1⟩ := h.pf_ldL hs (j := 1251) (len := 5) (d := 0x48) (by decide)
    (dst := .rcx) (by decide) i1251_l pc
  rw [l48] at x1
  -- 1256: rdx := [rcx + 0x10]
  have w2 := h.pf_recWord F1.cur hk hil 16 (by omega)
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := 1256) i1256_l rp1 rfl rfl
    (h.pf_safe_of (accessOf_load s1 4 .rdx .rcx 0x10#64)
      (fun k hk => Or.inr (by rw [x1, PF.nv_addl]; exact w2.2 k hk)))
    (movLoad_step s1 F1.core.fr.live .rdx .rcx 0x10#64 4) (rk (R := s1.regs) (by decide))
  have x2 : s2.regs.get .rdx = nv f.sszOffset := by rw [rg2, Regs.get_set_same, x1, PF.nv_addl, w2.1, hso]
  have o2 : ∀ g, g ≠ .rcx → g ≠ .rdx → s2.regs.get g = s.regs.get g := fun g h1 h2 => by
    rw [rg2, rk_other h2, o1 g h1]
  -- 1260: rdx += [SP + 0x58]
  have ha3 := h.pf_addr F2.core 0x58
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 1260) i1260_l rp2 rfl rfl
    (h.pf_safe_of (accessOf_addRMd s2 5 .rdx .rsp 0x58#64)
      (fun k hk => by rw [ha3]; exact h.pf_safeLoc F2.core 0x58 (by omega) false k hk))
    (addRMd_step s2 F2.core.fr.live .rdx .rsp 0x58#64 5) (rk (R := s2.regs) (by decide))
  have x3 : s3.regs.get .rdx = nv (stf.pos + f.sszOffset) := by
    rw [rg3, Regs.get_set_same, x2, ha3, F2.loc 0x58 (by decide), l58, ← BitVec.ofNat_add, Nat.add_comm]
  -- 1265: edx := [rdx]
  have w4 := h.pf_enc32 F3.cur hoff
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 1265) i1265_l rp3 rfl rfl
    (h.pf_safe_of (accessOf_loadD s3 2 .rdx .rdx 0x0#64)
      (fun k hk => Or.inr (by rw [x3, BitVec.add_zero]; exact w4.2 k hk)))
    (movLoadD_step s3 F3.core.fr.live .rdx .rdx 0x0#64 2) (rk (R := s3.regs) (by decide))
  have x4 : s4.regs.get .rdx = nv (u32At m (stf.pos + f.sszOffset)) := by
    rw [rg4, Regs.get_set_same, x3, BitVec.add_zero, w4.1]
    exact PF.and_mask32 _ (PF.u32_lt _ _)
  have y4 : s4.regs.get .r9 = nv stop := by
    rw [rg4, rk_other (by decide), rg3, rk_other (by decide), rg2, rk_other (by decide), o1 .r9 (by decide), r9]
  have o4 : ∀ g, g ≠ .rcx → g ≠ .rdx → s4.regs.get g = s.regs.get g := fun g h1 h2 => by
    rw [rg4, rk_other h2, rg3, rk_other h2, o2 g h1 h2]
  have x4' : s4.regs.get .rcx = nv (PF.fa m a i) := by
    rw [rg4, rk_other (by decide), rg3, rk_other (by decide), rg2, rk_other (by decide), x1]
  -- 1267: r9 -= rdx
  obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op F4 (j := 1267) i1267_l rp4 rfl rfl
    (PF.safe_nil (accessOf_binRegReg s4 3 .sub .q .r9 .rdx)) (subRR_step s4 F4.core.fr.live .r9 .rdx 3)
    (rk (R := s4.regs) (by decide))
  have x5 : s5.regs.get .r9 = nv (stop - u32At m (stf.pos + f.sszOffset)) := by
    rw [rg5, Regs.get_set_same, y4, x4]; exact PF.nv_sub hss hstop
  have x5' : s5.regs.get .rcx = nv (PF.fa m a i) := by rw [rg5, rk_other (by decide), x4']
  have o5 : ∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .r9 → s5.regs.get g = s.regs.get g := fun g h1 h2 h3 => by
    rw [rg5, rk_other h3, o4 g h1 h2]
  -- 1270: r8 := [rcx + 8]
  have w6 := h.pf_recWord F5.cur hk hil 8 (by omega)
  obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_op F5 (j := 1270) i1270_l rp5 rfl rfl
    (h.pf_safe_of (accessOf_load s5 4 .r8 .rcx 0x8#64)
      (fun k hk => Or.inr (by rw [x5', PF.nv_addl]; exact w6.2 k hk)))
    (movLoad_step s5 F5.core.fr.live .r8 .rcx 0x8#64 4) (rk (R := s5.regs) (by decide))
  have x6 : s6.regs.get .r8 = nv f.memOffset := by rw [rg6, Regs.get_set_same, x5', PF.nv_addl, w6.1, hmo]
  have o6 : ∀ g, g ≠ .r8 → s6.regs.get g = s5.regs.get g := fun g hg => by rw [rg6]; exact rk_other hg
  -- 1274: r8 += r14
  obtain ⟨tr7, s7, p7, F7, rp7, rg7, fl7, mm7⟩ := h.pf_op F6 (j := 1274) i1274_l rp6 rfl rfl
    (PF.safe_nil (accessOf_binRegReg s6 3 .add .q .r8 .r14)) (addRR_step s6 F6.core.fr.live .r8 .r14 3)
    (rk (R := s6.regs) (by decide))
  have x7 : s7.regs.get .r8 = nv (v + f.memOffset) := by
    rw [rg7, Regs.get_set_same, x6, o6 .r14 (by decide), o5 .r14 (by decide) (by decide) (by decide), r14,
      ← BitVec.ofNat_add, Nat.add_comm]
  have o7 : ∀ g, g ≠ .r8 → s7.regs.get g = s5.regs.get g := fun g hg => by rw [rg7, rk_other hg, o6 g hg]
  -- 1277: rsi := [rcx]
  have w8 := h.pf_recWord F7.cur hk hil 0 (by omega)
  rw [Nat.add_zero] at w8
  obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_op F7 (j := 1277) i1277_l rp7 rfl rfl
    (h.pf_safe_of (accessOf_load s7 3 .rsi .rcx 0x0#64)
      (fun k hk => Or.inr (by rw [o7 .rcx (by decide), x5', BitVec.add_zero]; exact w8.2 k hk)))
    (movLoad_step s7 F7.core.fr.live .rsi .rcx 0x0#64 3) (rk (R := s7.regs) (by decide))
  have x8 : s8.regs.get .rsi = nv f.node := by
    rw [rg8, Regs.get_set_same, o7 .rcx (by decide), x5', BitVec.add_zero, w8.1, hnd]
  have o8 : ∀ g, g ≠ .rsi → s8.regs.get g = s7.regs.get g := fun g hg => by rw [rg8]; exact rk_other hg
  -- 1280: rsi *= 0x48
  obtain ⟨tr9, s9, p9, F9, rp9, rg9, fl9, mm9⟩ := h.pf_op F8 (j := 1280) i1280_l rp8 rfl rfl
    (PF.safe_nil (accessOf_imulr s8 4 .rsi .rsi (some 0x48#64)))
    (imul3_step s8 F8.core.fr.live .rsi .rsi 0x48#64 4) (rk (R := s8.regs) (by decide))
  have x9 : s9.regs.get .rsi = nv (72 * f.node) := by rw [rg9, Regs.get_set_same, x8]; exact PF.mul72 _ hnA'
  have o9 : ∀ g, g ≠ .rsi → s9.regs.get g = s7.regs.get g := fun g hg => by rw [rg9, rk_other hg, o8 g hg]
  -- 1284: rsi += [rbx]
  have w10 := h.pf_rbxWord F9.core F9.cur 0 (Or.inl rfl)
  rw [Nat.add_zero] at w10
  have z10 : s9.regs.get .rbx + BitVec.ofNat 64 0 = s9.regs.get .rbx := by simp
  rw [z10] at w10
  obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_op F9 (j := 1284) i1284_l rp9 rfl rfl
    (h.pf_safe_of (accessOf_addRM s9 3 .rsi .rbx)
      (fun k hk => Or.inr (by
        have e0 : s9.regs.get .rbx + 0 = s9.regs.get .rbx := BitVec.add_zero _
        rw [e0]; exact w10.2 k hk)))
    (addRM_step s9 F9.core.fr.live .rsi .rbx 3) (rk (R := s9.regs) (by decide))
  have x10 : s10.regs.get .rsi = nv ((D m a).nodeAddr f.node) := by
    rw [rg10, Regs.get_set_same, x9, w10.1, ← BitVec.ofNat_add, hnA]
    show nv (72 * f.node + u64At m a.ctx) = _
    rw [Nat.add_comm]; rfl
  have y10 : s10.regs.get .r8 = nv (v + f.memOffset) := by rw [rg10, rk_other (by decide), o9 .r8 (by decide)]; exact x7
  have z10' : s10.regs.get .r9 = nv (stop - u32At m (stf.pos + f.sszOffset)) := by
    rw [rg10, rk_other (by decide), rg9, rk_other (by decide), rg8, rk_other (by decide), rg7, rk_other (by decide),
      rg6, rk_other (by decide)]; exact x5
  have u10 : ∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .r9 → g ≠ .r8 → g ≠ .rsi → s10.regs.get g = s.regs.get g :=
    fun g h1 h2 h3 h4 h5 => by
      rw [rg10, rk_other h5, o9 g h5, o7 g h4, o5 g h1 h2 h3]
  -- 1287 to 1305: the slot
  obtain ⟨tr11, s11, p11, F11, rp11, rg11, fl11, mm11⟩ := h.pf_stR rs F10 (j := 1287) (len := 4) (d := 0) (by decide)
    i1287_l rp10
  obtain ⟨tr12, s12, p12, F12, rp12, rg12, fl12, mm12⟩ := h.pf_stR rs F11 (j := 1291) (len := 5) (d := 8) (by decide)
    i1291_l rp11
  obtain ⟨tr13, s13, p13, F13, rp13, rg13, fl13, mm13⟩ := h.pf_stI rs F12 (j := 1296) (len := 9) (d := 0x10)
    (w := 0#64) (by decide) i1296_l rp12
  obtain ⟨tr14, s14, p14, F14, rp14, rg14, fl14, mm14⟩ := h.pf_stR rs F13 (j := 1305) (len := 5) (d := 0x18) (by decide)
    i1305_l rp13
  have c14 : ∀ g, s14.regs.get g = s10.regs.get g := fun g => by rw [rg14, rg13, rg12, rg11]
  -- 1310 to 1319: the arguments
  obtain ⟨tr15, s15, p15, F15, rp15, rg15, fl15, mm15⟩ := h.pf_op F14 (j := 1310) i1310_l rp14 rfl rfl
    (PF.safe_nil (accessOf_movReg s14 3 .rsi .rsi)) (movReg_step s14 F14.core.fr.live .rsi .rsi 3)
    (rk (R := s14.regs) (by decide))
  obtain ⟨tr16, s16, p16, F16, rp16, rg16, fl16, mm16⟩ := h.pf_op F15 (j := 1313) i1313_l rp15 rfl rfl
    (PF.safe_nil (accessOf_movReg s15 3 .rdi .rbx)) (movReg_step s15 F15.core.fr.live .rdi .rbx 3)
    (rk (R := s15.regs) (by decide))
  obtain ⟨tr17, s17, p17, F17, rp17, rg17, fl17, mm17⟩ := h.pf_op F16 (j := 1316) i1316_l rp16 rfl rfl
    (PF.safe_nil (accessOf_movReg s16 3 .rdx .rsp)) (movReg_step s16 F16.core.fr.live .rdx .rsp 3)
    (rk (R := s16.regs) (by decide))
  obtain ⟨tr18, s18, p18, F18, rp18, rg18, fl18, mm18⟩ := h.pf_op F17 (j := 1319) i1319_l rp17 rfl rfl
    (PF.safe_nil (accessOf_movReg s17 3 .rcx .r13)) (movReg_step s17 F17.core.fr.live .rcx .r13 3)
    (rk (R := s17.regs) (by decide))
  have f15 : ∀ g, s15.regs.get g = s14.regs.get g := fun g => by rw [rg15]; exact PF.set_self _ _ _
  have o16 : ∀ g, g ≠ .rdi → s16.regs.get g = s15.regs.get g := fun g hg => by rw [rg16]; exact rk_other hg
  have o17 : ∀ g, g ≠ .rdx → s17.regs.get g = s16.regs.get g := fun g hg => by rw [rg17]; exact rk_other hg
  have o18 : ∀ g, g ≠ .rcx → s18.regs.get g = s17.regs.get g := fun g hg => by rw [rg18]; exact rk_other hg
  have gdi : s18.regs.get .rdi = nv a.ctx := by
    rw [o18 _ (by decide), o17 _ (by decide), rg16, Regs.get_set_same]; exact F15.core.rbx
  have gsi : s18.regs.get .rsi = nv ((D m a).nodeAddr f.node) := by
    rw [o18 _ (by decide), o17 _ (by decide), o16 _ (by decide), f15, c14]; exact x10
  have gdx : s18.regs.get .rdx = SP e := by
    rw [o18 _ (by decide), rg17, Regs.get_set_same]; exact F16.core.fr.rsp
  have gcx : s18.regs.get .rcx = nv a.cursor := by rw [rg18, Regs.get_set_same]; exact F17.core.fr.r13
  have a0 : s10.regs.get .r8 = nv (v + f.memOffset) := y10
  have a8 : s11.regs.get .r14 = nv v := by
    rw [rg11, u10 .r14 (by decide) (by decide) (by decide) (by decide) (by decide), r14]
  have a18 : s13.regs.get .r9 = nv (stop - u32At m (stf.pos + f.sszOffset)) := by
    rw [rg13, rg12, rg11]; exact z10'
  have sl0 : s18.mem.readSize .q (SP e) = nv (v + f.memOffset) := by
    rw [show SP e = nv (rE e - 168 + 0) by rw [Nat.add_zero]; rfl, F18.loc 0 (by decide)]
    simp [upd, a0]
  have sl8 : s18.mem.readSize .q (SP e + 8) = nv v := by
    rw [show SP e + (8 : Val) = nv (rE e - 168 + 0x8) from h.sp_add 8, F18.loc 8 (by decide)]
    simp [upd, a8]
  have sl16 : s18.mem.readSize .q (SP e + 0x10) = nv formPlace := by
    rw [show SP e + (0x10 : Val) = nv (rE e - 168 + 0x10) from h.sp_add 0x10, F18.loc 0x10 (by decide)]
    simp [upd]; rfl
  have sl24 : s18.mem.readSize .q (SP e + 0x18) = nv (stop - u32At m (stf.pos + f.sszOffset)) := by
    rw [show SP e + (0x18 : Val) = nv (rE e - 168 + 0x18) from h.sp_add 0x18, F18.loc 0x18 (by decide)]
    simp [upd, a18]
  refine ⟨_, s18, _, ((((((((((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append
    p9).append p10).append p11).append p12).append p13).append p14).append p15).append p16).append p17).append p18,
    ⟨F18.core, F18.cur, rp18, top, gdi, gsi, gdx, gcx, sl0, sl8, sl16, sl24, hfit.2⟩, F18, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · intro g h1 h2 h3 h4 h5 h6
    rw [o18 _ h1, o17 _ h2, o16 _ h6, f15, c14, u10 g h1 h2 h3 h4 h5]

  ·
    have I1 := PF.mapped_piece p1 hs.core pc i1251_l
    have I2 := PF.mapped_piece p2 F1.core rp1 i1256_l
    have I3 := PF.mapped_piece p3 F2.core rp2 i1260_l
    have I4 := PF.mapped_piece p4 F3.core rp3 i1265_l
    have I5 := PF.mapped_piece p5 F4.core rp4 i1267_l
    have I6 := PF.mapped_piece p6 F5.core rp5 i1270_l
    have I7 := PF.mapped_piece p7 F6.core rp6 i1274_l
    have I8 := PF.mapped_piece p8 F7.core rp7 i1277_l
    have I9 := PF.mapped_piece p9 F8.core rp8 i1280_l
    have I10 := PF.mapped_piece p10 F9.core rp9 i1284_l
    have I11 := PF.mapped_piece p11 F10.core rp10 i1287_l
    have I12 := PF.mapped_piece p12 F11.core rp11 i1291_l
    have I13 := PF.mapped_piece p13 F12.core rp12 i1296_l
    have I14 := PF.mapped_piece p14 F13.core rp13 i1305_l
    have I15 := PF.mapped_piece p15 F14.core rp14 i1310_l
    have I16 := PF.mapped_piece p16 F15.core rp15 i1313_l
    have I17 := PF.mapped_piece p17 F16.core rp16 i1316_l
    have I18 := PF.mapped_piece p18 F17.core rp17 i1319_l
    simp only [List.map_append, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12, I13, I14, I15, I16, I17, I18,
      List.cons_append, List.nil_append]
  ·
    have I1 := PF.mapped_piece p1 hs.core pc i1251_l
    have A1 : accessList (observe s (tr1.map Prod.snd)) = [⟨false, SP e + 0x48#64, 8⟩] := by
      simp [I1, observe, accessList, accessOf_load, hs.core.fr.rsp]
    have I2 := PF.mapped_piece p2 F1.core rp1 i1256_l
    have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [⟨false, nv (PF.fa m a i) + 0x10#64, 8⟩] := by
      simp [I2, observe, accessList, accessOf_load, x1]
    have I3 := PF.mapped_piece p3 F2.core rp2 i1260_l
    have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [⟨false, SP e + 0x58#64, 8⟩] := by
      simp [I3, observe, accessList, accessOf_addRMd, F2.core.fr.rsp]
    have I4 := PF.mapped_piece p4 F3.core rp3 i1265_l
    have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [⟨false, nv (stf.pos + f.sszOffset) + 0#64, 4⟩] := by
      simp [I4, observe, accessList, accessOf_loadD, x3]
    have I5 := PF.mapped_piece p5 F4.core rp4 i1267_l
    have A5 : accessList (observe s4 (tr5.map Prod.snd)) = [] := by
      simp [I5, observe, accessList, accessOf_binRegReg]
    have I6 := PF.mapped_piece p6 F5.core rp5 i1270_l
    have A6 : accessList (observe s5 (tr6.map Prod.snd)) = [⟨false, nv (PF.fa m a i) + 8#64, 8⟩] := by
      simp [I6, observe, accessList, accessOf_load, x5']
    have I7 := PF.mapped_piece p7 F6.core rp6 i1274_l
    have A7 : accessList (observe s6 (tr7.map Prod.snd)) = [] := by
      simp [I7, observe, accessList, accessOf_binRegReg]
    have I8 := PF.mapped_piece p8 F7.core rp7 i1277_l
    have A8 : accessList (observe s7 (tr8.map Prod.snd)) = [⟨false, nv (PF.fa m a i) + 0#64, 8⟩] := by
      simp [I8, observe, accessList, accessOf_load, o7 .rcx (by decide), x5']
    have I9 := PF.mapped_piece p9 F8.core rp8 i1280_l
    have A9 : accessList (observe s8 (tr9.map Prod.snd)) = [] := by
      simp [I9, observe, accessList, accessOf_imulr]
    have I10 := PF.mapped_piece p10 F9.core rp9 i1284_l
    have A10 : accessList (observe s9 (tr10.map Prod.snd)) = [⟨false, nv a.ctx + 0#64, 8⟩] := by
      have access : accessOf i1284 s9 = _ := accessOf_addRM s9 3 .rsi .rbx
      simp [I10, observe, accessList, access, F9.core.rbx]
    have I11 := PF.mapped_piece p11 F10.core rp10 i1287_l
    have A11 : accessList (observe s10 (tr11.map Prod.snd)) = [⟨true, SP e + 0#64, 8⟩] := by
      simp [I11, observe, accessList, accessOf_store, F10.core.fr.rsp]
    have I12 := PF.mapped_piece p12 F11.core rp11 i1291_l
    have A12 : accessList (observe s11 (tr12.map Prod.snd)) = [⟨true, SP e + 8#64, 8⟩] := by
      simp [I12, observe, accessList, accessOf_store, F11.core.fr.rsp]
    have I13 := PF.mapped_piece p13 F12.core rp12 i1296_l
    have A13 : accessList (observe s12 (tr13.map Prod.snd)) = [⟨true, SP e + 0x10#64, 8⟩] := by
      simp [I13, observe, accessList, accessOf_stImm, F12.core.fr.rsp]
    have I14 := PF.mapped_piece p14 F13.core rp13 i1305_l
    have A14 : accessList (observe s13 (tr14.map Prod.snd)) = [⟨true, SP e + 0x18#64, 8⟩] := by
      simp [I14, observe, accessList, accessOf_store, F13.core.fr.rsp]
    have I15 := PF.mapped_piece p15 F14.core rp14 i1310_l
    have A15 : accessList (observe s14 (tr15.map Prod.snd)) = [] := by
      simp [I15, observe, accessList, accessOf_movReg]
    have I16 := PF.mapped_piece p16 F15.core rp15 i1313_l
    have A16 : accessList (observe s15 (tr16.map Prod.snd)) = [] := by
      simp [I16, observe, accessList, accessOf_movReg]
    have I17 := PF.mapped_piece p17 F16.core rp16 i1316_l
    have A17 : accessList (observe s16 (tr17.map Prod.snd)) = [] := by
      simp [I17, observe, accessList, accessOf_movReg]
    have I18 := PF.mapped_piece p18 F17.core rp17 i1319_l
    have A18 : accessList (observe s17 (tr18.map Prod.snd)) = [] := by
      simp [I18, observe, accessList, accessOf_movReg]
    have P2 := p1.append p2
    have O2 := piece_access_append p1 p2 A1 A2
    have P3 := P2.append p3
    have O3 := piece_access_append P2 p3 O2 A3
    have P4 := P3.append p4
    have O4 := piece_access_append P3 p4 O3 A4
    have P5 := P4.append p5
    have O5 := piece_access_append P4 p5 O4 A5
    have P6 := P5.append p6
    have O6 := piece_access_append P5 p6 O5 A6
    have P7 := P6.append p7
    have O7 := piece_access_append P6 p7 O6 A7
    have P8 := P7.append p8
    have O8 := piece_access_append P7 p8 O7 A8
    have P9 := P8.append p9
    have O9 := piece_access_append P8 p9 O8 A9
    have P10 := P9.append p10
    have O10 := piece_access_append P9 p10 O9 A10
    have P11 := P10.append p11
    have O11 := piece_access_append P10 p11 O10 A11
    have P12 := P11.append p12
    have O12 := piece_access_append P11 p12 O11 A12
    have P13 := P12.append p13
    have O13 := piece_access_append P12 p13 O12 A13
    have P14 := P13.append p14
    have O14 := piece_access_append P13 p14 O13 A14
    have P15 := P14.append p15
    have O15 := piece_access_append P14 p15 O14 A15
    have P16 := P15.append p16
    have O16 := piece_access_append P15 p16 O15 A16
    have P17 := P16.append p17
    have O17 := piece_access_append P16 p17 O16 A17
    have O18 := piece_access_append P17 p18 O17 A18
    simpa only [List.append_nil, List.nil_append, List.cons_append] using O18

theorem pf_f49_setup (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {s : Cpu}
    {V : Nat → Val} {st : DState} {i v stop : Nat} {stf : DState} {f : TypeField}
    (hf : f = fieldAt m (PF.fa m a i)) (hil : i < (nd m a).length) (hj : f.node < (D m a).nodesCount)
    (hs : FSt e m a s V st) (pc : s.rip = pcOf dv e.link 1251) (r9 : s.regs.get .r9 = nv stop)
    (r14 : s.regs.get .r14 = nv v) (l48 : V 0x48 = nv (PF.fa m a i)) (l58 : V 0x58 = nv stf.pos)
    (hoff : pos m a ≤ stf.pos + f.sszOffset ∧ stf.pos + f.sszOffset + 4 ≤ endAddr m a)
    (hss : u32At m (stf.pos + f.sszOffset) ≤ stop) (hstop : stop < 2 ^ 64)
    (top : TopCall m a f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - u32At m (stf.pos + f.sszOffset)) st)
    (hfit : v + f.memOffset < 2 ^ 64 ∧ v < 2 ^ 64 ∧ formPlace < 2 ^ 64 ∧ stop - u32At m (stf.pos + f.sszOffset) < 2 ^ 64) :
    ∃ tr s' V', DPiece e m a s s' tr 18 ∧
      CallAt e m a s' 1322 f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - u32At m (stf.pos + f.sszOffset)) st ∧
      FSt e m a s' V' st ∧ V' 0x48 = V 0x48 ∧ V' 0x50 = V 0x50 ∧ V' 0x58 = V 0x58 ∧ V' 0x60 = V 0x60 ∧
      V' 0x68 = V 0x68 ∧ (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .r9 → g ≠ .r8 → g ≠ .rsi → g ≠ .rdi →
        s'.regs.get g = s.regs.get g) := by
  obtain ⟨tr, u, W, P, C, F, A, B, D, E, G, R, _, _⟩ :=
    h.pf_f49_setup_observed rs hk hf hil hj hs pc r9 r14 l48 l58 hoff hss hstop top hfit
  exact ⟨tr, u, W, P, C, F, A, B, D, E, G, R⟩

end Setup

end Ssz.X86_64.ssz_decode_value
