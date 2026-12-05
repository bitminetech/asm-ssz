import SszProofs.ARM64.ssz_decode_value.PubGFScan
import SszProofs.ARM64.ssz_decode_value.PathF47G

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (pev aev)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState fieldVariable checkSpans varSpans decBodies decStep decFinish)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def bodyPrepEv (base sp S : BitVec 64) (ctx field offset : Nat) : List Event :=
  [aev base 6416 sp true (S + 160#64), aev base 6420 sp false (BitVec.ofNat 64 field + 16#64),
    aev base 6424 sp false (S + 168#64), bev base 6428 sp false (BitVec.ofNat 64 offset) 4,
    pev base 6432 sp, aev base 6436 sp false (BitVec.ofNat 64 field + 8#64), pev base 6440 sp,
    aev base 6444 sp false (BitVec.ofNat 64 field + 0#64), aev base 6448 sp false (BitVec.ofNat 64 ctx + 0#64),
    pev base 6452 sp, pev base 6456 sp]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Prepare the variable field's destination and save the next field pointer across the call. -/
theorem body_prep_trace (he : entry m a) (A : Adm e m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {v w : Nat} {stf s1 st : DState} {i : Nat} (hil : i < (fsl m a).length) {f : TypeField}
    (hf : (fsl m a)[i] = f) {stop : Nat}
    {u : State} {evs : List Event} (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 6416)
    (p : LS e m a v stf s1 st w u) (hv : fieldVariable f = true)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i))
    (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 stop) (hstop : stop < 2 ^ 64)
    (hle : u32At m (stf.pos + f.sszOffset) ≤ stop) :
    ∃ x, Acc e m a u evs x (bodyPrepEv e.base (T0 e).sp (S0 e.state) a.ctx (fa m a i)
        (stf.pos + f.sszOffset)) ∧ x.pc = e.base + BitVec.ofNat 64 6460 ∧
      x.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + f.memOffset) ∧
      x.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).nodeAddr f.node) ∧
      x.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (stop - u32At m (stf.pos + f.sszOffset)) ∧
      x.mem.read64 (S0 e.state + 160#64) = u.readReg64 (.gpr 9#5) ∧
      LS e m a v stf s1 st w x := by
  subst hf
  -- 6416: [sp, #160] := X9
  obtain ⟨u1, sg1, cx1, pc1, m1, r1⟩ := st_loc A core.ctx pc (by decide) i6416 (k := 160) (by omega) (by omega)
  have c1 := (Acc.start core).ext sg1 cx1 (good_loc A (c := 160) (by omega) 6416 true) (fun j _ => r1 j)
    (fun p hp => by
      rw [m1]
      apply read8_write64_out
      intro hw
      unfold Within at hp hw
      bv_omega)
  have x28' : u1.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i) := by rw [r1]; exact x28
  have l168 : u1.mem.read64 (S0 e.state + 168#64) = BitVec.ofNat 64 stf.pos := by
    rw [m1, read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega)]; exact p.l168
  -- 6420: X14 = ssz_offset
  obtain ⟨ok2, val2, g2⟩ := frec he A hk (hil.trans_eq fsl_len) (c := 16) (by omega) 6420
  rw [← ofNat_add] at ok2 val2 g2
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1.ctx pc1 (by decide) i6420 rfl (by decide) x28' ok2
  have core2 := c1.regE s2 c2 g2 r2
  have v14 : u2.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (fsl m a)[i].sszOffset := by
    rw [r2.val, val2, fsl_get hil]; rfl
  -- 6424: X11 = the start of the encoding
  obtain ⟨u3, s3, c3, r3⟩ := ld_loc A core2.ctx r2.pc (by decide) i6424 rfl (by decide) (k := 168) (by omega)
  have core3 := core2.regE s3 c3 (good_loc A (c := 168) (by omega) _ false) r3
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos := by rw [r3.val, r2.mem]; exact l168
  -- 6428: X15 = the offset word
  obtain ⟨hlo, hhi⟩ := off_in2 he p hil hv
  obtain ⟨cr, vr, gr⟩ := pe_word he A core3.ctx hlo (by have := p.pe; omega) 6428
  have ad : u3.readReg64 (.gpr 11#5) + (u3.readReg64 (.gpr 14#5) <<< 0) =
      BitVec.ofNat 64 (stf.pos + (fsl m a)[i].sszOffset) := by
    rw [r3.other 14#5 (by decide), v14, v11, BitVec.shiftLeft_zero, ofNat_add]
  obtain ⟨u4, s4, c4, r4⟩ := step_ldrw_reg (ret := ret e) core3.ctx r3.pc (by decide) i6428 rfl (by decide)
    (by rw [ad]; exact cr)
  rw [ad] at s4
  have v15 : u4.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (u32At m (stf.pos + (fsl m a)[i].sszOffset)) := by
    rw [r4.val, ad]; exact vr
  have core4 := core3.regE s4 c4 gr r4
  -- 6432: X27 = the span
  obtain ⟨u5, s5, c5, r5⟩ := step_subr (ret := ret e) core4.ctx r4.pc (by decide) i6432 rfl (by decide)
  have core5 := core4.regE s5 c5 (good_pev1 A _) r5
  have x10_4 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 stop := by
    rw [r4.other 10#5 (by decide), r3.other 10#5 (by decide), r2.other 10#5 (by decide), r1 10#5]; exact x10
  have v27 : u5.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (stop - u32At m (stf.pos + (fsl m a)[i].sszOffset)) := by
    rw [r5.val, v15, x10_4, ofNat_sub64 hle hstop]
  -- 6436, 6440: X10 = v + mem_offset
  have x28_5 : u5.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i) := by
    rw [r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide)]; exact x28'
  obtain ⟨ok6, val6, g6⟩ := frec he A hk (hil.trans_eq fsl_len) (c := 8) (by omega) 6436
  rw [← ofNat_add] at ok6 val6 g6
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := ret e) core5.ctx r5.pc (by decide) i6436 rfl (by decide) x28_5 ok6
  have core6 := core5.regE s6 c6 g6 r6
  obtain ⟨u7, s7, c7, r7⟩ := step_addr (ret := ret e) core6.ctx r6.pc (by decide) i6440 rfl (by decide)
  have core7 := core6.regE s7 c7 (good_pev1 A _) r7
  have x22_6 : u6.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v := by
    rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide),
      r2.other _ (by decide), r1 22#5]; exact p.x22
  have v10 : u7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + (fsl m a)[i].memOffset) := by
    rw [r7.val, x22_6, r6.val, val6, fsl_get hil, ofNat_add]; rfl
  -- 6444 to 6456: X24 = the field's node
  have x28_7 : u7.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i) := by
    rw [r7.other _ (by decide), r6.other _ (by decide)]; exact x28_5
  obtain ⟨ok8, val8, g8⟩ := frec he A hk (hil.trans_eq fsl_len) (c := 0) (by omega) 6444
  rw [← ofNat_add] at ok8 val8 g8
  obtain ⟨u8, s8, c8, r8⟩ := step_ld (ret := ret e) core7.ctx r7.pc (by decide) i6444 rfl (by decide) x28_7 ok8
  have core8 := core7.regE s8 c8 g8 r8
  have v11' : u8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fsl m a)[i].node := by
    rw [r8.val, val8, fsl_get hil]; rfl
  obtain ⟨ok9, val9, g9⟩ := nodes_T0 he A 6448
  obtain ⟨u9, s9, c9, r9⟩ := step_ld (ret := ret e) core8.ctx r8.pc (by decide) i6448 rfl (by decide)
    core8.x19 ok9
  have core9 := core8.regE s9 c9 g9 r9
  obtain ⟨u10, s10, c10, r10⟩ := step_movz (ret := ret e) core9.ctx r9.pc (by decide) i6452 rfl (by decide)
  have core10 := core9.regE s10 c10 (good_pev1 A _) r10
  obtain ⟨u11, s11, c11, r11⟩ := step_madd (ret := ret e) core10.ctx r10.pc (by decide) i6456 rfl (by decide)
  have core11 := core10.regE s11 c11 (good_pev1 A _) r11
  have v24 : u11.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).nodeAddr (fsl m a)[i].node) := by
    rw [r11.val, r10.other _ (by decide), r9.val, val9, r10.other _ (by decide), r9.other _ (by decide), v11', r10.val]
    unfold Ssz.Layout.Descriptor.nodeAddr
    have hb : (D m a).base = a.desc := rfl
    rw [hb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, Ssz.Layout.nodeStride]
    omega
  have k11 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 24#5 →
      j ≠ 27#5 → u11.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a10 a11 a14 a15 a16 a17 a24 a27 => by
    rw [r11.other _ a24, r10.other _ a17, r9.other _ a16, r8.other _ a11, r7.other _ a10, r6.other _ a10,
      r5.other _ a27, r4.other _ a15, r3.other _ a11, r2.other _ a14, r1 j]
  have mx : u11.mem = u1.mem := by
    rw [r11.mem, r10.mem, r9.mem, r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem]
  have hmf : ∀ q, ¬Contract.stack e q → u11.mem.read8 q = u.mem.read8 q := fun q hq => by
    rw [mx]; exact frame_out A (c := 160) (by omega) m1 q hq
  refine ⟨u11, Acc.of_eq (by simp [bodyPrepEv, sp_T0]) core11, r11.pc, ?_, v24,
    ?_, ?_, ?_⟩
  · rw [r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide)]; exact v10
  · rw [r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), r6.other _ (by decide)]; exact v27
  · rw [mx, m1, read64_write64_same]
  · have r2' : ∀ j : BitVec 5, j = 22#5 ∨ j = 25#5 → u11.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
      rcases hj with rfl | rfl <;>
        exact k11 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine LS.keep he A p r2' (fun q hq => ?_) hmf
    rw [mx, m1]
    apply read8_write64_out
    intro hw
    unfold Within at hq hw
    bv_omega

def bodyNextEv (base sp S : BitVec 64) : List Event :=
  [pev base 6500 sp, aev base 6504 sp false (S + 160#64), pev base 6508 sp]

def bodyLastEv (base sp S : BitVec 64) : List Event :=
  bodyNextEv base sp S ++ [pev base 6512 sp]

/-- Recover the next variable field after the child call, or return from the final field. -/
theorem body_post_trace (he : entry m a) (A : Adm e m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    (fend : fa m a (nd m a).length < 2 ^ 64)
    {v w i k : Nat} {stf s1 st st'' : DState} {f0 : TypeField} {rest : List TypeField}
    (hfl : (fsl m a).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (hchk : checkSpans (varSpans m stf.pos (scope m a) (f0 :: rest)) = .ok ())
    (pf : PosF (fsl m a) (f0 :: rest) i k)
    {f : TypeField} (hf : (fsl m a)[i]'pf.1 = f)
    (hpre : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take k) s1 = .ok st)
    (hR : kid m a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩
      (stopOf m stf.pos (scope m a) (f0 :: rest) k - u32At m (stf.pos + f.sszOffset)) st = .ok st'')
    {x y g : State} {evs : List Event}
    (p : LS e m a v stf s1 st w y) (cg : Core e m a g evs) (pcg' : g.pc = e.base + BitVec.ofNat 64 6500)
    (kept : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = y.readReg64 (.gpr j))
    (fr : ∀ q, Within (S0 e.state + 128#64) 64 q → g.mem.read8 q = y.mem.read8 q)
    (l160 : y.mem.read64 (S0 e.state + 160#64) = x.readReg64 (.gpr 9#5))
    (h0 : g.readReg64 (.gpr 0#5) = 0#64) (cur'' : CurAt m a g st'') (so'' : StoresIn m a st'')
    (hcont : (∃ j, PosF (fsl m a) (f0 :: rest) j (k + 1) ∧ i < j ∧
      x.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j)) ∨
      (k + 1 = (f0 :: rest).length ∧ x.readReg64 (.gpr 9#5) = 0#64)) :
    (∃ j, PosF (fsl m a) (f0 :: rest) j (k + 1) ∧ i < j ∧ ∃ z,
      Acc e m a g evs z (bodyNextEv e.base (T0 e).sp (S0 e.state)) ∧
      z.pc = e.base + BitVec.ofNat 64 6360 ∧ LS e m a v stf s1 st'' w z ∧
      z.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a j) ∧
      decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take (k + 1)) s1 = .ok st'') ∨
    (k + 1 = (f0 :: rest).length ∧ ∃ z,
      Seg e.base e.sha (ret e) g z (bodyLastEv e.base (T0 e).sp (S0 e.state)) ∧
      At288 e m a z (evs ++ bodyLastEv e.base (T0 e).sp (S0 e.state)) st'' ∧
      decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
        decFinish (slotRef m a) (.ok st'')) := by
  have hil := pf.1
  obtain ⟨f1, s1', c1', j1⟩ := step_cbnz_next (ret := ret e) cg.ctx pcg' (by decide) i6500 h0
  have core1' := (Acc.start cg).jumpE s1' c1' (good_pev1 A 6500) j1
  -- 6504: X28 = [sp, #160]
  obtain ⟨f2, s2', c2', r2'⟩ := ld_loc A core1'.ctx j1.pc (by decide) i6504 rfl (by decide) (k := 160) (by omega)
  have core2' := core1'.regE s2' c2' (good_loc A (c := 160) (by omega) _ false) r2'
  have lg : g.mem.read64 (S0 e.state + 160#64) = x.readReg64 (.gpr 9#5) := by
    rw [← l160]
    exact read64_congr fun q hq => fr _ (by unfold Within; bv_omega)
  have v28 : f2.readReg64 (.gpr 28#5) = x.readReg64 (.gpr 9#5) := by
    rw [r2'.val, j1.mem]; exact lg
  have m2 : f2.mem = g.mem := by rw [r2'.mem, j1.mem]
  have p3 : LS e m a v stf s1 st'' w g :=
    LS.call p (fun j hj => by rcases hj with rfl | rfl <;> exact kept _ (by decide) (by decide)) fr cur'' so''
  have k2 : ∀ j : BitVec 5, j ≠ 28#5 → f2.readReg64 (.gpr j) = g.readReg64 (.gpr j) := fun j hj => by
    rw [r2'.other _ hj, j1.regs]
  have p4 : LS e m a v stf s1 st'' w f2 :=
    p3.kp m2 (k2 _ (by decide)) (k2 _ (by decide))
  have hbod : decBodies (kid m a) v ((varSpans m stf.pos (scope m a) (f0 :: rest)).take (k + 1)) s1 = .ok st'' := by
    rw [bod_step' hil pf hf hpre, hR]
  rcases hcont with ⟨j, pj, hj, x9j⟩ | ⟨hlast, x90⟩
  · have hjl : j < (nd m a).length := pj.1.trans_eq fsl_len
    obtain ⟨hfa0, hfa64⟩ := fa_pos64 he hk fend hjl
    have x28j : f2.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a j) := by rw [v28, x9j]
    obtain ⟨f3, s3', c3', j3⟩ := step_cbnz_taken (ret := ret e) (d := 6360) core2'.ctx r2'.pc (by decide) i6508
      (by decide)
      (by show f2.readReg64 (.gpr 28#5) ≠ 0#64; rw [x28j]; intro h; have := (ofNat_eq_iff hfa64 (by decide)).mp h; omega)
    have core3' := core2'.jumpE s3' c3' (good_pev1 A 6508) j3
    have m3 : f3.mem = f2.mem := j3.mem
    have p5 : LS e m a v stf s1 st'' w f3 := p4.kp m3 (j3.regs _) (j3.regs _)
    exact Or.inl ⟨j, pj, hj, f3, Acc.of_eq (by simp [bodyNextEv, sp_T0]) core3', j3.pc, p5,
      by rw [j3.regs]; exact x28j, hbod⟩
  · have hall : decBodies (kid m a) v (varSpans m stf.pos (scope m a) (f0 :: rest)) s1 = .ok st'' := by
      have hlen : (varSpans m stf.pos (scope m a) (f0 :: rest)).length ≤ k + 1 := by rw [vs_len]; omega
      rw [List.take_of_length_le hlen] at hbod
      exact hbod
    obtain ⟨f3, s3', c3', j3⟩ := step_cbnz_next (ret := ret e) core2'.ctx r2'.pc (by decide) i6508
      (by show f2.readReg64 (.gpr 28#5) = 0#64; rw [v28, x90])
    have core3' := core2'.jumpE s3' c3' (good_pev1 A 6508) j3
    obtain ⟨f4, s4', c4', j4⟩ := step_b (ret := ret e) (d := 7052) core3'.ctx j3.pc (by decide) i6512 (by decide)
    have core4' := core3'.jumpE s4' c4' (good_pev1 A 6512) j4
    have acc : Acc e m a g evs f4 (bodyLastEv e.base (T0 e).sp (S0 e.state)) :=
      Acc.of_eq (by simp [bodyLastEv, bodyNextEv, sp_T0]) core4'
    exact Or.inr ⟨hlast, f4, acc.seg,
      ⟨acc.core, j4.pc, cur''.mem_eq (by rw [j4.mem, j3.mem, m2])⟩,
      step_bodies_ok p.hF p.pass hfl hfirst hchk hall⟩


end

end Ssz.ARM64.ssz_decode_value.Pub
