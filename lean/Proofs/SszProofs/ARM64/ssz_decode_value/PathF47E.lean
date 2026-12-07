import SszProofs.ARM64.ssz_decode_value.PathF47D

/-!
Group (f), label 49: the part of an iteration before `DE_CHILD`.

- `core_st`: a store of a register to the frame word `[sp, #k]`, `160 ≤ k`, from `Core`.
- `LS.keep`: `LS` over a stretch that keeps X22, X25, the frame bytes from `S0 + 168` and every byte
  off the stack.
- `body_prep`: 6416 to 6460: `[sp, #160] := X9`, X27 = the span, X10 = `v + mem_offset`,
  X24 = the field's node.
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

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem core_st (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs) {o k : Nat} {rt : Reg}
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 rt (.Offset .sp (BitVec.ofNat 64 k)))) (h1 : 160 ≤ k) (hk : k + 8 ≤ 192) :
    ∃ w, Core e m a w (evs ++ [aev e.base o (T0 e).sp true (S0 e.state + BitVec.ofNat 64 k)]) ∧
      w.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      w.mem = u.mem.write64 (S0 e.state + BitVec.ofNat 64 k) (u.readReg64 rt) ∧
      (∀ j, w.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  obtain ⟨w, sg, cw, pcw, mw, rw'⟩ := st_loc A core.ctx pc ho code (by omega) hk
  refine ⟨w, core.ext sg cw (good_loc A (c := k) hk o true) (fun j _ => rw' j) (fun q hq => ?_), pcw, mw, rw'⟩
  rw [mw]
  apply read8_write64_out
  intro hw
  unfold Within at hq hw
  bv_omega

theorem loc_in' {c : Nat} (h1 : 168 ≤ c) (h2 : c + 8 ≤ 192) (k : Nat) (hk : k < 8) :
    Within (S0 e.state + 168#64) 24 (S0 e.state + BitVec.ofNat 64 c + BitVec.ofNat 64 k) := by
  unfold Within; bv_omega

theorem LS.keep (he : entry m a) (A : Adm e m a) {v w : Nat} {stf s1 st : DState} {u x : State}
    (p : LS e m a v stf s1 st w u)
    (r : ∀ j : BitVec 5, j = 22#5 ∨ j = 25#5 → x.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (fr : ∀ q, Within (S0 e.state + 168#64) 24 q → x.mem.read8 q = u.mem.read8 q)
    (hm : ∀ q, ¬Contract.stack e q → x.mem.read8 q = u.mem.read8 q) : LS e m a v stf s1 st w x := by
  have l : ∀ c, 168 ≤ c → c + 8 ≤ 192 →
      x.mem.read64 (S0 e.state + BitVec.ofNat 64 c) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 c) :=
    fun c h1 h2 => read64_congr fun k hk => fr _ (loc_in' h1 h2 k hk)
  exact ⟨p.hF, p.pass, p.pos, p.pe, by rw [r _ (Or.inl rfl)]; exact p.x22, by rw [r _ (Or.inr rfl)]; exact p.x25,
    by rw [l 184 (by omega) (by omega)]; exact p.l184, by rw [l 168 (by omega) (by omega)]; exact p.l168,
    by rw [l 176 (by omega) (by omega)]; exact p.l176, cur_frame he A hm p.so p.cur, p.so⟩

/-- 6416 to 6460. -/
theorem body_prep_frame (he : entry m a) (A : Adm e m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {v w : Nat} {stf s1 st : DState} {i : Nat} (hil : i < (fsl m a).length) {f : TypeField}
    (hf : (fsl m a)[i] = f) {stop : Nat}
    {u : State} {evs : List Event} (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 6416)
    (p : LS e m a v stf s1 st w u) (hv : fieldVariable f = true)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i))
    (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 stop) (hstop : stop < 2 ^ 64)
    (hle : u32At m (stf.pos + f.sszOffset) ≤ stop) :
    ∃ x evs', Core e m a x evs' ∧ x.pc = e.base + BitVec.ofNat 64 6460 ∧ evs'.length = evs.length + 11 ∧
      x.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + f.memOffset) ∧
      x.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).nodeAddr f.node) ∧
      x.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (stop - u32At m (stf.pos + f.sszOffset)) ∧
      x.mem.read64 (S0 e.state + 160#64) = u.readReg64 (.gpr 9#5) ∧
      LS e m a v stf s1 st w x ∧
      (∀ q, ¬Contract.stack e q → x.mem.read8 q = u.mem.read8 q) := by
  subst hf
  -- 6416: [sp, #160] := X9
  obtain ⟨u1, c1, pc1, m1, r1⟩ := core_st A core pc (by decide) i6416 (k := 160) (by omega) (by omega)
  have x28' : u1.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i) := by rw [r1]; exact x28
  have l168 : u1.mem.read64 (S0 e.state + 168#64) = BitVec.ofNat 64 stf.pos := by
    rw [m1, read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega)]; exact p.l168
  -- 6420: X14 = ssz_offset
  obtain ⟨ok2, val2, g2⟩ := frec he A hk (hil.trans_eq fsl_len) (c := 16) (by omega) 6420
  rw [← ofNat_add] at ok2 val2 g2
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1.ctx pc1 (by decide) i6420 rfl (by decide) x28' ok2
  have core2 := c1.reg s2 c2 g2 r2
  have v14 : u2.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (fsl m a)[i].sszOffset := by
    rw [r2.val, val2, fsl_get hil]; rfl
  -- 6424: X11 = the start of the encoding
  obtain ⟨u3, s3, c3, r3⟩ := ld_loc A core2.ctx r2.pc (by decide) i6424 rfl (by decide) (k := 168) (by omega)
  have core3 := core2.reg s3 c3 (good_loc A (c := 168) (by omega) _ false) r3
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
  have core4 := core3.reg s4 c4 gr r4
  -- 6432: X27 = the span
  obtain ⟨u5, s5, c5, r5⟩ := step_subr (ret := ret e) core4.ctx r4.pc (by decide) i6432 rfl (by decide)
  have core5 := core4.reg s5 c5 (good_pev1 A _) r5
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
  have core6 := core5.reg s6 c6 g6 r6
  obtain ⟨u7, s7, c7, r7⟩ := step_addr (ret := ret e) core6.ctx r6.pc (by decide) i6440 rfl (by decide)
  have core7 := core6.reg s7 c7 (good_pev1 A _) r7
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
  have core8 := core7.reg s8 c8 g8 r8
  have v11' : u8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fsl m a)[i].node := by
    rw [r8.val, val8, fsl_get hil]; rfl
  obtain ⟨ok9, val9, g9⟩ := nodes_T0 he A 6448
  obtain ⟨u9, s9, c9, r9⟩ := step_ld (ret := ret e) core8.ctx r8.pc (by decide) i6448 rfl (by decide)
    core8.x19 ok9
  have core9 := core8.reg s9 c9 g9 r9
  obtain ⟨u10, s10, c10, r10⟩ := step_movz (ret := ret e) core9.ctx r9.pc (by decide) i6452 rfl (by decide)
  have core10 := core9.reg s10 c10 (good_pev1 A _) r10
  obtain ⟨u11, s11, c11, r11⟩ := step_madd (ret := ret e) core10.ctx r10.pc (by decide) i6456 rfl (by decide)
  have core11 := core10.reg s11 c11 (good_pev1 A _) r11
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
  refine ⟨u11, _, core11, r11.pc, by simp only [List.length_append, List.length_cons, List.length_nil] <;> omega, ?_, v24,
    ?_, ?_, ?_, hmf⟩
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

theorem body_prep (he : entry m a) (A : Adm e m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {v w : Nat} {stf s1 st : DState} {i : Nat} (hil : i < (fsl m a).length) {f : TypeField}
    (hf : (fsl m a)[i] = f) {stop : Nat}
    {u : State} {evs : List Event} (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 6416)
    (p : LS e m a v stf s1 st w u) (hv : fieldVariable f = true)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i))
    (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 stop) (hstop : stop < 2 ^ 64)
    (hle : u32At m (stf.pos + f.sszOffset) ≤ stop) :
    ∃ x evs', Core e m a x evs' ∧ x.pc = e.base + BitVec.ofNat 64 6460 ∧ evs'.length = evs.length + 11 ∧
      x.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + f.memOffset) ∧
      x.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).nodeAddr f.node) ∧
      x.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (stop - u32At m (stf.pos + f.sszOffset)) ∧
      x.mem.read64 (S0 e.state + 160#64) = u.readReg64 (.gpr 9#5) ∧
      LS e m a v stf s1 st w x := by
  obtain ⟨y, L, body, ypc, len, x10y, x24y, x27y, l160, py, _⟩ :=
    body_prep_frame he A hk hil hf core pc p hv x28 x10 hstop hle
  exact ⟨y, L, body, ypc, len, x10y, x24y, x27y, l160, py⟩

end

end Ssz.ARM64.ssz_decode_value
