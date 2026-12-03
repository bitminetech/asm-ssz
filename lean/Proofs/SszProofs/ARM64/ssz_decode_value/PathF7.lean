import SszProofs.ARM64.ssz_decode_value.PathF6

/-!
Group (f), pass 1, a fixed field: `fix_setup`, 2360 to 2480 (the loop and flag tests, the
field's slot at `S0 + 96`: `v + mem_offset`, `v`, `SSZ_FORM_PLACE`, the node's `ssz_size`;
X0 = ctx, X1 = the field's node, X2 = the slot, X3 = cursor).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem sep_loc (c d : Nat) (hc : c + 8 ≤ 192) (hd : d + 8 ≤ 192) (h : c + 8 ≤ d ∨ d + 8 ≤ c) :
    Sep8 (S0 e.state + BitVec.ofNat 64 c) (S0 e.state + BitVec.ofNat 64 d) := by
  unfold Sep8; constructor <;> bv_omega

/-- 2360 to 2480 for a fixed field `k`. -/
theorem fix_setup (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 2360) (p : PS e m a v stf k st u) (hkl : k < (fsl m a).length)
    (hfv : fieldVariable (fsl m a)[k] = false) :
    ∃ w evs', Core e m a w (evs ++ evs') ∧ evs'.length = 21 ∧ w.pc = e.base + BitVec.ofNat 64 2484 ∧
      w.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx ∧
      w.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr (fsl m a)[k].node) ∧
      w.readReg64 (.gpr 2#5) = S0 e.state + 96#64 ∧ w.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor ∧
      w.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 (v + (fsl m a)[k].memOffset) ∧
      w.mem.read64 (S0 e.state + 96#64 + 8#64) = BitVec.ofNat 64 v ∧
      w.mem.read64 (S0 e.state + 96#64 + 16#64) = BitVec.ofNat 64 Ssz.Layout.formPlace ∧
      w.mem.read64 (S0 e.state + 96#64 + 24#64) = BitVec.ofNat 64 (nodeRec (D m a) (fsl m a)[k].node).sszSize ∧
      PS e m a v stf k st w := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  obtain ⟨w0, cw, pcw, mw, kw⟩ := head41 he A fend core pc p hkl2
  rw [if_neg (by rw [hfv]; decide)] at pcw
  have hj := (ffacts he hk hkl).1
  have x28 : w0.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a k) := by rw [kw _ (by decide)]; exact p.x28
  -- 2420: mem_offset
  obtain ⟨ok1, val1, g1⟩ := frec he A hk hkl2 (c := 8) (by omega) 2420
  rw [← ofNat_add] at ok1 val1 g1
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) cw.ctx pcw (by decide) i2420 rfl (by decide) x28 ok1
  -- 2424: v + mem_offset
  obtain ⟨u2, s2, c2, r2⟩ := step_addr (ret := ret e) c1 r1.pc (by decide) i2424 rfl (by decide)
  have v10 : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + (fsl m a)[k].memOffset) := by
    rw [r2.val, r1.other _ (by decide), kw _ (by decide), p.x22, r1.val, val1, ofNat_add, fsl_get]; rfl
  -- 2428: the field's node
  obtain ⟨ok3, val3, g3⟩ := frec he A hk hkl2 (c := 0) (by omega) 2428
  rw [← ofNat_add] at ok3 val3 g3
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret e) c2 r2.pc (by decide) i2428 rfl (by decide)
    (by rw [r2.other _ (by decide), r1.other _ (by decide)]; exact x28) ok3
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fsl m a)[k].node := by
    rw [r3.val, val3, Nat.add_zero, fsl_get]; rfl
  -- 2432: ctx.nodes
  obtain ⟨ok4, val4, g4⟩ := nodes_T0 he A 2432
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret e) c3 r3.pc (by decide) i2432 rfl (by decide)
    (by rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), kw _ (by decide)]; exact core.x19) ok4
  obtain ⟨u5, s5, c5, r5⟩ := step_movz (ret := ret e) c4 r4.pc (by decide) i2436 rfl (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_madd (ret := ret e) c5 r5.pc (by decide) i2440 rfl (by decide)
  have v24 : u6.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).nodeAddr (fsl m a)[k].node) := by
    rw [r6.val, r5.other _ (by decide), r4.val, val4, r5.other _ (by decide), r4.other _ (by decide), v11, r5.val]
    unfold Ssz.Layout.Descriptor.nodeAddr
    have hb : (D m a).base = a.desc := rfl
    rw [hb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, Ssz.Layout.nodeStride]
    omega
  -- 2444: the node's ssz_size
  obtain ⟨ok7, val7, g7⟩ := node_rec he A hj 2444
  obtain ⟨u7, s7, c7, r7⟩ := step_ld (ret := ret e) c6 r6.pc (by decide) i2444 rfl (by decide) v24 ok7
  -- 2448 .. 2464: the slot
  obtain ⟨u8, s8, c8, pc8, m8, g8⟩ := st_loc A c7 r7.pc (by decide) i2448 (k := 96) (by omega) (by omega)
  obtain ⟨u9, s9, c9, pc9, m9, g9⟩ := st_loc A c8 pc8 (by decide) i2452 (k := 104) (by omega) (by omega)
  obtain ⟨u10, s10, c10, r10⟩ := step_movz (ret := ret e) c9 pc9 (by decide) i2456 rfl (by decide)
  obtain ⟨u11, s11, c11, pc11, m11, g11⟩ := st_loc A c10 r10.pc (by decide) i2460 (k := 112) (by omega) (by omega)
  obtain ⟨u12, s12, c12, pc12, m12, g12⟩ := st_loc A c11 pc11 (by decide) i2464 (k := 120) (by omega) (by omega)
  -- 2468 .. 2480: the arguments
  obtain ⟨u13, s13, c13, r13⟩ := step_mov (ret := ret e) c12 pc12 (by decide) i2468 rfl (by decide)
  obtain ⟨u14, s14, c14, r14⟩ := step_mov (ret := ret e) c13 r13.pc (by decide) i2472 rfl (by decide)
  obtain ⟨u15, s15, c15, r15⟩ := step_addi (ret := ret e) c14 r14.pc (by decide) i2476 rfl (by decide)
  obtain ⟨u16, s16, c16, r16⟩ := step_mov (ret := ret e) c15 r15.pc (by decide) i2480 rfl (by decide)
  -- registers
  have k7 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 24#5 → j ≠ 27#5 →
      u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 a3 a4 a5 a6 => by
    rw [r7.other _ a6, r6.other _ a5, r5.other _ a4, r4.other _ a3, r3.other _ a2, r2.other _ a1, r1.other _ a1,
      kw _ a1]
  have k12 : ∀ j : BitVec 5, j ≠ 17#5 → u12.readReg64 (.gpr j) = u7.readReg64 (.gpr j) := fun j h => by
    rw [g12, g11, r10.other _ h, g9, g8]
  have k16 : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 →
      u16.readReg64 (.gpr j) = u12.readReg64 (.gpr j) := fun j a0 a1 a2 a3 => by
    rw [r16.other _ a3, r15.other _ a2, r14.other _ a1, r13.other _ a0]
  have kall : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 25#5 ∨ j = 28#5 →
      u16.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [k16 j (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
      k12 j (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact k7 j (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  -- memory
  have m7 : u7.mem = u.mem := by rw [r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem, mw]
  have m16 : u16.mem = (((u.mem.write64 (S0 e.state + BitVec.ofNat 64 96) (BitVec.ofNat 64 (v + (fsl m a)[k].memOffset))).write64
      (S0 e.state + BitVec.ofNat 64 104) (BitVec.ofNat 64 v)).write64 (S0 e.state + BitVec.ofNat 64 112)
        (BitVec.ofNat 64 Ssz.Layout.formPlace)).write64 (S0 e.state + BitVec.ofNat 64 120)
          (BitVec.ofNat 64 (nodeRec (D m a) (fsl m a)[k].node).sszSize) := by
    have e10 : u7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + (fsl m a)[k].memOffset) := by
      rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
        r3.other _ (by decide)]; exact v10
    have e22 : u8.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v := by
      rw [g8, k7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact p.x22
    have e17 : u10.readReg64 (.gpr 17#5) = BitVec.ofNat 64 Ssz.Layout.formPlace := by rw [r10.val]; rfl
    have e27 : u11.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (nodeRec (D m a) (fsl m a)[k].node).sszSize := by
      rw [g11, r10.other _ (by decide), g9, g8, r7.val, val7]
    rw [r16.mem, r15.mem, r14.mem, r13.mem, m12, e27, m11, e17, r10.mem, m9, e22, m8, e10, m7]
  have mo : ∀ q, ¬Within (S0 e.state + 96#64) 32 q → u16.mem.read8 q = u.mem.read8 q := fun q hq => by
    have n : ∀ c, 96 ≤ c → c + 8 ≤ 128 → ¬Within (S0 e.state + BitVec.ofNat 64 c) 8 q := fun c h1 h2 hw =>
      hq (by unfold Within at hw ⊢; bv_omega)
    rw [m16, read8_write64_out _ _ _ _ (n 120 (by omega) (by omega)), read8_write64_out _ _ _ _ (n 112 (by omega) (by omega)),
      read8_write64_out _ _ _ _ (n 104 (by omega) (by omega)), read8_write64_out _ _ _ _ (n 96 (by omega) (by omega))]
  have g := (g1.append ((good_pev1 A 2424).append (g3.append (g4.append ((good_pev1 A 2436).append
    ((good_pev1 A 2440).append g7)))))).append
    ((good_loc A (c := 96) (by omega) 2448 true).append ((good_loc A (c := 104) (by omega) 2452 true).append
    ((good_pev1 A 2456).append ((good_loc A (c := 112) (by omega) 2460 true).append
    ((good_loc A (c := 120) (by omega) 2464 true).append ((good_pev1 A 2468).append ((good_pev1 A 2472).append
    ((good_pev1 A 2476).append (good_pev1 A 2480)))))))))
  have core16 := cw.ext ((s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))).trans
    (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans s16))))))))) c16 g
    (fun j hj => by
      rw [kall j (by rcases hj with rfl | rfl | rfl <;> simp), kw j (by rcases hj with rfl | rfl | rfl <;> decide)])
    (fun q hq => by rw [mo q (by unfold Within at hq ⊢; bv_omega), mw])
  refine ⟨u16, _, core16, by simp, r16.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r16.other _ (by decide), r15.other _ (by decide), r14.other _ (by decide), r13.val, k12 _ (by decide),
      k7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact core.x19
  · rw [r16.other _ (by decide), r15.other _ (by decide), r14.val, r13.other _ (by decide), k12 _ (by decide),
      r7.other _ (by decide)]; exact v24
  · rw [r16.other _ (by decide), r15.val, readReg64_sp, spS c14]; rfl
  · rw [r16.val, r15.other _ (by decide), r14.other _ (by decide), r13.other _ (by decide), k12 _ (by decide),
      k7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact core.x21
  · rw [m16, read64_write64_sep _ _ _ _ (sep_loc 120 96 (by omega) (by omega) (by omega)),
      read64_write64_sep _ _ _ _ (sep_loc 112 96 (by omega) (by omega) (by omega)),
      read64_write64_sep _ _ _ _ (sep_loc 104 96 (by omega) (by omega) (by omega)), read64_write64_same]
  · rw [show S0 e.state + 96#64 + 8#64 = S0 e.state + BitVec.ofNat 64 104 by bv_omega, m16,
      read64_write64_sep _ _ _ _ (sep_loc 120 104 (by omega) (by omega) (by omega)),
      read64_write64_sep _ _ _ _ (sep_loc 112 104 (by omega) (by omega) (by omega)), read64_write64_same]
  · rw [show S0 e.state + 96#64 + 16#64 = S0 e.state + BitVec.ofNat 64 112 by bv_omega, m16,
      read64_write64_sep _ _ _ _ (sep_loc 120 112 (by omega) (by omega) (by omega)), read64_write64_same]
  · rw [show S0 e.state + 96#64 + 24#64 = S0 e.state + BitVec.ofNat 64 120 by bv_omega, m16, read64_write64_same]
  · exact PSx.keep he A p (fun j hj => kall j (by rcases hj with rfl | rfl | rfl <;> simp))
      (fun q hq => by rw [mo q (by unfold Within at hq ⊢; bv_omega)])
      (fun q hq => by rw [mo q (fun hw => hq (fr_stack A (c := 96) (by omega) (by omega)
        hw))])

end

end Ssz.ARM64.ssz_decode_value
