import SszProofs.ARM64.ssz_encode_value.Loop65

/-!
Label 70 of `ssz_encode_value` (792 to 884): X26 variable-size elements, element node
X25, nested values from X27.

- `var_head`: 792 to 804: X28 = `cursor.out` (the table start), `cursor.out` += 4 × X26,
  X24 = 0, then label 71 (808).
- `var_test`: 808 and 812: X24 ≥ X26 goes to label 90 (888), else 816.
- `var_iter`: 816 to 884: in write mode the offset `cursor.out - X28` as 4 bytes at
  X28 + 4 × X24; then `SER_CHILD x25, x27, x27, NESTED` (the BL at 868 is the oracle
  `call`); X27 += the nested value's size header, X24 += 1, back to 808.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut subFlags flags_c)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem cs_iff (a b : BitVec 64) : ConditionHolds .CS (subFlags a b) = decide (b.toNat ≤ a.toNat) := by
  simp only [ConditionHolds, flags_c]

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem var_head {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 792)
    (f10 : F 10 = false) (f24 : F 24 = false) (f28 : F 28 = false) {K X A : BitVec 64}
    (h21 : t.readReg64 (.gpr 21#5) = K) (cs : CurS s W K X) (hA : t.mem.read64 (K + 0#64) = A) :
    ∃ u, Seg base sha ret t u [aev base 792 s.sp false (K + 0#64), pev base 796 s.sp,
        aev base 800 s.sp true (K + 0#64), pev base 804 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 808 ∧
      u.mem = t.mem.write64 (K + 0#64) (A + (t.readReg64 (.gpr 26#5) <<< 2)) ∧
      u.readReg64 (.gpr 28#5) = A ∧ u.readReg64 (.gpr 24#5) = 0#64 ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → j ≠ 28#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have cur := cs.cur c
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret) c pc (by decide) i792 f28 (by decide) (by rw [h21]; exact cur.1)
  rw [h21] at s1 r1
  rw [hA] at r1
  obtain ⟨u2, s2, c2, r2⟩ := step_addl (ret := ret) c1 r1.pc (by decide) i796 (by decide) f10 (by decide)
  have e21 : u2.readReg64 (.gpr 21#5) = K := by rw [r2.other _ (by decide), r1.other _ (by decide), h21]
  obtain ⟨u3, s3, c3, pc3, m3, g3, _⟩ := step_str (ret := ret) c2 r2.pc (by decide) i800
    (by rw [e21, r2.mem, r1.mem]; exact cur.2.1) (by rw [e21]; exact cur.2.2.1)
  rw [e21] at s3 m3
  obtain ⟨u4, s4, c4, r4⟩ := step_movz (ret := ret) c3 pc3 (by decide) i804 f24 (by decide)
  refine ⟨u4, s1.trans (s2.trans (s3.trans s4)), c4, r4.pc, ?_, ?_, ?_, ?_⟩
  · rw [r4.mem, m3, r2.mem, r1.mem, r2.val, r1.val, r1.other _ (by decide)]
  · rw [r4.other _ (by decide), g3, r2.other _ (by decide), r1.val]
  · rw [r4.val]; rfl
  · intro j a b d
    rw [r4.other _ b, g3, r2.other _ a, r1.other _ d]

theorem var_test {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 808) :
    ∃ u, Seg base sha ret t u [pev base 808 s.sp, pev base 812 s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if (t.readReg64 (.gpr 26#5)).toNat ≤ (t.readReg64 (.gpr 24#5)).toNat then 888 else 816) t u := by
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret) c pc (by decide) i808
  by_cases h : (t.readReg64 (.gpr 26#5)).toNat ≤ (t.readReg64 (.gpr 24#5)).toNat
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (d := 888) (ret := ret) c1 f1.pc (by decide) i812 (by decide)
      (by rw [f1.pstate, cs_iff]; simp [h])
    exact ⟨u2, s1.trans s2, c2, ⟨by rw [j2.pc, if_pos h], by rw [j2.mem, f1.mem], fun j => by rw [j2.regs, f1.regs]⟩⟩
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret) c1 f1.pc (by decide) i812
      (by rw [f1.pstate, cs_iff]; simp [h])
    exact ⟨u2, s1.trans s2, c2, ⟨by rw [j2.pc, if_neg h], by rw [j2.mem, f1.mem], fun j => by rw [j2.regs, f1.regs]⟩⟩

/-- The events of 816 to 832. -/
def offTr (base S X K T k wr : BitVec 64) : List Event :=
  [aev base 816 S false (X + 16#64), pev base 820 S] ++
    (if wr = 0#64 then [] else [aev base 824 S false (K + 0#64), pev base 828 S, bev base 832 S true (T + (k <<< 2)) 4])

/-- 816 to 832: in write mode, the offset of element X24 in the table at X28. -/
theorem var_off {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 816)
    (f11 : F 11 = false) (f12 : F 12 = false) {K X wr C : BitVec 64}
    (h21 : t.readReg64 (.gpr 21#5) = K) (h19 : t.readReg64 (.gpr 19#5) = X) (cs : CurS s W K X)
    (hwr : s.mem.read64 (X + 16#64) = wr) (hC : t.mem.read64 (K + 0#64) = C)
    (dst : wr ≠ 0#64 →
      (∀ i, i < 4 → s.mem.canWrite (t.readReg64 (.gpr 28#5) + (t.readReg64 (.gpr 24#5) <<< 2) + BitVec.ofNat 64 i) 1 = true) ∧
      ∀ p, Within (t.readReg64 (.gpr 28#5) + (t.readReg64 (.gpr 24#5) <<< 2)) 4 p → W p) :
    ∃ u, Seg base sha ret t u (offTr base s.sp X K (t.readReg64 (.gpr 28#5)) (t.readReg64 (.gpr 24#5)) wr) ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 836 ∧
      u.mem = (if wr = 0#64 then t.mem else t.mem.write32 (t.readReg64 (.gpr 28#5) + (t.readReg64 (.gpr 24#5) <<< 2))
        ((C - t.readReg64 (.gpr 28#5)).truncate 32)) ∧
      (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have cur := cs.cur c
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret) c pc (by decide) i816 f11 (by decide) h19 cs.okX
  rw [hwr] at r1
  by_cases hw : wr = 0#64
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbz_taken (d := 836) (ret := ret) c1 r1.pc (by decide) i820 (by decide)
      (by rw [r1.val, hw])
    refine ⟨u2, ?_, c2, j2.pc, by rw [if_pos hw, j2.mem, r1.mem], fun j a _ => by rw [j2.regs, r1.other _ a]⟩
    have h := s1.trans s2
    simpa only [offTr, if_pos hw, List.append_nil, List.cons_append, List.nil_append] using h
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbz_next (ret := ret) c1 r1.pc (by decide) i820 (by rw [r1.val]; exact hw)
    have e21 : u2.readReg64 (.gpr 21#5) = K := by rw [j2.regs, r1.other _ (by decide), h21]
    obtain ⟨u3, s3, c3, r3⟩ := step_ldr (ret := ret) c2 j2.pc (by decide) i824 f12 (by decide)
      (by rw [e21, j2.mem, r1.mem]; exact cur.1)
    rw [e21] at s3 r3
    rw [j2.mem, r1.mem, hC] at r3
    obtain ⟨u4, s4, c4, r4⟩ := step_subr (ret := ret) c3 r3.pc (by decide) i828 f12 (by decide)
    have e28 : u4.readReg64 (.gpr 28#5) = t.readReg64 (.gpr 28#5) := by
      rw [r4.other _ (by decide), r3.other _ (by decide), j2.regs, r1.other _ (by decide)]
    have e24 : u4.readReg64 (.gpr 24#5) = t.readReg64 (.gpr 24#5) := by
      rw [r4.other _ (by decide), r3.other _ (by decide), j2.regs, r1.other _ (by decide)]
    obtain ⟨dw, dW⟩ := dst hw
    obtain ⟨u5, s5, c5, pc5, m5, g5, _⟩ := step_str_w_reg (ret := ret) c4 r4.pc (by decide) i832
      (by rw [e28, e24, r4.mem, r3.mem, j2.mem, r1.mem]
          exact caller_write_of_bytes _ _ _ fun i hi => by rw [(c.keep _).2]; exact dw i hi)
      (by rw [e28, e24]; exact dW)
    rw [e28, e24] at s5 m5
    refine ⟨u5, ?_, c5, pc5, ?_, fun j a b => ?_⟩
    · have h := s1.trans (s2.trans (s3.trans (s4.trans s5)))
      simpa only [offTr, if_neg hw, List.cons_append, List.nil_append] using h
    · rw [if_neg hw, m5, r4.mem, r3.mem, j2.mem, r1.mem, r4.val, r3.val, r3.other _ (by decide), j2.regs,
        r1.other _ (by decide)]
    · rw [g5, r4.other _ b, r3.other _ b, j2.regs, r1.other _ a]

/-- The facts of one element of label 71. -/
structure VarStep (base : BitVec 64) (s t t' : State) (P : BitVec 64) : Prop where
  pc : t'.pc = base + BitVec.ofNat 64 808
  x24 : t'.readReg64 (.gpr 24#5) = t.readReg64 (.gpr 24#5) + 1#64
  x27 : t'.readReg64 (.gpr 27#5) = P + s.mem.read64 (P + 0#64)
  kept : ∀ j, KeptR j → j ≠ 24#5 → j ≠ 27#5 → t'.readReg64 (.gpr j) = t.readReg64 (.gpr j)

/-- 836 to 884: one nested element after its offset. -/
theorem var_call {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 836)
    (sw : SlotW s W) (f0 : F 0 = false) (f1 : F 1 = false) (f2 : F 2 = false) (f3 : F 3 = false)
    (f10 : F 10 = false) (f17 : F 17 = false) (f24 : F 24 = false) (f27 : F 27 = false)
    {P E : BitVec 64} (h27 : t.readReg64 (.gpr 27#5) = P) (h25 : t.readReg64 (.gpr 25#5) = E)
    (okS : RdOk s W (P + 0#64)) {Q : State → State → List Event → Prop}
    (call : ∀ u, Ctx base sha s F W u → AtSer base 836 s.sp t u P P E 1#64 →
      ∃ f evs, Seg base sha ret u f (mkEvent sha (.bl bl868) u :: evs) ∧ Ctx base sha s F W f ∧
        CallRes base 868 u f ∧ Q u f evs) :
    ∃ u f evs t', Seg base sha ret t t' (serTr base 836 s.sp ++ (mkEvent sha (.bl bl868) u :: evs) ++
        [aev base 872 s.sp false (P + 0#64), pev base 876 s.sp, pev base 880 s.sp, pev base 884 s.sp]) ∧
      Ctx base sha s F W t' ∧ Q u f evs ∧ AtSer base 836 s.sp t u P P E 1#64 ∧ t'.mem = f.mem ∧
      VarStep base s t t' P := by
  obtain ⟨u, s1, c1, at1⟩ := ser_args (ret := ret) serCode836 c pc sw f0 f1 f2 f3 f17 (by decide) (by decide)
    (by decide)
  rw [h27, h25] at at1
  obtain ⟨f, evs, s2, c2, cr, q⟩ := call u c1 at1
  have k : ∀ j, KeptR j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j hj => by
    rw [cr.kept j hj, at1.other j]
    all_goals (intro h; subst h; simp [KeptR] at hj)
  obtain ⟨f1, s3, c3, r3⟩ := step_ld (ret := ret) c2 cr.pc (by decide) i872 f10 (by decide)
    (by rw [k _ (keptR_of (by decide)), h27]) okS
  obtain ⟨f2, s4, c4, r4⟩ := step_addr (ret := ret) c3 r3.pc (by decide) i876 f27 (by decide)
  obtain ⟨f3, s5, c5, r5⟩ := step_addi (ret := ret) c4 r4.pc (by decide) i880 f24 (by decide)
  obtain ⟨f4, s6, c6, j6⟩ := step_b (d := 808) (ret := ret) c5 r5.pc (by decide) i884 (by decide)
  refine ⟨u, f, evs, f4, ?_, c6, q, at1, by rw [j6.mem, r5.mem, r4.mem, r3.mem], ⟨j6.pc, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
  · rw [j6.regs, r5.val, r4.other _ (by decide), r3.other _ (by decide), k _ (keptR_of (by decide)), one12]
  · rw [j6.regs, r5.other _ (by decide), r4.val, r3.other _ (by decide), r3.val, k _ (keptR_of (by decide)), h27]
  · intro j hj a b
    rw [j6.regs, r5.other _ a, r4.other _ b, r3.other _ (by intro h; subst h; simp [KeptR] at hj), k j hj]

end Ssz.ARM64.ssz_encode_value
