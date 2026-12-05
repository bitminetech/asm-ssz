import SszProofs.ARM64.ssz_encode_value.Copies
import SszProofs.ARM64.ssz_encode_value.Delim

/-!
The `BitList` path of `ssz_encode_value` (label 32, 280 to 396, then label 90 at 888):
- 280 to 288: X2 = (X26 + 7) >> 3, X1 = X27; `COPY_OUT` at 292;
- `bits_tail`: 332 to 396: the delimiter. X11 = `ctx.write`, X9 = `cursor.out`,
  X10 = X26 & 7. When X10 is 0, `cursor.out` moves one more byte and, in write mode,
  that byte is 1 (348 to 368). Else, in write mode, bit X10 of the last byte is set
  (372 to 396).

`CurS`: the cursor and `ctx.write` facts at the start of the stretch.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags Keep)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The cursor at `K` and `ctx.write` at `X + 16`, with their permissions at the start of the stretch. -/
structure CurS (s : State) (W : BitVec 64 → Prop) (K X : BitVec 64) : Prop where
  rd : ∀ i, i < 8 → s.mem.canRead (K + 0#64 + BitVec.ofNat 64 i) 1 = true
  wr : ∀ i, i < 8 → s.mem.canWrite (K + 0#64 + BitVec.ofNat 64 i) 1 = true
  inW : ∀ p, Within (K + 0#64) 8 p → W p
  okX : RdOk s W (X + 16#64)
  apart : ∀ k, k < 8 → ¬Within (K + 0#64) 8 (X + 16#64 + BitVec.ofNat 64 k)

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem CurS.cur {t : State} {K X : BitVec 64} (c : Ctx base sha s F W t) (h : CurS s W K X) :
    CurOk t.mem W K X :=
  ⟨caller_read_of_bytes _ _ _ fun i hi => (c.keep _).1 (h.rd i hi),
   caller_write_of_bytes _ _ _ fun i hi => by rw [(c.keep _).2]; exact h.wr i hi, h.inW, rd_perm c h.okX,
   h.apart⟩

/-- -1 as the `ldurb` and `sturb` offset. -/
abbrev mone : BitVec 64 := 0xffffffffffffffff#64

/-- The events of 332 to 396: `Ctx` at `X`, cursor `K` holding `A`, `ctx.write` = `wr`, X10 = `r`. -/
def bitsTr (base S K X A wr r : BitVec 64) : List Event :=
  [aev base 3972 S false (X + 16#64), aev base 3976 S false (K + 0#64), pev base 3980 S, pev base 3984 S] ++
    if r = 0#64 then
      [pev base 3988 S, aev base 3992 S true (K + 0#64), pev base 3996 S] ++
        (if wr = 0#64 then [] else [pev base 4000 S, bev base 4004 S true (A + 0#64) 1, pev base 4008 S])
    else
      [pev base 4012 S] ++
        (if wr = 0#64 then [] else [bev base 4016 S false (A + mone) 1, pev base 4020 S, pev base 4024 S,
          pev base 4028 S, bev base 4032 S true (A + mone) 1, pev base 4036 S])

theorem one_byte : ((((((1#16 : BitVec 16).zeroExtend 64 <<< 0 : BitVec 64)).truncate 32).zeroExtend 64 :
    BitVec 64).truncate 8) = 1#8 := by decide

theorem ands7_lt (x : BitVec 64) : (x &&& 7#64).toNat < 8 := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- 332 to 396: the delimiter, then label 90. -/
theorem bits_tail {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3972)
    (f9 : F 9 = false) (f10 : F 10 = false) (f11 : F 11 = false) (f12 : F 12 = false) (f13 : F 13 = false)
    {K X A wr cnt : BitVec 64} (h21 : t.readReg64 (.gpr 21#5) = K) (h19 : t.readReg64 (.gpr 19#5) = X)
    (h26 : t.readReg64 (.gpr 26#5) = cnt) (cs : CurS s W K X) (hwr : s.mem.read64 (X + 16#64) = wr)
    (hA : t.mem.read64 (K + 0#64) = A)
    (d0 : wr ≠ 0#64 → cnt &&& 7#64 = 0#64 →
      s.mem.canWrite (A + 0#64) 1 = true ∧ W (A + 0#64) ∧ ¬Within (K + 0#64) 8 (A + 0#64))
    (d1 : wr ≠ 0#64 → cnt &&& 7#64 ≠ 0#64 →
      s.mem.canRead (A + mone) 1 = true ∧ s.mem.canWrite (A + mone) 1 = true ∧ W (A + mone) ∧
        ¬Within (K + 0#64) 8 (A + mone)) :
    ∃ u, Seg base sha ret t u (bitsTr base s.sp K X A wr (cnt &&& 7#64)) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 4560 ∧
      u.mem.read64 (K + 0#64) = (if cnt &&& 7#64 = 0#64 then A + 1#64 else A) ∧
      (wr ≠ 0#64 → cnt &&& 7#64 = 0#64 → u.mem.read8 (A + 0#64) = 1#8) ∧
      (wr ≠ 0#64 → cnt &&& 7#64 ≠ 0#64 →
        u.mem.read8 (A + mone) = t.mem.read8 (A + mone) ||| 1#8 <<< (cnt &&& 7#64).toNat) ∧
      (∀ p, ¬Within (K + 0#64) 8 p →
        (wr ≠ 0#64 → p ≠ (if cnt &&& 7#64 = 0#64 then A + 0#64 else A + mone)) → u.mem.read8 p = t.mem.read8 p) ∧
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have cur := cs.cur c
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret) c pc (by decide) i3972 f11 (by decide) h19 cs.okX
  rw [hwr] at r1
  obtain ⟨u2, s2, c2, r2⟩ := step_ldr (ret := ret) c1 r1.pc (by decide) i3976 f9 (by decide)
    (by rw [r1.other _ (by decide), h21, r1.mem]; exact cur.1)
  rw [r1.other _ (by decide), h21, r1.mem, hA] at r2
  rw [r1.other _ (by decide), h21] at s2
  obtain ⟨u3, pc3, s3, c3, mem3, v3, o3, z3⟩ : ∃ u3, u3.pc = base + BitVec.ofNat 64 3984 ∧
      Seg base sha ret u2 u3 [pev base 3980 s.sp] ∧ Ctx base sha s F W u3 ∧ u3.mem = u2.mem ∧
      u3.readReg64 (.gpr 10#5) = cnt &&& 7#64 ∧
      (∀ j, j ≠ 10#5 → u3.readReg64 (.gpr j) = u2.readReg64 (.gpr j)) ∧
      u3.pstate.z = ((cnt &&& 7#64) == 0#64) := by
    obtain ⟨u3, s3, c3, pc3, m3, v3, o3, z3⟩ := step_ands (ret := ret) c2 r2.pc (by decide) i3980 f10 (by decide)
    have e26 : u2.readReg64 (.gpr 26#5) = cnt := by rw [r2.other _ (by decide), r1.other _ (by decide), h26]
    rw [e26] at v3 z3
    exact ⟨u3, pc3, s3, c3, m3, v3, o3, z3⟩
  have e11 : u3.readReg64 (.gpr 11#5) = wr := by rw [o3 _ (by decide), r2.other _ (by decide), r1.val]
  have e9 : u3.readReg64 (.gpr 9#5) = A := by rw [o3 _ (by decide), r2.val]
  have e21 : u3.readReg64 (.gpr 21#5) = K := by
    rw [o3 _ (by decide), r2.other _ (by decide), r1.other _ (by decide), h21]
  have m3 : u3.mem = t.mem := by rw [mem3, r2.mem, r1.mem]
  have g3 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → u3.readReg64 (.gpr j) = t.readReg64 (.gpr j) :=
    fun j a b d => by rw [o3 _ b, r2.other _ a, r1.other _ d]
  have pre := s1.trans (s2.trans s3)
  by_cases hr : cnt &&& 7#64 = 0#64
  · -- 344 falls through: a new byte 1
    obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := ret) c3 pc3 (by decide) i3984
      (by simp only [ConditionHolds, z3, hr]; rfl)
    obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := ret) c4 j4.pc (by decide) i3988 f12 (by decide)
    have e21' : u5.readReg64 (.gpr 21#5) = K := by rw [r5.other _ (by decide), j4.regs, e21]
    obtain ⟨u6, s6, c6, pc6, mem6, g6, p6⟩ := step_str (ret := ret) c5 r5.pc (by decide) i3992
      (by rw [e21', r5.mem, j4.mem, m3]; exact cur.2.1) (by rw [e21']; exact cur.2.2.1)
    have v12 : u5.readReg64 (.gpr 12#5) = A + 1#64 := by rw [r5.val, j4.regs, e9]; rfl
    rw [e21', v12, r5.mem, j4.mem, m3] at mem6
    rw [e21'] at s6
    have g6' : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 →
        u6.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j a b d e => by
      rw [g6, r5.other _ e, j4.regs, g3 j a b d]
    have e11' : u6.readReg64 (.gpr 11#5) = wr := by rw [g6, r5.other _ (by decide), j4.regs, e11]
    by_cases hw : wr = 0#64
    · obtain ⟨u7, s7, c7, j7⟩ := step_cbz_taken (d := 4560) (ret := ret) c6 pc6 (by decide) i3996 (by decide)
        (by rw [e11', hw])
      refine ⟨u7, ?_, c7, j7.pc, ?_, fun h => absurd hw h, fun h => absurd hw h, ?_, ?_⟩
      · have h := pre.trans (s4.trans (s5.trans (s6.trans s7)))
        simpa only [bitsTr, if_pos hr, if_pos hw, List.append_nil, List.cons_append, List.nil_append,
          List.append_assoc] using h
      · rw [j7.mem, mem6, read64_write64_same, if_pos hr]
      · intro p hp _
        rw [j7.mem, mem6, read8_write64_out _ _ _ _ hp]
      · intro j a b d e f
        rw [j7.regs, g6' j a b d e]
    · obtain ⟨u7, s7, c7, j7⟩ := step_cbz_next (ret := ret) c6 pc6 (by decide) i3996 (by rw [e11']; exact hw)
      obtain ⟨u8, s8, c8, r8⟩ := step_movz32 (ret := ret) c7 j7.pc (by decide) i4000 f12 (by decide)
      obtain ⟨w0, inW0, out0⟩ := d0 hw hr
      have e9' : u8.readReg64 (.gpr 9#5) = A := by
        rw [r8.other _ (by decide), j7.regs, g6, r5.other _ (by decide), j4.regs, e9]
      obtain ⟨u9, s9, c9, pc9, mem9, g9, p9⟩ := step_strb_off (ret := ret) c8 r8.pc (by decide) i4004
        (by rw [e9', r8.mem, j7.mem]; rw [← (c6.keep _).2] at w0; exact w0) (by rw [e9']; exact inW0)
      rw [e9', r8.val, one_byte, r8.mem, j7.mem, mem6] at mem9
      rw [e9'] at s9
      obtain ⟨u10, s10, c10, j10⟩ := step_b (d := 4560) (ret := ret) c9 pc9 (by decide) i4008 (by decide)
      refine ⟨u10, ?_, c10, j10.pc, ?_, fun _ _ => ?_, fun _ h => absurd hr h, ?_, ?_⟩
      · have h := pre.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10))))))
        simpa only [bitsTr, if_pos hr, if_neg hw, List.cons_append, List.nil_append, List.append_assoc] using h
      · rw [j10.mem, mem9, if_pos hr]
        rw [read64_congr (m := t.mem.write64 (K + 0#64) (A + 1#64)) (fun k hk => by
          rw [read8_write8, if_neg (fun e => out0 (by rw [← e]; exact within_offset _ _ _ hk (by omega)))])]
        exact read64_write64_same _ _ _
      · rw [j10.mem, mem9, read8_write8, if_pos rfl]
      · intro p hp hne
        have hne' := hne hw
        rw [if_pos hr] at hne'
        rw [j10.mem, mem9, read8_write8, if_neg hne', read8_write64_out _ _ _ _ hp]
      · intro j a b d e f
        rw [j10.regs, g9, r8.other _ e, j7.regs, g6' j a b d e]
  · -- 344 to 372: set bit r of the last byte
    obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (d := 4012) (ret := ret) c3 pc3 (by decide) i3984 (by decide)
      (by simp only [ConditionHolds, z3]; simp [hr])
    have e11' : u4.readReg64 (.gpr 11#5) = wr := by rw [j4.regs, e11]
    by_cases hw : wr = 0#64
    · obtain ⟨u5, s5, c5, j5⟩ := step_cbz_taken (d := 4560) (ret := ret) c4 j4.pc (by decide) i4012 (by decide)
        (by rw [e11', hw])
      refine ⟨u5, ?_, c5, j5.pc, ?_, fun h => absurd hw h, fun h => absurd hw h, ?_, ?_⟩
      · have h := pre.trans (s4.trans s5)
        simpa only [bitsTr, if_neg hr, if_pos hw, List.append_nil, List.cons_append, List.nil_append,
          List.append_assoc] using h
      · rw [j5.mem, j4.mem, m3, hA, if_neg hr]
      · intro p _ _
        rw [j5.mem, j4.mem, m3]
      · intro j a b d e f
        rw [j5.regs, j4.regs, g3 j a b d]
    · obtain ⟨u5, s5, c5, j5⟩ := step_cbz_next (ret := ret) c4 j4.pc (by decide) i4012 (by rw [e11']; exact hw)
      obtain ⟨r1', w1', inW1, out1⟩ := d1 hw hr
      have e9' : u5.readReg64 (.gpr 9#5) = A := by rw [j5.regs, j4.regs, e9]
      have m5 : u5.mem = t.mem := by rw [j5.mem, j4.mem, m3]
      obtain ⟨u6, s6, c6, r6⟩ := step_ldurb (ret := ret) c5 j5.pc (by decide) i4016 f12 (by decide)
        (by rw [e9']; exact (c5.keep _).1 r1')
      rw [e9', m5] at r6
      rw [e9'] at s6
      obtain ⟨u7, s7, c7, r7⟩ := step_movz32 (ret := ret) c6 r6.pc (by decide) i4020 f13 (by decide)
      obtain ⟨u8, s8, c8, r8⟩ := step_lslv32 (ret := ret) c7 r7.pc (by decide) i4024 f13 (by decide)
      obtain ⟨u9, s9, c9, r9⟩ := step_orr32 (ret := ret) c8 r8.pc (by decide) i4028 f12 (by decide)
      have e9'' : u9.readReg64 (.gpr 9#5) = A := by
        rw [r9.other _ (by decide), r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), e9']
      obtain ⟨u10, s10, c10, pc10, mem10, g10, p10⟩ := step_sturb (ret := ret) c9 r9.pc (by decide) i4032
        (by rw [e9'', r9.mem, r8.mem, r7.mem, r6.mem]; rw [← (c5.keep _).2] at w1'; exact w1')
        (by rw [e9'']; exact inW1)
      rw [e9''] at s10 mem10
      have x10 : u8.readReg64 (.gpr 10#5) = cnt &&& 7#64 := by
        rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), j5.regs, j4.regs, v3]
      have byte : (u9.readReg64 (.gpr 12#5)).truncate 8 =
          delimByte u8.pstate (t.mem.read8 (A + mone)) (cnt &&& 7#64) := by
        rw [r9.val]
        have e12 : u8.readReg64 (.gpr 12#5) = (t.mem.read8 (A + mone)).zeroExtend 64 := by
          rw [r8.other _ (by decide), r7.other _ (by decide), r6.val]
        have e13 : u8.readReg64 (.gpr 13#5) = lsl32 one32 (cnt &&& 7#64) := by
          rw [r8.val, ← x10, r8.other _ (by decide)]
          have : u7.readReg64 (.gpr 13#5) = one32 := r7.val
          simp only [lsl32, rw32, ← this]
          rfl
        simp only [delimByte, orr32, rw32, ← e12, ← e13]
        rfl
      rw [byte, delimByte_eq _ _ _ (ands7_lt cnt), r9.mem, r8.mem, r7.mem, r6.mem, m5] at mem10
      obtain ⟨u11, s11, c11, j11⟩ := step_b (d := 4560) (ret := ret) c10 pc10 (by decide) i4036 (by decide)
      refine ⟨u11, ?_, c11, j11.pc, ?_, fun _ h => absurd h hr, fun _ _ => ?_, ?_, ?_⟩
      · have h := pre.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans s11)))))))
        simpa only [bitsTr, if_neg hr, if_neg hw, List.cons_append, List.nil_append, List.append_assoc] using h
      · rw [j11.mem, mem10, if_neg hr]
        refine (read64_congr (m := t.mem) fun k hk => ?_).trans hA
        rw [read8_write8, if_neg (fun e => out1 (by rw [← e]; exact within_offset _ _ _ hk (by omega)))]
      · rw [j11.mem, mem10, read8_write8, if_pos rfl]
      · intro p _ hne
        have hne' := hne hw
        rw [if_neg hr] at hne'
        rw [j11.mem, mem10, read8_write8, if_neg hne']
      · intro j a b d e f
        rw [j11.regs, g10, r9.other _ e, r8.other _ f, r7.other _ f, r6.other _ e, j5.regs, j4.regs, g3 j a b d]

theorem seven12 : ((7#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 7#64 := by decide

theorem mone_last (O : BitVec 64) (j : Nat) :
    O + BitVec.ofNat 64 (j + 1) + mone = O + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show (BitVec.ofNat 64 1 + mone : BitVec 64) = 0#64 by decide, BitVec.add_zero]

theorem nb_pos (cnt : BitVec 64) (hfit : cnt.toNat + 7 < 2 ^ 64) (hr : cnt &&& 7#64 ≠ 0#64) :
    1 ≤ ((cnt + 7#64) >>> 3).toNat := by
  have c1 : 1 ≤ cnt.toNat := by
    rcases Nat.eq_zero_or_pos cnt.toNat with h0 | h0
    · exfalso; apply hr
      have : cnt = 0#64 := BitVec.eq_of_toNat_eq (by simp [h0])
      subst this; exact BitVec.zero_and
    · exact h0
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 7 < 2 ^ 64 by decide), Nat.mod_eq_of_lt hfit]
  omega

theorem ofNat_inj_add (O : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    O + BitVec.ofNat 64 a ≠ O + BitVec.ofNat 64 b := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  have := O.isLt
  omega

theorem ne_last (O nb cnt : BitVec 64) (hpos : cnt &&& 7#64 ≠ 0#64 → 1 ≤ nb.toNat) (j : Nat) (hj : j < nb.toNat)
    (hl : cnt &&& 7#64 ≠ 0#64 → j + 1 ≠ nb.toNat) :
    O + BitVec.ofNat 64 j ≠ (if cnt &&& 7#64 = 0#64 then O + nb + 0#64 else O + nb + mone) := by
  have hlt := nb.isLt
  by_cases hr : cnt &&& 7#64 = 0#64
  · rw [if_pos hr, BitVec.add_zero]
    have := ofNat_inj_add O (a := j) (b := nb.toNat) (by omega) hlt (by omega)
    simpa using this
  · rw [if_neg hr]
    have h1 := hpos hr
    have e := mone_last O (nb.toNat - 1)
    rw [show nb.toNat - 1 + 1 = nb.toNat by omega, show BitVec.ofNat 64 nb.toNat = nb by simp] at e
    rw [e]
    exact ofNat_inj_add O (by omega) (by omega) (by have := hl hr; omega)

/-- 280 to 396: a `BitList` of X26 bits at X27, then label 90. -/
theorem bitlist_out {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3920)
    (f1 : F 1 = false) (f2 : F 2 = false) (f9 : F 9 = false) (f10 : F 10 = false) (f11 : F 11 = false)
    (f12 : F 12 = false) (f13 : F 13 = false) {K X O wr : BitVec 64}
    (h21 : t.readReg64 (.gpr 21#5) = K) (h19 : t.readReg64 (.gpr 19#5) = X) (cs : CurS s W K X)
    (hwr : s.mem.read64 (X + 16#64) = wr) (hO : t.mem.read64 (K + 0#64) = O)
    (hfit : (t.readReg64 (.gpr 26#5)).toNat + 7 < 2 ^ 64)
    (src_ok : SrcOk s W K O wr (t.readReg64 (.gpr 27#5)) ((t.readReg64 (.gpr 26#5) + 7#64) >>> 3).toNat)
    (d0 : wr ≠ 0#64 → t.readReg64 (.gpr 26#5) &&& 7#64 = 0#64 →
      s.mem.canWrite (O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3 + 0#64) 1 = true ∧
        W (O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3 + 0#64) ∧
        ¬Within (K + 0#64) 8 (O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3 + 0#64))
    (d1 : wr ≠ 0#64 → t.readReg64 (.gpr 26#5) &&& 7#64 ≠ 0#64 →
      s.mem.canRead (O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3 + mone) 1 = true ∧
        s.mem.canWrite (O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3 + mone) 1 = true ∧
        W (O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3 + mone) ∧
        ¬Within (K + 0#64) 8 (O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3 + mone)) :
    ∃ u, Seg base sha ret t u ([pev base 3920 s.sp, pev base 3924 s.sp, pev base 3928 s.sp] ++
        copyTr base 3932 s.sp K X (t.readReg64 (.gpr 27#5)) O ((t.readReg64 (.gpr 26#5) + 7#64) >>> 3).toNat wr ++
        bitsTr base s.sp K X (O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3) wr (t.readReg64 (.gpr 26#5) &&& 7#64)) ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 4560 ∧
      u.mem.read64 (K + 0#64) = (if t.readReg64 (.gpr 26#5) &&& 7#64 = 0#64
        then O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3 + 1#64 else O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3) ∧
      (wr ≠ 0#64 → ∀ j, j < ((t.readReg64 (.gpr 26#5) + 7#64) >>> 3).toNat →
        (t.readReg64 (.gpr 26#5) &&& 7#64 ≠ 0#64 → j + 1 ≠ ((t.readReg64 (.gpr 26#5) + 7#64) >>> 3).toNat) →
        u.mem.read8 (O + BitVec.ofNat 64 j) = t.mem.read8 (t.readReg64 (.gpr 27#5) + BitVec.ofNat 64 j)) ∧
      (wr ≠ 0#64 → t.readReg64 (.gpr 26#5) &&& 7#64 = 0#64 →
        u.mem.read8 (O + (t.readReg64 (.gpr 26#5) + 7#64) >>> 3 + 0#64) = 1#8) ∧
      (wr ≠ 0#64 → t.readReg64 (.gpr 26#5) &&& 7#64 ≠ 0#64 → ∀ j,
        j + 1 = ((t.readReg64 (.gpr 26#5) + 7#64) >>> 3).toNat →
        u.mem.read8 (O + BitVec.ofNat 64 j) = t.mem.read8 (t.readReg64 (.gpr 27#5) + BitVec.ofNat 64 j) |||
          1#8 <<< (t.readReg64 (.gpr 26#5) &&& 7#64).toNat) ∧
      (∀ p, ¬Within (K + 0#64) 8 p →
        (wr ≠ 0#64 → ∀ j, j < ((t.readReg64 (.gpr 26#5) + 7#64) >>> 3).toNat + 1 → p ≠ O + BitVec.ofNat 64 j) →
        u.mem.read8 p = t.mem.read8 p) ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  generalize hcnt : t.readReg64 (.gpr 26#5) = cnt at *
  generalize hsrc : t.readReg64 (.gpr 27#5) = src at *
  generalize hnb : (cnt + 7#64) >>> 3 = nb at *
  obtain ⟨u1, s1, c1, r1⟩ := step_addi (ret := ret) c pc (by decide) i3920 f2 (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_lsr (ret := ret) c1 r1.pc (by decide) i3924 (by decide) f2 (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 r2.pc (by decide) i3928 f1 (by decide)
  have g : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → u3.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j a b => by
    rw [r3.other _ a, r2.other _ b, r1.other _ b]
  have n2 : u3.readReg64 (.gpr 2#5) = nb := by
    rw [r3.other _ (by decide), r2.val, r1.val, hcnt, seven12, hnb]
  have n1 : u3.readReg64 (.gpr 1#5) = src := by rw [r3.val, r2.other _ (by decide), r1.other _ (by decide), hsrc]
  have m3 : u3.mem = t.mem := by rw [r3.mem, r2.mem, r1.mem]
  obtain ⟨u4, s4, c4, pc4, post, g4⟩ := copy_at (ret := ret) (t0 := t) copyCode292 f1 f2 f9 f10 f11 f12 c3 r3.pc m3
    (by rw [g _ (by decide) (by decide), h21]) (by rw [g _ (by decide) (by decide), h19]) n2 n1 hO
    (by rw [rd_val c cs.okX]; exact hwr) (cs.cur c) src_ok
  obtain ⟨p1, p2, p3⟩ := post
  have g4' : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 →
      u4.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j a b d e f h => by rw [g4 j a b d e f h, g j a b]
  obtain ⟨u5, s5, c5, pc5, k5, w0, w1, oth, g5⟩ := bits_tail (ret := ret) c4 pc4 f9 f10 f11 f12 f13
    (by rw [g4' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h21])
    (by rw [g4' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h19])
    (by rw [g4' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcnt]) cs hwr p1 d0 d1
  have hpos : cnt &&& 7#64 ≠ 0#64 → 1 ≤ nb.toNat := fun hr => by rw [← hnb]; exact nb_pos cnt hfit hr
  have ne_last := ne_last O nb cnt hpos
  refine ⟨u5, ?_, c5, pc5, k5, fun hw j hj hl => ?_, w0, fun hw hr j hj => ?_, fun p hp hne => ?_, fun j a b d e f h k => ?_⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans s5)))
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
  · rw [oth _ (by intro hk; exact (src_ok hw).1 j hj |>.2.2.2.2 hk) (fun _ e => ne_last j hj hl e), p2 hw j hj]
  · have hj' : j < nb.toNat := by omega
    have e := w1 hw hr
    have addr : O + nb + mone = O + BitVec.ofNat 64 j := by
      rw [show nb = BitVec.ofNat 64 (j + 1) by rw [hj]; simp]
      exact mone_last O j
    rw [addr] at e
    rw [e, p2 hw j hj']
  · rw [oth p hp (fun hw => ?_), p3 p hp (fun hw j hj => hne hw j (by omega))]
    have hlt := nb.isLt
    by_cases hr : cnt &&& 7#64 = 0#64
    · rw [if_pos hr]
      have := hne hw nb.toNat (by omega)
      rw [BitVec.add_zero]
      simpa using this
    · rw [if_neg hr]
      intro e
      apply hne hw (nb.toNat - 1) (by omega)
      rw [e]
      have hpos := hpos hr
      have := mone_last O (nb.toNat - 1)
      rw [show nb.toNat - 1 + 1 = nb.toNat by omega, show BitVec.ofNat 64 nb.toNat = nb by simp] at this
      exact this
  · rw [g5 j d e f h k, g4' j a b d e f h]

end Ssz.ARM64.ssz_encode_value
