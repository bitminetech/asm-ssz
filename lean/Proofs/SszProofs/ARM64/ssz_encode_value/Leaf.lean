import SszProofs.ARM64.ssz_encode_value.Disp

/-!
Further straight parts of `ssz_encode_value`:
- `at96`: the vector test at 96 (label 20 at 156, else the bytes at 104);
- `bytes_out`: 104 to 152 and the jump to label 90 (888): `COPY_OUT` of X10 bytes from X22;
- `label20`: 156 to 180 and the jump to label 60 (664): X25 = the element node, X26 = `length`, X27 = p;
- `label30`: 184 to 200: X27 = b + `PartRef.offset`, X26 = `PartRef.count`, then the container
  test (204 and 208 to label 40, else label 31 at 212);
- `bytelist_out`: 212 to 268 for a `ByteList` (else label 32 at 272).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem four : ((4#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 4#64 := by decide
theorem six : ((6#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 6#64 := by decide

theorem at96 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3736) :
    ∃ u, Seg base sha ret t u [pev base 3736 s.sp, pev base 3740 s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if t.readReg64 (.gpr 24#5) = 7#64 then 3796 else 3744) t u := by
  have h := test_eq (o := 3736) (d := 3796) (ret := ret) c pc (by decide) (by decide) i3736 i3740 (by decide)
  rwa [seven] at h

/-- The bytes as they are: `COPY_OUT` of X10 bytes from X22, then label 90. -/
theorem bytes_out {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3744)
    (f1 : F 1 = false) (f2 : F 2 = false) (f9 : F 9 = false) (f10 : F 10 = false) (f11 : F 11 = false)
    (f12 : F 12 = false) {K X O wr : BitVec 64}
    (h21 : t.readReg64 (.gpr 21#5) = K) (h19 : t.readReg64 (.gpr 19#5) = X)
    (hO : t.mem.read64 (K + 0#64) = O) (hwr : t.mem.read64 (X + 16#64) = wr)
    (rK : t.mem.canRead (K + 0#64) 8 = true) (wK : t.mem.canWrite (K + 0#64) 8 = true)
    (WK : ∀ p, Within (K + 0#64) 8 p → W p) (rX : t.mem.canRead (X + 16#64) 8 = true)
    (XK : ∀ k, k < 8 → ¬Within (K + 0#64) 8 (X + 16#64 + BitVec.ofNat 64 k))
    (bytes : wr ≠ 0#64 → ∀ j, j < (t.readReg64 (.gpr 10#5)).toNat →
      s.mem.canRead (t.readReg64 (.gpr 22#5) + BitVec.ofNat 64 j) 1 = true ∧
      s.mem.canWrite (O + BitVec.ofNat 64 j) 1 = true ∧ W (O + BitVec.ofNat 64 j) ∧
      ¬Within (K + 0#64) 8 (t.readReg64 (.gpr 22#5) + BitVec.ofNat 64 j) ∧ ¬Within (K + 0#64) 8 (O + BitVec.ofNat 64 j))
    (apart : wr ≠ 0#64 → ∀ j j', j < (t.readReg64 (.gpr 10#5)).toNat → j' < (t.readReg64 (.gpr 10#5)).toNat →
      t.readReg64 (.gpr 22#5) + BitVec.ofNat 64 j ≠ O + BitVec.ofNat 64 j') :
    ∃ u, Seg base sha ret t u ([pev base 3744 s.sp, pev base 3748 s.sp] ++
        copyTr base 3752 s.sp K X (t.readReg64 (.gpr 22#5)) O (t.readReg64 (.gpr 10#5)).toNat wr ++
        [pev base 3792 s.sp]) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 4560 ∧ u.mem.read64 (K + 0#64) = O + t.readReg64 (.gpr 10#5) ∧
      (wr ≠ 0#64 → ∀ j, j < (t.readReg64 (.gpr 10#5)).toNat →
        u.mem.read8 (O + BitVec.ofNat 64 j) = t.mem.read8 (t.readReg64 (.gpr 22#5) + BitVec.ofNat 64 j)) ∧
      (∀ p, ¬Within (K + 0#64) 8 p → (wr ≠ 0#64 → ∀ j, j < (t.readReg64 (.gpr 10#5)).toNat → p ≠ O + BitVec.ofNat 64 j) →
        u.mem.read8 p = t.mem.read8 p) ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i3744 f1 (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i3748 f2 (by decide)
  have g : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → u2.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j a b => by
    rw [r2.other _ b, r1.other _ a]
  obtain ⟨u3, s3, c3, pc3, mK, cop, oth, g3⟩ := copy_out (ret := ret) (K := K) (X := X)
    (src := t.readReg64 (.gpr 22#5)) (n := t.readReg64 (.gpr 10#5)) (O := O) (wr := wr) copyCode112 f1 f2 f9 f10
    f11 f12 c2 r2.pc
    (by rw [g _ (by decide) (by decide), h21]) (by rw [g _ (by decide) (by decide), h19])
    (by rw [r2.val, r1.other _ (by decide)]) (by rw [r2.other _ (by decide), r1.val])
    (by rw [r2.mem, r1.mem, hO]) (by rw [r2.mem, r1.mem, hwr]) (by rw [r2.mem, r1.mem]; exact rK)
    (by rw [r2.mem, r1.mem]; exact wK) WK (by rw [r2.mem, r1.mem]; exact rX) XK
    bytes apart
  obtain ⟨u4, s4, c4, j4⟩ := step_b (d := 4560) (ret := ret) c3 pc3 (by decide) i3792 (by decide)
  have e10 : u2.readReg64 (.gpr 2#5) = t.readReg64 (.gpr 10#5) := by rw [r2.val, r1.other _ (by decide)]
  have e22 : u2.readReg64 (.gpr 1#5) = t.readReg64 (.gpr 22#5) := by rw [r2.other _ (by decide), r1.val]
  refine ⟨u4, ?_, c4, j4.pc, ?_, ?_, ?_, ?_⟩
  · have h := s1.trans (s2.trans (s3.trans s4))
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
  · rw [j4.mem, mK]
  · intro hw j hj
    rw [j4.mem, cop hw j hj, r2.mem, r1.mem]
  · intro p hK hO'
    rw [j4.mem, oth p hK hO', r2.mem, r1.mem]
  · intro j a1 a2 a9 a10 a11 a12
    rw [j4.regs, g3 j a1 a2 a9 a10 a11 a12, g j a1 a2]

/-- Label 20: a fixed-size vector in place; X25 = the element node, X26 = `length`, X27 = p. -/
theorem label20 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3796)
    (f11 : F 11 = false) (f16 : F 16 = false) (f17 : F 17 = false) (f25 : F 25 = false) (f26 : F 26 = false)
    (f27 : F 27 = false) {N X : BitVec 64} (hN : t.readReg64 (.gpr 20#5) = N) (hX : t.readReg64 (.gpr 19#5) = X)
    (okE : RdOk s W (N + 16#64)) (okD : RdOk s W (X + 0#64)) (okL : RdOk s W (N + 8#64)) :
    ∃ u, Seg base sha ret t u [aev base 3796 s.sp false (N + 16#64), aev base 3800 s.sp false (X + 0#64),
        pev base 3804 s.sp, pev base 3808 s.sp, aev base 3812 s.sp false (N + 8#64), pev base 3816 s.sp,
        pev base 3820 s.sp] ∧ Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 4320 ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr 25#5) = s.mem.read64 (X + 0#64) + s.mem.read64 (N + 16#64) * 72#64 ∧
      u.readReg64 (.gpr 26#5) = s.mem.read64 (N + 8#64) ∧ u.readReg64 (.gpr 27#5) = t.readReg64 (.gpr 22#5) ∧
      (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 25#5 → j ≠ 26#5 → j ≠ 27#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret) c pc (by decide) i3796 f11 (by decide) hN okE
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret) c1 r1.pc (by decide) i3800 f16 (by decide)
    (by rw [r1.other _ (by decide), hX]) okD
  obtain ⟨u3, s3, c3, r3⟩ := step_movz (ret := ret) c2 r2.pc (by decide) i3804 f17 (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_madd (ret := ret) c3 r3.pc (by decide) i3808 f25 (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret) c4 r4.pc (by decide) i3812 f26 (by decide)
    (by rw [r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), hN]) okL
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := ret) c5 r5.pc (by decide) i3816 f27 (by decide)
  obtain ⟨u7, s7, c7, j7⟩ := step_b (d := 4320) (ret := ret) c6 r6.pc (by decide) i3820 (by decide)
  refine ⟨u7, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7))))), c7, j7.pc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [j7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  · have e16 : u3.readReg64 (.gpr 16#5) = s.mem.read64 (X + 0#64) := by rw [r3.other _ (by decide), r2.val]
    have e11 : u3.readReg64 (.gpr 11#5) = s.mem.read64 (N + 16#64) := by
      rw [r3.other _ (by decide), r2.other _ (by decide), r1.val]
    have e17 : u3.readReg64 (.gpr 17#5) = 72#64 := by rw [r3.val]; rfl
    rw [j7.regs, r6.other _ (by decide), r5.other _ (by decide), r4.val, e16, e11, e17]
  · rw [j7.regs, r6.other _ (by decide), r5.val]
  · rw [j7.regs, r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide),
      r2.other _ (by decide), r1.other _ (by decide)]
  · intro j a11 a16 a17 a25 a26 a27
    rw [j7.regs, r6.other _ a27, r5.other _ a26, r4.other _ a25, r3.other _ a17, r2.other _ a16, r1.other _ a11]

end Ssz.ARM64.ssz_encode_value
