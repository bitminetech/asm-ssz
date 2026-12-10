import SszProofs.ARM64.ssz_encode_value.Leaf

/-!
Label 30 (a `PartRef`), the `ByteList` copy, label 33 and the head of label 60
in `ssz_encode_value`:
- `label30`: 184 to 200: X27 = X23 + `PartRef.offset`, X26 = `PartRef.count`, then the
  container test: 204 and 208 to label 40 (X22 = X27), else label 31 (212);
- `at212`: the `ByteList` test (220, else label 32 at 272);
- `at272`: the `BitList` test (280, else label 33 at 400);
- `label33`: 400 to 416: X25 = the element node, then label 60 (664);
- `label60`: 664 to 680: `ssz_size` of the element 0 (label 70 at 792), kind above `Boolean`
  (label 65 at 736), else the packed copy at 684.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem two : ((2#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 2#64 := by decide

/-- Label 30 up to the container test. -/
theorem label30 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5072)
    (f11 : F 11 = false) (f26 : F 26 = false) (f27 : F 27 = false) {P : BitVec 64}
    (hP : t.readReg64 (.gpr 22#5) = P) (okO : RdOk s W (P + 0#64)) (okC : RdOk s W (P + 8#64)) :
    ∃ u, Seg base sha ret t u [aev base 5072 s.sp false (P + 0#64), pev base 5076 s.sp,
        aev base 5080 s.sp false (P + 8#64), pev base 5084 s.sp, pev base 5088 s.sp] ∧ Ctx base sha s F W u ∧
      u.mem = t.mem ∧ u.readReg64 (.gpr 27#5) = t.readReg64 (.gpr 23#5) + s.mem.read64 (P + 0#64) ∧
      u.readReg64 (.gpr 26#5) = s.mem.read64 (P + 8#64) ∧
      (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 26#5 → j ≠ 27#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧
      u.pc = base + BitVec.ofNat 64 (if t.readReg64 (.gpr 24#5) = 9#64 then 5092 else 5100) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret) c pc (by decide) i5072 f11 (by decide) hP okO
  obtain ⟨u2, s2, c2, r2⟩ := step_addr (ret := ret) c1 r1.pc (by decide) i5076 f27 (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 r2.pc (by decide) i5080 f26 (by decide)
    (by rw [r2.other _ (by decide), r1.other _ (by decide), hP]) okC
  obtain ⟨u4, s4, c4, t4⟩ := test_ne (o := 5084) (d := 5100) (ret := ret) c3 r3.pc (by decide) (by decide) i5084 i5088
    (by decide)
  have g : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 26#5 → j ≠ 27#5 → u4.readReg64 (.gpr j) = t.readReg64 (.gpr j) :=
    fun j a b d => by rw [t4.regs, r3.other _ b, r2.other _ d, r1.other _ a]
  have g3 : u3.readReg64 (.gpr 24#5) = t.readReg64 (.gpr 24#5) := by
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide)]
  rw [g3, nine] at t4
  refine ⟨u4, s1.trans (s2.trans (s3.trans s4)), c4, by rw [t4.mem, r3.mem, r2.mem, r1.mem], ?_, ?_, g, ?_⟩
  · rw [t4.regs, r3.other _ (by decide), r2.val, r1.val, r1.other _ (by decide)]
  · rw [t4.regs, r3.val]
  · rw [t4.pc]

/-- 204 and 208: a container in a part goes to label 40 with X22 = X27. -/
theorem at204 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5092) (f22 : F 22 = false) :
    ∃ u, Seg base sha ret t u [pev base 5092 s.sp, pev base 5096 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 5308 ∧ u.mem = t.mem ∧ u.readReg64 (.gpr 22#5) = t.readReg64 (.gpr 27#5) ∧
      (∀ j : BitVec 5, j ≠ 22#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i5092 f22 (by decide)
  obtain ⟨u2, s2, c2, j2⟩ := step_b (d := 5308) (ret := ret) c1 r1.pc (by decide) i5096 (by decide)
  exact ⟨u2, s1.trans s2, c2, j2.pc, by rw [j2.mem, r1.mem], by rw [j2.regs, r1.val],
    fun j h => by rw [j2.regs, r1.other _ h]⟩

theorem at212 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5100) :
    ∃ u, Seg base sha ret t u [pev base 5100 s.sp, pev base 5104 s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if t.readReg64 (.gpr 24#5) = 4#64 then 5108 else 5160) t u := by
  have h := test_ne (o := 5100) (d := 5160) (ret := ret) c pc (by decide) (by decide) i5100 i5104 (by decide)
  rwa [four] at h

theorem at272 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5160) :
    ∃ u, Seg base sha ret t u [pev base 5160 s.sp, pev base 5164 s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if t.readReg64 (.gpr 24#5) = 6#64 then 5168 else 5288) t u := by
  have h := test_ne (o := 5160) (d := 5288) (ret := ret) c pc (by decide) (by decide) i5160 i5164 (by decide)
  rwa [six] at h

/-- Label 33: a vector or list in a part; X25 = the element node, then label 60. -/
theorem label33 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5288)
    (f11 : F 11 = false) (f16 : F 16 = false) (f17 : F 17 = false) (f25 : F 25 = false)
    {N X : BitVec 64} (hN : t.readReg64 (.gpr 20#5) = N) (hX : t.readReg64 (.gpr 19#5) = X)
    (okE : RdOk s W (N + 16#64)) (okD : RdOk s W (X + 0#64)) :
    ∃ u, Seg base sha ret t u [aev base 5288 s.sp false (N + 16#64), aev base 5292 s.sp false (X + 0#64),
        pev base 5296 s.sp, pev base 5300 s.sp, pev base 5304 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 5568 ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr 25#5) = s.mem.read64 (X + 0#64) + s.mem.read64 (N + 16#64) * 72#64 ∧
      (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 25#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret) c pc (by decide) i5288 f11 (by decide) hN okE
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret) c1 r1.pc (by decide) i5292 f16 (by decide)
    (by rw [r1.other _ (by decide), hX]) okD
  obtain ⟨u3, s3, c3, r3⟩ := step_movz (ret := ret) c2 r2.pc (by decide) i5296 f17 (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_madd (ret := ret) c3 r3.pc (by decide) i5300 f25 (by decide)
  obtain ⟨u5, s5, c5, j5⟩ := step_b (d := 5568) (ret := ret) c4 r4.pc (by decide) i5304 (by decide)
  have e16 : u3.readReg64 (.gpr 16#5) = s.mem.read64 (X + 0#64) := by rw [r3.other _ (by decide), r2.val]
  have e11 : u3.readReg64 (.gpr 11#5) = s.mem.read64 (N + 16#64) := by
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.val]
  have e17 : u3.readReg64 (.gpr 17#5) = 72#64 := by rw [r3.val]; rfl
  refine ⟨u5, s1.trans (s2.trans (s3.trans (s4.trans s5))), c5, j5.pc, ?_, ?_, ?_⟩
  · rw [j5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  · rw [j5.regs, r4.val, e16, e11, e17]
  · intro j a11 a16 a17 a25
    rw [j5.regs, r4.other _ a25, r3.other _ a17, r2.other _ a16, r1.other _ a11]

/-- Label 60 up to the composite test: X10 = the element's `ssz_size`. -/
theorem label60 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5568)
    (f10 : F 10 = false) (f11 : F 11 = false) {E : BitVec 64} (hE : t.readReg64 (.gpr 25#5) = E)
    (okS : RdOk s W (E + 24#64)) (okK : RdOk s W (E + 0#64)) :
    (s.mem.read64 (E + 24#64) = 0#64 →
      ∃ u, Seg base sha ret t u [aev base 5568 s.sp false (E + 24#64), pev base 5572 s.sp] ∧ Ctx base sha s F W u ∧
        u.pc = base + BitVec.ofNat 64 5700 ∧ u.mem = t.mem ∧
        (∀ j : BitVec 5, j ≠ 10#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j))) ∧
    (s.mem.read64 (E + 24#64) ≠ 0#64 →
      ∃ u, Seg base sha ret t u [aev base 5568 s.sp false (E + 24#64), pev base 5572 s.sp,
          aev base 5576 s.sp false (E + 0#64), pev base 5580 s.sp, pev base 5584 s.sp] ∧ Ctx base sha s F W u ∧
        u.pc = base + BitVec.ofNat 64 (if 2 < (s.mem.read64 (E + 0#64)).toNat then 5640 else 5588) ∧ u.mem = t.mem ∧
        u.readReg64 (.gpr 10#5) = s.mem.read64 (E + 24#64) ∧
        (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j))) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret) c pc (by decide) i5568 f10 (by decide) hE okS
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbz_taken (d := 5700) (ret := ret) c1 r1.pc (by decide) i5572 (by decide)
      (by rw [r1.val, hz])
    exact ⟨u2, s1.trans s2, c2, j2.pc, by rw [j2.mem, r1.mem], fun j h => by rw [j2.regs, r1.other _ h]⟩
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbz_next (ret := ret) c1 r1.pc (by decide) i5572 (by rw [r1.val]; exact hz)
    obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 j2.pc (by decide) i5576 f11 (by decide)
      (by rw [j2.regs, r1.other _ (by decide), hE]) okK
    obtain ⟨u4, s4, c4, t4⟩ := test_hi (o := 5580) (d := 5640) (ret := ret) c3 r3.pc (by decide) (by decide) i5580 i5584
      (by decide)
    rw [r3.val, two] at t4
    refine ⟨u4, s1.trans (s2.trans (s3.trans s4)), c4, ?_, by rw [t4.mem, r3.mem, j2.mem, r1.mem], ?_, ?_⟩
    · rw [t4.pc]; congr 2
    · rw [t4.regs, r3.other _ (by decide), j2.regs, r1.val]
    · intro j a b
      rw [t4.regs, r3.other _ b, j2.regs, r1.other _ a]

end Ssz.ARM64.ssz_encode_value
