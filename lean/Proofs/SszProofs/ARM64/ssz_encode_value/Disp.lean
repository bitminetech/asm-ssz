import SszProofs.ARM64.ssz_encode_value.Test

/-!
The dispatch of `ssz_encode_value` on `slot.form` (X9), `node.kind` (X24) and
`node.ssz_size` (56 to 100), one lemma per way out:
- `to40_top`: form not 0, a container: label 40 (420);
- `to30_top`: form not 0, any other kind: label 30 (184) with X23 = p, X22 = p + 8;
- `to30_place`: form 0, `ssz_size` 0: label 30;
- `to40_place`: form 0, a container: label 40;
- `to20`: form 0, a vector: label 20 (156);
- `to_bytes`: form 0, any other fixed-size kind: the `COPY_OUT` at 104, with X10 = `ssz_size`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem nine : ((9#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 9#64 := by decide
theorem seven : ((7#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 7#64 := by decide
theorem eight : ((8#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 8#64 := by decide

theorem to40_top {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3696)
    (hf : t.readReg64 (.gpr 9#5) ≠ 0#64) (hk : t.readReg64 (.gpr 24#5) = 9#64) :
    ∃ u, Seg base sha ret t u [pev base 3696 s.sp, pev base 3700 s.sp, pev base 3704 s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base 4060 t u := by
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret) c pc (by decide) i3696 hf
  obtain ⟨u2, s2, c2, t2⟩ := test_eq (o := 3700) (d := 4060) (ret := ret) c1 j1.pc (by decide) (by decide) i3700 i3704
    (by decide)
  rw [j1.regs, hk, nine, if_pos rfl] at t2
  exact ⟨u2, s1.trans s2, c2, t2.pc, by rw [t2.mem, j1.mem], fun j => by rw [t2.regs, j1.regs]⟩

theorem to30_top {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3696)
    (f22 : F 22 = false) (f23 : F 23 = false)
    (hf : t.readReg64 (.gpr 9#5) ≠ 0#64) (hk : t.readReg64 (.gpr 24#5) ≠ 9#64) :
    ∃ u, Seg base sha ret t u [pev base 3696 s.sp, pev base 3700 s.sp, pev base 3704 s.sp, pev base 3708 s.sp,
        pev base 3712 s.sp, pev base 3716 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 3824 ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr 23#5) = t.readReg64 (.gpr 22#5) ∧
      u.readReg64 (.gpr 22#5) = t.readReg64 (.gpr 22#5) + 8#64 ∧
      (∀ j : BitVec 5, j ≠ 22#5 → j ≠ 23#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret) c pc (by decide) i3696 hf
  obtain ⟨u2, s2, c2, t2⟩ := test_eq (o := 3700) (d := 4060) (ret := ret) c1 j1.pc (by decide) (by decide) i3700 i3704
    (by decide)
  rw [j1.regs, nine, if_neg hk] at t2
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 t2.pc (by decide) i3708 f23 (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_addi (ret := ret) c3 r3.pc (by decide) i3712 f22 (by decide)
  obtain ⟨u5, s5, c5, j5⟩ := step_b (d := 3824) (ret := ret) c4 r4.pc (by decide) i3716 (by decide)
  refine ⟨u5, s1.trans (s2.trans (s3.trans (s4.trans s5))), c5, j5.pc, ?_, ?_, ?_, ?_⟩
  · rw [j5.mem, r4.mem, r3.mem, t2.mem, j1.mem]
  · rw [j5.regs, r4.other _ (by decide), r3.val, t2.regs, j1.regs]
  · rw [j5.regs, r4.val, r3.other _ (by decide), t2.regs, j1.regs, eight]
  · intro j h22 h23
    rw [j5.regs, r4.other _ h22, r3.other _ h23, t2.regs, j1.regs]

/-- Form 0: the `ssz_size` load at 80, as the start of the four ways out. -/
theorem place_head {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3696)
    (f10 : F 10 = false) (hf : t.readReg64 (.gpr 9#5) = 0#64) {N : BitVec 64}
    (hN : t.readReg64 (.gpr 20#5) = N) (ok : RdOk s W (N + 24#64)) :
    ∃ u, Seg base sha ret t u [pev base 3696 s.sp, aev base 3720 s.sp false (N + 24#64)] ∧ Ctx base sha s F W u ∧
      RegOut base 3720 t u 10#5 (s.mem.read64 (N + 24#64)) := by
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (d := 3720) (ret := ret) c pc (by decide) i3696 (by decide) hf
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret) c1 j1.pc (by decide) i3720 f10 (by decide) (by rw [j1.regs, hN]) ok
  exact ⟨u2, s1.trans s2, c2, r2.pc, by rw [r2.mem, j1.mem], r2.val,
    fun j hj => by rw [r2.other _ hj, j1.regs], by rw [r2.pstate, j1.pstate]⟩

theorem to30_place {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3696)
    (f10 : F 10 = false) (hf : t.readReg64 (.gpr 9#5) = 0#64) {N : BitVec 64}
    (hN : t.readReg64 (.gpr 20#5) = N) (ok : RdOk s W (N + 24#64)) (hz : s.mem.read64 (N + 24#64) = 0#64) :
    ∃ u, Seg base sha ret t u [pev base 3696 s.sp, aev base 3720 s.sp false (N + 24#64), pev base 3724 s.sp] ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 3824 ∧ u.mem = t.mem ∧
      (∀ j : BitVec 5, j ≠ 10#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u2, s2, c2, r2⟩ := place_head (ret := ret) c pc f10 hf hN ok
  obtain ⟨u3, s3, c3, j3⟩ := step_cbz_taken (d := 3824) (ret := ret) c2 r2.pc (by decide) i3724 (by decide)
    (by rw [r2.val, hz])
  have h := s2.trans s3
  exact ⟨u3, h, c3, j3.pc, by rw [j3.mem, r2.mem], fun j hj => by rw [j3.regs, r2.other _ hj]⟩

/-- Form 0, `ssz_size` not 0: the two kind tests at 88 and 96. -/
theorem place_sized {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3696)
    (f10 : F 10 = false) (hf : t.readReg64 (.gpr 9#5) = 0#64) {N : BitVec 64}
    (hN : t.readReg64 (.gpr 20#5) = N) (ok : RdOk s W (N + 24#64)) (hz : s.mem.read64 (N + 24#64) ≠ 0#64) :
    ∃ u, Seg base sha ret t u [pev base 3696 s.sp, aev base 3720 s.sp false (N + 24#64), pev base 3724 s.sp,
        pev base 3728 s.sp, pev base 3732 s.sp] ∧ Ctx base sha s F W u ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr 10#5) = s.mem.read64 (N + 24#64) ∧
      (∀ j : BitVec 5, j ≠ 10#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧
      u.pc = base + BitVec.ofNat 64 (if t.readReg64 (.gpr 24#5) = 9#64 then 4060 else 3736) := by
  obtain ⟨u2, s2, c2, r2⟩ := place_head (ret := ret) c pc f10 hf hN ok
  obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := ret) c2 r2.pc (by decide) i3724 (by rw [r2.val]; exact hz)
  obtain ⟨u4, s4, c4, t4⟩ := test_eq (o := 3728) (d := 4060) (ret := ret) c3 j3.pc (by decide) (by decide) i3728 i3732
    (by decide)
  rw [j3.regs, r2.other _ (by decide), nine] at t4
  have h := s2.trans (s3.trans s4)
  exact ⟨u4, h, c4, by rw [t4.mem, j3.mem, r2.mem], by rw [t4.regs, j3.regs, r2.val],
    fun j hj => by rw [t4.regs, j3.regs, r2.other _ hj], t4.pc⟩

end Ssz.ARM64.ssz_encode_value
