import SszProofs.ARM64.ssz_child_level.Prologue
import SszProofs.ARM64.ssz_value_level.Part

/-!
`SSZ_MODE_FIELDS` of `ssz_child_level` (5296 to 5332): the mode test, then the
child slot `p = b = level.b + index × level.c`, `form = 0` at SP + 96, X1 =
`level.a` (the field's `TypeNode`), and the jump to the call (5484).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The events of the fields path, 5296 to 5332, with SP `S`, level `L`, child
slot value `V`. -/
def fieldsTrace (base S L V : BitVec 64) : List Event :=
  [pev base 5296 S, pev base 5300 S, aev base 5304 S false (L + 24#64), aev base 5308 S false (L + 32#64),
    pev base 5312 S, aev base 5316 S true (S + 96#64), aev base 5320 S true (S + 104#64),
    aev base 5324 S true (S + 112#64), aev base 5328 S false (L + 16#64), pev base 5332 S]

/-- The callee's `Slot` at `[S + 96, S + 120)`: SP aligned, the 24 bytes writable
at `s` and inside `W`. -/
structure SlotRoom (s : State) (W : BitVec 64 → Prop) : Prop where
  aligned : s.sp.toNat % 16 = 0
  perm : ∀ i, i < 24 → s.mem.canWrite (s.sp + 96#64 + BitVec.ofNat 64 i) 1 = true
  region : ∀ p, Within (s.sp + 96#64) 24 p → W p

theorem SlotRoom.store {t : State} (room : SlotRoom s W) (c : Ctx base sha s F W t) (k : Nat) (hk : k ≤ 16) :
    t.mem.canWrite (t.sp + (96#64 + BitVec.ofNat 64 k)) 8 = true ∧
      ∀ p, Within (t.sp + (96#64 + BitVec.ofNat 64 k)) 8 p → W p := by
  rw [c.sp, ← BitVec.add_assoc]
  refine ⟨?_, fun p hp => room.region p (within_shift_n (c := k) (n := 24) (hc := by omega) (hn := by norm_num) (h := hp))⟩
  apply caller_write_of_bytes
  intro i hi
  rw [(c.keep _).2, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact room.perm (k + i) (by omega)

theorem fields {t : State} {L I : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 5296) (f1 : F 1 = false) (f10 : F 10 = false) (f11 : F 11 = false)
    (room : SlotRoom s W)
    (h9 : t.readReg64 (.gpr 9#5) = 1#64) (h20 : t.readReg64 (.gpr 20#5) = L) (h21 : t.readReg64 (.gpr 21#5) = I)
    (okB : RdOk s W (L + 24#64)) (okC : RdOk s W (L + 32#64)) (okA : RdOk s W (L + 16#64)) :
    ∃ u, Seg base sha ret t u
        (fieldsTrace base s.sp L (s.mem.read64 (L + 24#64) + I * s.mem.read64 (L + 32#64))) ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 5484 ∧
      u.readReg64 (.gpr 1#5) = s.mem.read64 (L + 16#64) ∧
      u.mem = ((t.mem.write64 (s.sp + 96#64) (s.mem.read64 (L + 24#64) + I * s.mem.read64 (L + 32#64))).write64
        (s.sp + 104#64) (s.mem.read64 (L + 24#64) + I * s.mem.read64 (L + 32#64))).write64 (s.sp + 112#64) 0#64 ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 10#5 → j ≠ 11#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have hv : ∀ v : BitVec 64, v = 1#64 → ConditionHolds .NE (subFlags v ((1#12 : BitVec 12).zeroExtend 64)) = false := by
    intro v hv; subst hv; decide
  obtain ⟨u1, s1, c1, f1'⟩ := step_cmpi (ret := ret) c pc (by decide) i5296
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret) c1 f1'.pc (by decide) i5300
    (by rw [f1'.pstate]; exact hv _ h9)
  have x20_2 : u2.readReg64 (.gpr 20#5) = L := by rw [j2.regs, f1'.regs]; exact h20
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 j2.pc (by decide) i5304 f10 (by decide) x20_2 okB
  have x20_3 : u3.readReg64 (.gpr 20#5) = L := by rw [r3.other _ (by decide)]; exact x20_2
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 r3.pc (by decide) i5308 f11 (by decide) x20_3 okC
  obtain ⟨u5, s5, c5, r5⟩ := step_madd (ret := ret) c4 r4.pc (by decide) i5312 f10 (by decide)
  have v5 : u5.readReg64 (.gpr 10#5) = s.mem.read64 (L + 24#64) + I * s.mem.read64 (L + 32#64) := by
    rw [r5.val]
    show u4.readReg64 (.gpr 10#5) + u4.readReg64 (.gpr 21#5) * u4.readReg64 (.gpr 11#5) = _
    rw [r4.other 10#5 (by decide), r3.val, r4.val, r4.other 21#5 (by decide), r3.other 21#5 (by decide),
      j2.regs, f1'.regs, h21]
  have w96 := room.store c5 0 (by omega)
  rw [BitVec.add_zero] at w96
  obtain ⟨u6, s6, c6, pc6, m6, g6, _⟩ := step_str_sp (ret := ret) c5 r5.pc (by decide) i5316
    (by rw [c5.sp]; exact room.aligned) w96.1 w96.2
  have w104 := room.store c6 8 (by omega)
  obtain ⟨u7, s7, c7, pc7, m7, g7, _⟩ := step_str_sp (ret := ret) c6 pc6 (by decide) i5320
    (by rw [c6.sp]; exact room.aligned) w104.1 w104.2
  have w112 := room.store c7 16 (by omega)
  obtain ⟨u8, s8, c8, pc8, m8, g8, _⟩ := step_str_sp (ret := ret) c7 pc7 (by decide) i5324
    (by rw [c7.sp]; exact room.aligned) w112.1 w112.2
  have x20_8 : u8.readReg64 (.gpr 20#5) = L := by
    rw [g8, g7, g6, r5.other _ (by decide), r4.other _ (by decide)]; exact x20_3
  obtain ⟨u9, s9, c9, r9⟩ := step_ld (ret := ret) c8 pc8 (by decide) i5328 f1 (by decide) x20_8 okA
  obtain ⟨u10, s10, c10, j10⟩ := step_b (ret := ret) (d := 5484) c9 r9.pc (by decide) i5332 (by decide)
  refine ⟨u10, ?_, c10, j10.pc, by rw [j10.regs, r9.val], ?_, ?_⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10))))))))
    rw [c5.sp, c6.sp, c7.sp] at h
    exact h
  · rw [j10.mem, r9.mem, m8, m7, m6, c5.sp, c6.sp, c7.sp, r5.mem, r4.mem, r3.mem, j2.mem, f1'.mem]
    show (((t.mem.write64 (s.sp + 96#64) (u5.readReg64 (.gpr 10#5))).write64 (s.sp + 104#64)
      (u6.readReg64 (.gpr 10#5))).write64 (s.sp + 112#64) (u7.readReg64 .xzr)) = _
    rw [g6, v5]; rfl
  · intro j h1 h10 h11
    rw [j10.regs, r9.other _ h1, g8, g7, g6, r5.other _ h10, r4.other _ h11, r3.other _ h10, j2.regs, f1'.regs]

end Ssz.ARM64.ssz_child_level
