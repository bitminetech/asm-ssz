import SszProofs.ARM64.ssz_child_level.Fields
import SszProofs.ARM64.ssz_get_generalized_index.Arith

/-!
The size-header scan loop of `SSZ_MODE_VARIABLE` in `ssz_child_level`
(label 3, 5368 to 5388): while X10 < X21, X11 += [X11] and X10 += 1.

`vAt m k v` is the value address after `k` steps from `v`, `loopTr` the events
of `n` iterations and the exit. `loop` runs the loop from X10 = `i` with
`i + n = I` (no wrap) to the exit at 5392 with X10 = `I` and X11 = `vAt m n v`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The value address after `k` size-header steps from `v`. -/
def vAt (m : Memory) : Nat → BitVec 64 → BitVec 64
  | 0, v => v
  | k + 1, v => vAt m k (v + m.read64 (v + 0#64))

/-- The events of `n` loop iterations from X11 = `v`, then the exit test. -/
def loopTr (base S : BitVec 64) (m : Memory) : Nat → BitVec 64 → List Event
  | 0, _ => [pev base 5368 S, pev base 5372 S]
  | n + 1, v => [pev base 5368 S, pev base 5372 S, aev base 5376 S false (v + 0#64), pev base 5380 S,
      pev base 5384 S, pev base 5388 S] ++ loopTr base S m n (v + m.read64 (v + 0#64))

theorem loopTr_length (base S : BitVec 64) (m : Memory) : ∀ n v, (loopTr base S m n v).length = 6 * n + 2
  | 0, _ => rfl
  | n + 1, v => by
    simp only [loopTr, List.length_append, List.length_cons, List.length_nil, loopTr_length base S m n]
    omega

theorem cs_sub (x y : BitVec 64) : ConditionHolds .CS (subFlags x y) = decide (y.toNat ≤ x.toNat) :=
  Ssz.ARM64.ssz_get_generalized_index.cond_cs x y

theorem add_one_toNat {i : BitVec 64} {n I : Nat} (h : i.toNat + (n + 1) = I) (hI : I < 2 ^ 64) :
    (i + (1#12 : BitVec 12).zeroExtend 64).toNat + n = I := by
  have e : ((1#12 : BitVec 12).zeroExtend 64) = 1#64 := by decide
  rw [e, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `Ctx` for a larger write set. -/
theorem _root_.Ssz.ARM64.ssz_value_level.Ctx.widen {base sha : BitVec 64} {s : State} {F : Nat → Bool} {W W' : BitVec 64 → Prop} {t : State}
    (c : Ctx base sha s F W t) (h : ∀ p, W p → W' p) : Ctx base sha s F W' t :=
  ⟨c.linked, c.running, c.sp, c.regs, c.keep, fun p hp => c.same p (fun hw => hp (h p hw))⟩

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem loop {I : BitVec 64} (f10 : F 10 = false) (f11 : F 11 = false) (f12 : F 12 = false) :
    ∀ n (t : State) (i v : BitVec 64), Ctx base sha s F W t → t.pc = base + BitVec.ofNat 64 5368 →
      t.readReg64 (.gpr 10#5) = i → t.readReg64 (.gpr 11#5) = v → t.readReg64 (.gpr 21#5) = I →
      i.toNat + n = I.toNat → (∀ k, k < n → RdOk s W (vAt s.mem k v + 0#64)) →
      ∃ u, Seg base sha ret t u (loopTr base s.sp s.mem n v) ∧ Ctx base sha s F W u ∧
        u.pc = base + BitVec.ofNat 64 5392 ∧ u.mem = t.mem ∧ u.readReg64 (.gpr 10#5) = I ∧
        u.readReg64 (.gpr 11#5) = vAt s.mem n v ∧
        (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  intro n
  induction n with
  | zero =>
    intro t i v c pc h10 h11 h21 hn _
    have hi : i = I := BitVec.eq_of_toNat_eq (by omega)
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret) c pc (by decide) i5368
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (d := 5392) c1 f1.pc (by decide) i5372 (by decide)
      (by rw [f1.pstate, cs_sub, h10, h21, hi]; simp)
    refine ⟨u2, s1.trans s2, c2, j2.pc, by rw [j2.mem, f1.mem], ?_, ?_, ?_⟩
    · rw [j2.regs, f1.regs, h10, hi]
    · rw [j2.regs, f1.regs, h11]; rfl
    · intro j _ _ _; rw [j2.regs, f1.regs]
  | succ n ih =>
    intro t i v c pc h10 h11 h21 hn ok
    have hI := I.isLt
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret) c pc (by decide) i5368
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret) c1 f1.pc (by decide) i5372
      (by rw [f1.pstate, cs_sub, h10, h21]; simp; omega)
    have ok0 : RdOk s W (v + 0#64) := ok 0 (by omega)
    obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 j2.pc (by decide) i5376 f12 (by decide)
      (by rw [j2.regs, f1.regs, h11]) ok0
    obtain ⟨u4, s4, c4, r4⟩ := step_addr (ret := ret) c3 r3.pc (by decide) i5380 f11 (by decide)
    obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := ret) c4 r4.pc (by decide) i5384 f10 (by decide)
    obtain ⟨u6, s6, c6, j6⟩ := step_b (ret := ret) (d := 5368) c5 r5.pc (by decide) i5388 (by decide)
    have v6 : u6.readReg64 (.gpr 11#5) = v + s.mem.read64 (v + 0#64) := by
      rw [j6.regs, r5.other _ (by decide), r4.val]
      show u3.readReg64 (.gpr 11#5) + u3.readReg64 (.gpr 12#5) = _
      rw [r3.val, r3.other _ (by decide), j2.regs, f1.regs, h11]
    have i6 : u6.readReg64 (.gpr 10#5) = i + (1#12 : BitVec 12).zeroExtend 64 := by
      rw [j6.regs, r5.val]
      show u4.readReg64 (.gpr 10#5) + _ = _
      rw [r4.other _ (by decide), r3.other _ (by decide), j2.regs, f1.regs, h10]
    have x21 : u6.readReg64 (.gpr 21#5) = I := by
      rw [j6.regs, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), j2.regs, f1.regs, h21]
    obtain ⟨u, s7, c7, pc7, m7, x10, x11, rest⟩ := ih u6 _ _ c6 j6.pc i6 v6 x21 (add_one_toNat hn hI)
      (fun k hk => by have := ok (k + 1) (by omega); simpa [vAt] using this)
    refine ⟨u, ?_, c7, pc7, ?_, x10, by rw [x11]; rfl, ?_⟩
    · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
      exact h
    · rw [m7, j6.mem, r5.mem, r4.mem, r3.mem, j2.mem, f1.mem]
    · intro j a b d
      rw [rest j a b d, j6.regs, r5.other _ a, r4.other _ b, r3.other _ d, j2.regs, f1.regs]

end Ssz.ARM64.ssz_child_level
