import SszProofs.ARM64.ssz_verify_merkle_proof.Defs

/-!
The loop head of `ssz_verify_merkle_proof` at offset 8100 for a level
`k < count`: CMP and B.HS fall through, the three buffer addresses go to X9
to X11, and LSRV puts `g >>> k` in X12 before the bit test at 8124.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha : BitVec 64} {s : State}

theorem imm_ext (n : Nat) (h : n < 4096) : (BitVec.ofNat 12 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem sp_imm {t : State} {W : BitVec 64 → Prop} (c : Ctx base sha s W t) (n : Nat) (h : n < 4096) :
    t.readReg64 .sp + (BitVec.ofNat 12 n).zeroExtend 64 = fpOf s + BitVec.ofNat 64 n := by
  rw [readReg64_sp, c.sp, imm_ext n h]

theorem ne_low {j r : BitVec 5} (hr : r.toNat < 19) (hj : 19 ≤ j.toNat) : j ≠ r := by
  intro h; subst h; omega

/-- The state at the bit test of level `k`. -/
structure AtTest (base : BitVec 64) (s : State) (k : Nat) (t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 8124
  mem : u.mem = t.mem
  x9 : u.readReg64 (x 9) = fpOf s + BitVec.ofNat 64 120
  x10 : u.readReg64 (x 10) = fpOf s + BitVec.ofNat 64 152
  x11 : u.readReg64 (x 11) = fpOf s + BitVec.ofNat 64 184
  x12 : u.readReg64 (x 12) = gOf s >>> ((BitVec.ofNat 64 k).toNat % 64)
  saved : ∀ j : BitVec 5, 19 ≤ j.toNat → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)

theorem iter_head {k : Nat} {t : State} (inv : LoopInv base sha s k t) (hk : k < (cntOf s).toNat) :
    ∃ u, Seg base sha (s.readReg64 (x 30)) t u
        [plainEv base 8100 s.sp, plainEv base 8104 s.sp, plainEv base 8108 s.sp, plainEv base 8112 s.sp,
         plainEv base 8116 s.sp, plainEv base 8120 s.sp] ∧
      Ctx base sha s (fun _ => False) u ∧ AtTest base s k t u := by
  obtain ⟨c0, c1, c2, c3, c4, c5, -, -, -, -, -, -, -⟩ := loop_code
  have hk64 : k < 2 ^ 64 := by have := (cntOf s).isLt; omega
  -- cmp x24, x20
  obtain ⟨u1, s1, k1, f1⟩ := step_cmp (ret := s.readReg64 (x 30)) inv.ctx inv.pc (by decide) c0
  -- b.hs falls through
  have fails : ConditionHolds .CS u1.pstate = false := by
    rw [f1.pstate, ConditionHolds, flags_c, inv.x24, inv.x20, Bridge.toNat_ofNat_lt hk64]
    simp; omega
  obtain ⟨u2, s2, k2, j2⟩ := step_bcond_next k1 f1.pc (by decide) c1 fails
  -- add x9, sp, #120 ; add x10, sp, #152 ; add x11, sp, #184
  obtain ⟨u3, s3, k3, r3⟩ := step_addi k2 j2.pc (by decide) c2 (by decide) (by decide)
  obtain ⟨u4, s4, k4, r4⟩ := step_addi k3 r3.pc (by decide) c3 (by decide) (by decide)
  obtain ⟨u5, s5, k5, r5⟩ := step_addi k4 r4.pc (by decide) c4 (by decide) (by decide)
  -- lsr x12, x21, x24
  obtain ⟨u6, s6, k6, r6⟩ := step_lsrv k5 r5.pc (by decide) c5 (by decide) (by decide)
  have back5 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → u5.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j h9 h10 h11
    rw [r5.other j h11, r4.other j h10, r3.other j h9, j2.regs, f1.regs]
  refine ⟨u6, ?_, k6, ⟨r6.pc, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  · rw [r6.mem, r5.mem, r4.mem, r3.mem, j2.mem, f1.mem]
  · rw [x, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.val, sp_imm k2 120 (by omega)]
  · rw [x, r6.other _ (by decide), r5.other _ (by decide), r4.val, sp_imm k3 152 (by omega)]
  · rw [x, r6.other _ (by decide), r5.val, sp_imm k4 184 (by omega)]
  · rw [x, r6.val]
    have a21 : u5.readReg64 (x 21) = gOf s := by
      rw [x, back5 _ (by decide) (by decide) (by decide)]; exact inv.x21
    have a24 : u5.readReg64 (x 24) = BitVec.ofNat 64 k := by
      rw [x, back5 _ (by decide) (by decide) (by decide)]; exact inv.x24
    rw [a21, a24]
  · intro j hj
    rw [r6.other j (ne_low (by decide) hj), back5 j (ne_low (by decide) hj) (ne_low (by decide) hj)
      (ne_low (by decide) hj)]

end Ssz.ARM64.ssz_verify_merkle_proof
