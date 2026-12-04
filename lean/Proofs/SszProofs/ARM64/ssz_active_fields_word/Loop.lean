import SszProofs.ARM64.ssz_active_fields_word.Run

/-! The loop of `ssz_active_fields_word`, 2184 to 2232. -/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_encode_value (orr32)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool}

theorem ofNat64_ne_zero' {x : Nat} (h0 : x ≠ 0) (hx : x < 2 ^ 64) : BitVec.ofNat 64 x ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact h0 (by simpa using this)

/-- The loop, 2184 to 2232: `n` records from `P`; the bytes of `out` change as `orAll` says. -/
theorem loop {O : BitVec 64} (f9 : F 9 = false) (f10 : F 10 = false) (f11 : F 11 = false)
    (f12 : F 12 = false) (f13 : F 13 = false) (f14 : F 14 = false) (f2 : F 2 = true)
    (hO : O.toNat + 32 ≤ 2 ^ 64) (hx2 : s.readReg64 (.gpr 2#5) = O)
    (perm : ∀ p, Within O 32 p → s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true) :
    ∀ n (t : State) (P : BitVec 64), Ctx base sha s F (Within O 32) t → t.pc = base + BitVec.ofNat 64 2184 →
      t.readReg64 (.gpr 9#5) = P → t.readReg64 (.gpr 10#5) = BitVec.ofNat 64 n → n < 2 ^ 64 →
      FlagsOk s (Within O 32) n P →
      ∃ u, Seg base sha ret t u (loopTr base s.sp O s.mem n P) ∧ Ctx base sha s F (Within O 32) u ∧
        u.pc = base + BitVec.ofNat 64 2236 ∧ u.mem = orAll O t.mem (flagsList s.mem n P) ∧
        (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 →
          u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  intro n
  induction n with
  | zero =>
    intro t P c pc h9 h10 hn _
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := ret) (d := 2236) c pc (by decide) i2184 (by decide)
      (by rw [h10])
    refine ⟨u1, s1, c1, j1.pc, by rw [j1.mem]; rfl, fun j _ _ _ _ _ _ => j1.regs j⟩
  | succ n ih =>
    intro t P c pc h9 h10 hn ok
    have hnz : t.readReg64 (.gpr 10#5) ≠ 0#64 := by
      rw [h10]; exact ofNat64_ne_zero' (by omega) hn
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret) c pc (by decide) i2184 hnz
    obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret) c1 j1.pc (by decide) i2188 f11 (by decide)
      (by rw [j1.regs, h9]) ok.1
    obtain ⟨u3, s3, c3, r3⟩ := step_lsr (ret := ret) c2 r2.pc (by decide) i2192 (by decide) f11 (by decide)
    obtain ⟨u4, s4, c4, r4⟩ := step_lsr (ret := ret) c3 r3.pc (by decide) i2196 (by decide) f12 (by decide)
    obtain ⟨u5, s5, c5, r5⟩ := step_andi (ret := ret) c4 r4.pc (by decide) i2200 f11 (by decide)
    obtain ⟨u6, s6, c6, r6⟩ := step_movz (ret := ret) c5 r5.pc (by decide) i2204 f13 (by decide)
    obtain ⟨u7, s7, c7, r7⟩ := step_lslv (ret := ret) c6 r6.pc (by decide) i2208 f13 (by decide)
    -- the flags word and the values derived from it
    have a2 : u2.readReg64 (.gpr 11#5) = s.mem.read64 (P + 24#64) := r2.val
    have x2_7 : u7.readReg64 (.gpr 2#5) = O := (c7.regs 2#5 f2).trans hx2
    have x12_7 : u7.readReg64 (.gpr 12#5) = idxOf (s.mem.read64 (P + 24#64)) := by
      rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.val, r3.val, r2.val]
    have x11_7 : u7.readReg64 (.gpr 11#5) = rOf (s.mem.read64 (P + 24#64)) := by
      rw [r7.other _ (by decide), r6.other _ (by decide), r5.val, r4.other _ (by decide), r3.val, r2.val]
    have x13_7 : u7.readReg64 (.gpr 13#5) =
        (1#16).zeroExtend 64 <<< ((rOf (s.mem.read64 (P + 24#64))).toNat % 64) := by
      rw [r7.val, r6.val, r6.other _ (by decide), r5.val, r4.other _ (by decide), r3.val, r2.val]
    have hp : (s.mem.read64 (P + 24#64) >>> 8).toNat < 256 := ok.2.1
    have win := addr_within hO hp
    have mem7 : u7.mem = t.mem := by
      rw [r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, j1.mem]
    have hread : u7.mem.canRead (u7.readReg64 (.gpr 2#5) + (u7.readReg64 (.gpr 12#5) <<< 0)) 1 = true := by
      rw [x2_7, x12_7]; exact (c7.keep _).1 (perm _ win).1
    obtain ⟨u8, s8, c8, r8⟩ := step_ldrb_reg (ret := ret) c7 r7.pc (by decide) i2212 f14 (by decide) hread
    obtain ⟨u9, s9, c9, r9⟩ := step_orr32 (ret := ret) c8 r8.pc (by decide) i2216 f14 (by decide)
    have x2_9 : u9.readReg64 (.gpr 2#5) = O := (c9.regs 2#5 f2).trans hx2
    have x12_9 : u9.readReg64 (.gpr 12#5) = idxOf (s.mem.read64 (P + 24#64)) := by
      rw [r9.other _ (by decide), r8.other _ (by decide), x12_7]
    have mem9 : u9.mem = t.mem := by rw [r9.mem, r8.mem, mem7]
    have hwrite : u9.mem.canWrite (u9.readReg64 (.gpr 2#5) + (u9.readReg64 (.gpr 12#5) <<< 0)) 1 = true := by
      rw [(c9.keep _).2, x2_9, x12_9]; exact (perm _ win).2
    have hreg : Within O 32 (u9.readReg64 (.gpr 2#5) + (u9.readReg64 (.gpr 12#5) <<< 0)) := by
      rw [x2_9, x12_9]; exact win
    obtain ⟨u10, s10, c10, p10, m10, g10, _⟩ := step_strb_reg (ret := ret) c9 r9.pc (by decide) i2220 hwrite hreg
    obtain ⟨u11, s11, c11, r11⟩ := step_addi (ret := ret) c10 p10 (by decide) i2224 f9 (by decide)
    obtain ⟨u12, s12, c12, r12⟩ := step_subi (ret := ret) c11 r11.pc (by decide) i2228 f10 (by decide)
    obtain ⟨u13, s13, c13, j13⟩ := step_b (ret := ret) (d := 2184) c12 r12.pc (by decide) i2232 (by decide)
    have x9_13 : u13.readReg64 (.gpr 9#5) = P + 32#64 := by
      rw [j13.regs, r12.other _ (by decide), r11.val, g10, r9.other _ (by decide), r8.other _ (by decide),
        r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
        r3.other _ (by decide), r2.other _ (by decide), j1.regs, h9] <;> rfl
    have x10_13 : u13.readReg64 (.gpr 10#5) = BitVec.ofNat 64 n := by
      rw [j13.regs, r12.val, r11.other _ (by decide), g10, r9.other _ (by decide), r8.other _ (by decide),
        r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
        r3.other _ (by decide), r2.other _ (by decide), j1.regs, h10]
      have e1 : ((1#12 : BitVec 12).zeroExtend 64) = 1#64 := by decide
      rw [e1, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨u, s14, c14, pc14, m14, rest⟩ := ih u13 (P + 32#64) c13 j13.pc x9_13 x10_13 (by omega) ok.2.2
    have x14_9 : u9.readReg64 (.gpr 14#5) = orr32 (u8.readReg64 (.gpr 14#5)) (u8.readReg64 (.gpr 13#5)) u8.pstate := by
      rw [r9.val]; rfl
    have byte9 : (u9.readReg64 (.gpr 14#5)).truncate 8 =
        t.mem.read8 (addrOf O (s.mem.read64 (P + 24#64))) ||| bitOf (s.mem.read64 (P + 24#64)) := by
      rw [x14_9, r8.val, r8.other _ (by decide), x13_7]
      show (orr32 _ _ _).truncate 8 = _
      rw [mem7, x2_7, x12_7]
      exact orrByte_eq _ _ _ (r_lt _)
    have mem10 : u13.mem = orByte t.mem O (s.mem.read64 (P + 24#64)) := by
      rw [j13.mem, r12.mem, r11.mem, m10, mem9, x2_9, x12_9, byte9] <;> rfl
    refine ⟨u, ?_, c14, pc14, ?_, ?_⟩
    · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans (s13.trans s14))))))))))))
      simp only [loopTr]
      simpa only [List.cons_append, List.nil_append, Nat.reduceAdd, x2_7, x12_7, x2_9, x12_9, addrOf] using h
    · rw [m14, mem10] <;> rfl
    · intro j a9 a10 a11 a12 a13 a14
      rw [rest j a9 a10 a11 a12 a13 a14, j13.regs, r12.other _ a10, r11.other _ a9, g10, r9.other _ a14,
        r8.other _ a14, r7.other _ a13, r6.other _ a13, r5.other _ a11, r4.other _ a12, r3.other _ a11,
        r2.other _ a11, j1.regs]

end Ssz.ARM64.ssz_active_fields_word
