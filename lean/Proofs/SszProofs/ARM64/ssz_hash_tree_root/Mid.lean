import SszProofs.ARM64.ssz_hash_tree_root.Setup

/-!
`ssz_hash_tree_root` between its two calls (2460 to 2488): X25 := scratch + 256, the
work's size field := `scratch.size − 256`, and the arguments of `ssz_level_root`.
Machine level.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The work area. -/
abbrev wA (s : State) : BitVec 64 := rS s + (0x100#12 : BitVec 12).zeroExtend 64
/-- The level. -/
abbrev lA (s : State) : BitVec 64 := rS s + (0x0a0#12 : BitVec 12).zeroExtend 64

def midTr (base : BitVec 64) (s : State) : List Event :=
  [pev base 2460 (S0 s), aev base 2464 (S0 s) false (rS s + 0#64), pev base 2468 (S0 s),
   aev base 2472 (S0 s) true (wA s + 0#64), pev base 2476 (S0 s), pev base 2480 (S0 s), pev base 2484 (S0 s),
   pev base 2488 (S0 s)]

/-- The state at the BL to `ssz_level_root`. -/
structure MidOut (base : BitVec 64) (s f u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 2492
  mem : u.mem = f.mem.write64 (wA s + 0#64) (f.mem.read64 (rS s + 0#64) - (0x100#12 : BitVec 12).zeroExtend 64)
  sp : u.sp = f.sp
  x0 : u.readReg64 (.gpr 0#5) = cA s
  x1 : u.readReg64 (.gpr 1#5) = lA s
  x2 : u.readReg64 (.gpr 2#5) = wA s
  x3 : u.readReg64 (.gpr 3#5) = rR s

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem mid_steps {f : State} (c : Ctx base sha (s0 s) F18 W f) (pc : f.pc = base + BitVec.ofNat 64 2460)
    (x19 : f.readReg64 (.gpr 19#5) = cA s) (x22 : f.readReg64 (.gpr 22#5) = rR s)
    (x23 : f.readReg64 (.gpr 23#5) = rS s) (x24 : f.readReg64 (.gpr 24#5) = lA s)
    (rd : f.mem.canRead (rS s + 0#64) 8 = true) (wr : f.mem.canWrite (wA s + 0#64) 8 = true)
    (region : ∀ p, Within (wA s + 0#64) 8 p → W p) :
    ∃ u, Seg base sha ret f u (midTr base s) ∧ Ctx base sha (s0 s) F18 W u ∧ MidOut base s f u := by
  obtain ⟨u1, s1, c1, r1⟩ := hstep_addi (ret := ret) c pc (by decide) i2460 (by decide) (by decide)
  have x25 : u1.readReg64 (.gpr 25#5) = wA s := by rw [r1.val, x23]
  have x23_1 : u1.readReg64 (.gpr 23#5) = rS s := by rw [r1.other 23#5 (by decide), x23]
  obtain ⟨u2, s2, c2, r2⟩ := hstep_ldr (ret := ret) c1 r1.pc (by decide) i2464 (by decide) (by decide)
    (by rw [x23_1, r1.mem]; exact rd)
  rw [x23_1] at s2 r2
  obtain ⟨u3, s3, c3, r3⟩ := hstep_subi (ret := ret) c2 r2.pc (by decide) i2468 (by decide) (by decide)
  have x25_3 : u3.readReg64 (.gpr 25#5) = wA s := by rw [r3.other 25#5 (by decide), r2.other 25#5 (by decide), x25]
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := hstep_str (ret := ret) c3 r3.pc (by decide) i2472
    (by rw [x25_3, r3.mem, r2.mem, r1.mem]; exact wr) (fun p hp => by rw [x25_3] at hp; exact region p hp)
  rw [x25_3] at s4
  rw [x25_3, r3.val, r2.val, r1.mem] at m4
  rw [r3.mem, r2.mem, r1.mem] at m4
  obtain ⟨u5, s5, c5, r5⟩ := hstep_mov (ret := ret) c4 pc4 (by decide) i2476 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := hstep_mov (ret := ret) c5 r5.pc (by decide) i2480 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := hstep_mov (ret := ret) c6 r6.pc (by decide) i2484 (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := hstep_mov (ret := ret) c7 r7.pc (by decide) i2488 (by decide) (by decide)
  have k4 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 25#5 → u4.readReg64 (.gpr j) = f.readReg64 (.gpr j) := by
    intro j h9 h25
    rw [g4, r3.other j h9, r2.other j h9, r1.other j h25]
  refine ⟨u8, ?_, c8, ⟨r8.pc, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
    simp only [midTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r8.mem, r7.mem, r6.mem, r5.mem, m4]
  · rw [c8.sp, c.sp]
  · rw [r8.other 0#5 (by decide), r7.other 0#5 (by decide), r6.other 0#5 (by decide), r5.val,
      k4 19#5 (by decide) (by decide), x19]
  · rw [r8.other 1#5 (by decide), r7.other 1#5 (by decide), r6.val, r5.other 24#5 (by decide),
      k4 24#5 (by decide) (by decide), x24]
  · rw [r8.other 2#5 (by decide), r7.val, r6.other 25#5 (by decide), r5.other 25#5 (by decide), g4, x25_3]
  · rw [r8.val, r7.other 22#5 (by decide), r6.other 22#5 (by decide), r5.other 22#5 (by decide),
      k4 22#5 (by decide) (by decide), x22]

end Ssz.ARM64.ssz_hash_tree_root
