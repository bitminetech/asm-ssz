import SszProofs.ARM64.ssz_build_proof.Slot

/-!
`ssz_build_proof` after `ssz_value_level` (7440 to 7456): X28 := scratch + 256 (the work),
the work's size field := `scratch.size − 256`, X27 := 0 (`used`), up to label 31 (7460).
Machine level.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The work area. -/
abbrev wA (s : State) : BitVec 64 := rS s + (0x100#12 : BitVec 12).zeroExtend 64

def workTr (base : BitVec 64) (s : State) : List Event :=
  [pev base 7440 (S0 s), aev base 7444 (S0 s) false (rS s + 0#64), pev base 7448 (S0 s),
   aev base 7452 (S0 s) true (wA s + 0#64), pev base 7456 (S0 s)]

/-- The state at label 31 of the first level. -/
structure WorkOut (base : BitVec 64) (s f u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 7460
  mem : u.mem = f.mem.write64 (wA s + 0#64) (f.mem.read64 (rS s + 0#64) - (0x100#12 : BitVec 12).zeroExtend 64)
  sp : u.sp = f.sp
  x27 : u.readReg64 (.gpr 27#5) = 0#64
  x28 : u.readReg64 (.gpr 28#5) = wA s
  kept : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 27#5 → j ≠ 28#5 → u.readReg64 (.gpr j) = f.readReg64 (.gpr j)
  pstate : u.pstate = f.pstate

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem work_steps {f : State} (c : Ctx base sha (s0 s) F18 W f) (pc : f.pc = base + BitVec.ofNat 64 7440)
    (x23 : f.readReg64 (.gpr 23#5) = rS s)
    (rd : f.mem.canRead (rS s + 0#64) 8 = true) (wr : f.mem.canWrite (wA s + 0#64) 8 = true)
    (region : ∀ p, Within (wA s + 0#64) 8 p → W p) :
    ∃ u, Seg base sha ret f u (workTr base s) ∧ Ctx base sha (s0 s) F18 W u ∧ WorkOut base s f u := by
  obtain ⟨u1, s1, c1, r1⟩ := hstep_addi (ret := ret) c pc (by decide) i7440 (by decide) (by decide)
  have x28 : u1.readReg64 (.gpr 28#5) = wA s := by rw [r1.val, x23]
  have x23_1 : u1.readReg64 (.gpr 23#5) = rS s := by rw [r1.other 23#5 (by decide), x23]
  obtain ⟨u2, s2, c2, r2⟩ := hstep_ldr (ret := ret) c1 r1.pc (by decide) i7444 (by decide) (by decide)
    (by rw [x23_1, r1.mem]; exact rd)
  rw [x23_1] at s2 r2
  obtain ⟨u3, s3, c3, r3⟩ := hstep_subi (ret := ret) c2 r2.pc (by decide) i7448 (by decide) (by decide)
  have x28_3 : u3.readReg64 (.gpr 28#5) = wA s := by rw [r3.other 28#5 (by decide), r2.other 28#5 (by decide), x28]
  obtain ⟨u4, s4, c4, pc4, m4, g4, ps4⟩ := hstep_str (ret := ret) c3 r3.pc (by decide) i7452
    (by rw [x28_3, r3.mem, r2.mem, r1.mem]; exact wr) (fun p hp => by rw [x28_3] at hp; exact region p hp)
  rw [x28_3] at s4
  rw [x28_3, r3.val, r2.val, r1.mem] at m4
  rw [r3.mem, r2.mem, r1.mem] at m4
  obtain ⟨u5, s5, c5, r5⟩ := hstep_movz (ret := ret) c4 pc4 (by decide) i7456 (by decide) (by decide)
  have k4 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 28#5 → u4.readReg64 (.gpr j) = f.readReg64 (.gpr j) := by
    intro j h9 h28
    rw [g4, r3.other j h9, r2.other j h9, r1.other j h28]
  refine ⟨u5, ?_, c5, ⟨r5.pc, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans s5)))
    simp only [workTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r5.mem, m4]
  · rw [c5.sp, c.sp]
  · rw [r5.val]; rfl
  · rw [r5.other 28#5 (by decide), g4, x28_3]
  · intro j h9 h27 h28
    rw [r5.other j h27, k4 j h9 h28]
  · rw [r5.pstate, ps4, r3.pstate, r2.pstate, r1.pstate]

end Ssz.ARM64.ssz_build_proof
