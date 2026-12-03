import SszProofs.ARM64.ssz_child_level.Step
import SszProofs.ARM64.ssz_value_level.Lv

/-!
The words of `ssz_child_level` after ENTER and up to the mode test (5276 to
5292): X19 = ctx, X20 = level, X21 = the index (loaded from `index`),
X22 = child, X9 = the mode (`level.mode`).

`s` is the state after ENTER. The registers X9 and X19 to X22 must be free in
`F`, and the two loads must read bytes outside `W`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The events of 5276 to 5292. -/
def proTrace (base S X1 X2 : BitVec 64) : List Event :=
  [pev base 5276 S, pev base 5280 S, aev base 5284 S false (X2 + 0#64), pev base 5288 S,
    aev base 5292 S false (X1 + 0#64)]

/-- The registers after the prologue. -/
structure ProOut (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 5296
  x19 : u.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5)
  x20 : u.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5)
  x21 : u.readReg64 (.gpr 21#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 0#64)
  x22 : u.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 3#5)
  x9 : u.readReg64 (.gpr 9#5) = s.mem.read64 (s.readReg64 (.gpr 1#5) + 0#64)
  other : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 22#5 →
    u.readReg64 (.gpr j) = s.readReg64 (.gpr j)
  mem : u.mem = s.mem

theorem pro (c : Ctx base sha s F W s) (pc : s.pc = base + BitVec.ofNat 64 5276)
    (f9 : F 9 = false) (f19 : F 19 = false) (f20 : F 20 = false) (f21 : F 21 = false) (f22 : F 22 = false)
    (okI : RdOk s W (s.readReg64 (.gpr 2#5) + 0#64)) (okM : RdOk s W (s.readReg64 (.gpr 1#5) + 0#64)) :
    ∃ u, Seg base sha ret s u (proTrace base s.sp (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 2#5))) ∧
      Ctx base sha s F W u ∧ ProOut (base := base) s u := by
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i5276 f19 (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i5280 f20 (by decide)
  have x2_2 : u2.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by
    rw [r2.other _ (by decide), r1.other _ (by decide)]
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 r2.pc (by decide) i5284 f21 (by decide) x2_2 okI
  obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := ret) c3 r3.pc (by decide) i5288 f22 (by decide)
  have x20_4 : u4.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5) := by
    rw [r4.other _ (by decide), r3.other _ (by decide), r2.val, r1.other _ (by decide)]
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret) c4 r4.pc (by decide) i5292 f9 (by decide) x20_4 okM
  refine ⟨u5, ?_, c5, ⟨r5.pc, ?_, ?_, ?_, ?_, r5.val, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans s5)))
    exact h
  · rw [r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.val]
  · rw [r5.other _ (by decide)]; exact x20_4
  · rw [r5.other _ (by decide), r4.other _ (by decide), r3.val]
  · rw [r5.other _ (by decide), r4.val, r3.other _ (by decide), r2.other _ (by decide),
      r1.other _ (by decide)]
  · intro j h9 h19 h20 h21 h22
    rw [r5.other _ h9, r4.other _ h22, r3.other _ h21, r2.other _ h20, r1.other _ h19]
  · rw [r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]

end Ssz.ARM64.ssz_child_level
