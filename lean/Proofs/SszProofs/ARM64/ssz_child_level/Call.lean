import SszProofs.ARM64.ssz_child_level.CallValue
import SszProofs.ARM64.ssz_child_level.Step

/-!
The call of `ssz_value_level` in `ssz_child_level` (5484 to 5496): X0 = ctx
(X19), X2 = SP + 96 (the child slot), X3 = child (X22), then the BL. X1 (the
child's `TypeNode`) was set by the mode path. The callee's guarantees come from
its checked run lemma `vrun`, through `call_value` (`Seg.call`).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The BL word at 5496. -/
abbrev blOff : BitVec 64 := 0xfffffffffffffd68#64

/-- The events of 5484 to 5492. -/
def argTrace (base S : BitVec 64) : List Event := [pev base 5484 S, pev base 5488 S, pev base 5492 S]

/-- The state at the BL: the arguments of `ssz_value_level` in place. -/
structure AtBl (base : BitVec 64) (t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 5496
  mem : u.mem = t.mem
  x0 : u.readReg64 (.gpr 0#5) = t.readReg64 (.gpr 19#5)
  x2 : u.readReg64 (.gpr 2#5) = t.sp + 96#64
  x3 : u.readReg64 (.gpr 3#5) = t.readReg64 (.gpr 22#5)
  other : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 2#5 → j ≠ 3#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)

theorem args_run {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5484)
    (f0 : F 0 = false) (f2 : F 2 = false) (f3 : F 3 = false) :
    ∃ u, Seg base sha ret t u (argTrace base s.sp) ∧ Ctx base sha s F W u ∧ AtBl base t u := by
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i5484 f0 (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_addi (ret := ret) c1 r1.pc (by decide) i5488 f2 (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 r2.pc (by decide) i5492 f3 (by decide)
  refine ⟨u3, s1.trans (s2.trans s3), c3, ⟨r3.pc, by rw [r3.mem, r2.mem, r1.mem], ?_, ?_, ?_, ?_⟩⟩
  · rw [r3.other _ (by decide), r2.other _ (by decide), r1.val]
  · rw [r3.other _ (by decide), r2.val]
    show u1.sp + _ = _
    rw [c1.sp, ← c.sp]; rfl
  · rw [r3.val, r2.other _ (by decide), r1.other _ (by decide)]
  · intro j h0 h2 h3
    rw [r3.other _ h3, r2.other _ h2, r1.other _ h0]

/-- The BL and the whole callee: one flat segment of the caller. -/
theorem bl_run {u : State} (c : Ctx base sha s F W u) (pc : u.pc = base + BitVec.ofNat 64 5496)
    (hsha : base + BitVec.ofNat 64 4832 ≠ sha)
    (perm : LvPerm (callState u blOff)) (ok : Ok (callState u blOff)) :
    ∃ f, Seg base sha ret u f (blEv base 5496 u.sp :: trOf base (callState u blOff)) ∧
      VOut base sha (callState u blOff) f (GV (callState u blOff)) ∧
      (callState u blOff).readReg64 (.gpr 30#5) = base + BitVec.ofNat 64 5500 := by
  obtain ⟨f, seg, out, r30⟩ := call_value (r' := ret) c pc (by decide) i5496 (by decide) hsha perm ok
  rw [c.sp] at seg
  rw [← c.sp] at seg
  exact ⟨f, seg, out, r30⟩

end Ssz.ARM64.ssz_child_level
