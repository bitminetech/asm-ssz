import SszProofs.ARM64.ssz_encode_value.Bound

/-!
The frame of one call of `ssz_encode_value` for the induction step.

- `F18`: the registers `Ctx` fixes: X18 only (a callee keeps X18 to X29; X29 to X28
  are restored from the frame by LEAVE).
- `Wset e W0`: the bytes the call may change: the contract's writable bytes `W0`, and the
  granted stack below the entry SP except the 96 bytes of saved registers of its own
  frame (the child slot at SP + 96 and every callee's frame are in it).
- `enter`: ENTER 48 (0 to 24) from the entry state as a segment, and `Ctx` at the state
  after ENTER, at 28.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.ARM64.ssz_value_level (Ctx)
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def F18 (n : Nat) : Bool := n == 18

theorem f18_kept (j : BitVec 5) (h : F18 j.toNat = true) : KeptR j := by
  left; simpa [F18] using h

/-- The bytes one call may change. -/
def Wset (e : Env) (W0 : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  W0 p ∨ (stack e p ∧ ¬Within (S0 e.state) 96 p)

variable {base sha ret : BitVec 64}

/-- ENTER: the segment to 28 and `Ctx` at the state after ENTER. -/
theorem enter {s0 : State} {W : BitVec 64 → Prop} (ready : EnterReady base sha 3632 144 s0) :
    Seg base sha ret s0 (enterState s0 144) (enterTrace base 3632 s0.sp 144) ∧
      Ctx base sha (enterState s0 144) F18 W (enterState s0 144) ∧
      (enterState s0 144).pc = base + BitVec.ofNat 64 3660 := by
  obtain ⟨_, l7, st7⟩ := enter_run enter_code ready
  obtain ⟨_, pc7, _⟩ := enter_regs s0 144
  refine ⟨enter_seg enter_code ready, Ssz.ARM64.ssz_value_level.Ctx.start l7 st7, ?_⟩
  rw [pc7, ready.pc]; simp only [pc_next]

end Ssz.ARM64.ssz_encode_value
