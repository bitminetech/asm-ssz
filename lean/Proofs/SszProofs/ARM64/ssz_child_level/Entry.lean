import SszProofs.ARM64.ssz_child_level.Tail
import SszProofs.ARM64.ssz_value_level.Equal
import SszReference.Contract.ssz_child_level

/-!
The ARM64 `Machine` of `ssz_child_level` and the first translation of the
contract entry with `Admissible`: the argument registers, the frame of ENTER in
the caller's stack grant, and the loads of the call, which read the contract
memory (`rd0`).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Argument registers in ABI order. -/
def argList (a : Args) : List Nat := [a.ctx, a.level, a.index, a.child]

/-- The ARM64 machine of `ssz_child_level`: text offset 5248. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 5248 argList

abbrev Adm (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : Prop :=
  Admissible 5248 (argList a) 128 (readable m a) (writable m a) e m

theorem adm_of {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (h : machine.admissible e m a) : Adm e m a := h

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem reg0 (adm : Adm e m a) : e.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx :=
  adm.argRegs 0 (by simp [argList])
theorem reg1 (adm : Adm e m a) : e.state.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level :=
  adm.argRegs 1 (by simp [argList])
theorem reg2 (adm : Adm e m a) : e.state.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.index :=
  adm.argRegs 2 (by simp [argList])
theorem reg3 (adm : Adm e m a) : e.state.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.child :=
  adm.argRegs 3 (by simp [argList])

theorem cC_eq (adm : Adm e m a) : cC e.state = BitVec.ofNat 64 a.ctx := by
  exact (s0_reg _ _ (by decide)).trans (reg0 adm)
theorem cL_eq (adm : Adm e m a) : cL e.state = BitVec.ofNat 64 a.level := by
  exact (s0_reg _ _ (by decide)).trans (reg1 adm)
theorem cX_eq (adm : Adm e m a) : cX e.state = BitVec.ofNat 64 a.index := by
  exact (s0_reg _ _ (by decide)).trans (reg2 adm)
theorem cH_eq (adm : Adm e m a) : cH e.state = BitVec.ofNat 64 a.child := by
  exact (s0_reg _ _ (by decide)).trans (reg3 adm)

theorem room (adm : Adm e m a) : 128 ≤ e.state.sp.toNat := by
  have := adm.stackRoom; omega

theorem S0_toNat (adm : Adm e m a) : (S0 e.state).toNat = e.state.sp.toNat - 128 := by
  have r := room adm
  rw [S0_eq]
  have : e.state.sp + (0 - BitVec.ofNat 64 128) = e.state.sp - BitVec.ofNat 64 128 := by
    simp [BitVec.sub_eq_add_neg]
  rw [this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp

/-- A byte within `k` bytes at `S0 + c` with `c + k ≤ 128` is a stack byte. -/
theorem frame_stack (adm : Adm e m a) {c k : Nat} (hck : c + k ≤ 128) {p : BitVec 64}
    (h : Within (S0 e.state + BitVec.ofNat 64 c) k p) : stack e p := by
  have r := room adm
  have hS := S0_toNat adm
  have hsp := e.state.sp.isLt
  have ha : (S0 e.state + BitVec.ofNat 64 c).toNat = e.state.sp.toNat - 128 + c := by
    rw [BitVec.toNat_add, hS, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold Within at h
  rw [BitVec.toNat_sub, ha] at h
  unfold stack
  rw [adm.stackBytes]
  have := p.isLt
  omega

theorem frame_stack0 (adm : Adm e m a) {k : Nat} (hk : k ≤ 128) {p : BitVec 64}
    (h : Within (S0 e.state) k p) : stack e p :=
  frame_stack adm (c := 0) (show 0 + k ≤ 128 by omega) (by rw [BitVec.add_zero]; exact h)

/-- Bytes of the contract are not stack bytes. -/
theorem notStack (adm : Adm e m a) {p : BitVec 64} (h : readable m a p ∨ writable m a p) : ¬stack e p := by
  intro hs
  obtain ⟨_, hr, hw⟩ := adm.stackApart p hs
  rcases h with h | h
  · exact hr h
  · exact hw h

/-- The memory after ENTER outside the frame is the contract memory. -/
theorem m0_byte (adm : Adm e m a) {p : BitVec 64} (h : ¬stack e p) : (m0 e.state).read8 p = m p := by
  rw [m0_eq, enter_outside, adm.memory]
  intro hw
  rw [← S0_eq] at hw
  exact h (frame_stack0 adm (by omega) hw)

/-- A load of 8 contract bytes after ENTER. -/
theorem rd0 (adm : Adm e m a) {A : Nat} (hA : A + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within A 8 p → readable m a p ∨ writable m a p) :
    (m0 e.state).read64 (BitVec.ofNat 64 A) = BitVec.ofNat 64 (u64At m A) := by
  have : (m0 e.state).read64 (BitVec.ofNat 64 A) = e.state.mem.read64 (BitVec.ofNat 64 A) := by
    apply read64_congr
    intro i hi
    rw [m0_byte adm (notStack adm (h _ (within_offset_nat hA hi))), adm.memory]
  rw [this]; exact read64_u64At m _ adm.memory A

/-- `RdOk` after ENTER of 8 readable contract bytes outside a set `V`. -/
theorem rdok0 (adm : Adm e m a) {A : Nat} (hA : A + 8 ≤ 2 ^ 64) {V : BitVec 64 → Prop}
    (h : ∀ p, Ssz.Layout.Within A 8 p → readable m a p) (hV : ∀ p, Ssz.Layout.Within A 8 p → ¬V p) :
    RdOk (s0 e.state) V (BitVec.ofNat 64 A) := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · have := enter_canRead e.state.mem (e.state.sp + (0 - BitVec.ofNat 64 128)) (fun n => e.state.readReg64 (x n))
      _ 1 (adm.readPerm _ (h _ (within_offset_nat hA hi)))
    rw [← m0_eq] at this; exact this
  · rw [within_nat_iff hA] at hp; exact hV p hp

end

end Ssz.ARM64.ssz_child_level
