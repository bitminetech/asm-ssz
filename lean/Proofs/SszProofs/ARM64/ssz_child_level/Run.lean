import SszProofs.ARM64.ssz_child_level.CalleeEntry

/-!
The whole call of `ssz_child_level` from the contract entry: `to_bl`, the
callee's read conditions from its contract entry at the BL (`ok_of`,
`lv_perm` of `ssz_value_level`), then `from_bl`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The events of a call from the state at the BL `u`. -/
def trC (base : BitVec 64) (s u : State) : List Event :=
  preTr base s ++ (blEv base 5496 (S0 s) :: Ssz.ARM64.ssz_value_level.trOf base (callState u blOff) ++
    pev base 5500 (S0 s) :: leaveTrace base 5504 (S0 s) 128)

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem hsha_of (adm : Adm e m a) : e.base + BitVec.ofNat 64 4832 ≠ e.sha := by
  intro h
  obtain ⟨p1, p2, p3⟩ := adm.placed
  have ts : textBytes = 10416 := rfl
  have : (e.base + BitVec.ofNat 64 4832).toNat = e.base.toNat + 4832 := toNat_add_small _ _ (by omega)
  rw [h] at this
  omega

/-- The call: the state at the BL, the callee's return state, the return state. -/
theorem run_of (he : entry m a) (adm : Adm e m a) :
    ∃ u f fin, AtCall e u ∧ Walk e.base e.sha (ret e) e.state fin (trC e.base e.state u) ∧
      Ssz.ARM64.ssz_value_level.VOut e.base e.sha (callState u blOff) f
        (Ssz.ARM64.ssz_value_level.GV (callState u blOff)) ∧ fin.mem = f.mem ∧
      fin.sp = e.state.sp ∧ fin.pc = ret e ∧
      (∀ n, 19 ≤ n → n ≤ 30 → fin.readReg64 (x n) = e.state.readReg64 (x n)) ∧
      fin.readReg64 (x 18) = e.state.readReg64 (x 18) ∧ fin.readReg64 (x 0) = 0#64 := by
  have E := mentry he adm
  obtain ⟨u, seg, c, pc, hm, h0, h1, h2, h3⟩ := to_bl (ret := ret e) E
  have at_ : AtCall e u := ⟨c, pc, hm, h0, h1, h2, h3⟩
  have adm' := callee_adm he adm at_
  have he' := (callee_frame he adm).1
  have ok := Ssz.ARM64.ssz_value_level.ok_of he' adm'
  have perm := Ssz.ARM64.ssz_value_level.lv_perm he' adm'
  obtain ⟨f, fin, w, out, fm, fsp, fpc, fregs, f18, f0⟩ := from_bl E c pc h3 (hsha_of adm) perm ok
  refine ⟨u, f, fin, at_, ?_, out, fm, fsp, fpc, fregs, f18, f0⟩
  have h := seg.walk w
  exact h

end

end Ssz.ARM64.ssz_child_level
