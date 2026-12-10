import SszProofs.ARM64.ssz_hash_tree_root.HStep4
import SszProofs.ARM64.Bridge
import SszProofs.ARM64.ssz_value_level.Exec

/-!
Traced steps of the saturating add of `ssz_build_proof` (`adds rd, rn, rm` then
`csinv rd, rd, xzr, lo`): the value is `min (x + y) (2^64 - 1)`.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut pc_next)

set_option maxRecDepth 100000

section
variable (prog : Program) (s : State)

theorem exec_adds_reg (rd rn rm : Reg) :
    prog.evalInst (.addSubShift .W64 .ADDS rd rn rm .LSL 0) s =
      ((s.writeReg64 rd (s.readReg64 rn + s.readReg64 rm)).setPState
        (addFlags (s.readReg64 rn) (s.readReg64 rm))).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, addWithCarry64_add, addFlags]

theorem exec_csinv_cc (rd rn : Reg) :
    prog.evalInst (.condSelect .W64 .CSINV rd rn .xzr .CC) s =
      (s.writeReg64 rd (if s.pstate.c = false then s.readReg64 rn else 0xffffffffffffffff#64)).advancePC := by
  by_cases h : s.pstate.c = false <;>
    simp [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, State.readReg, State.writeReg,
      State.readReg64, h]

end

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem hstep_adds {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : HPlain o)
    (code : instrAt o = some (.addSubShift .W64 .ADDS (.gpr rd) rn rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      SubsOut base o t u rd (t.readReg64 rn + t.readReg64 rm) (addFlags (t.readReg64 rn) (t.readReg64 rm)) := by
  have h := hseg_one (ret := ret) c pc ho code rfl
  rw [exec_adds_reg, plain_event _ c pc rfl] at h
  refine ⟨_, h, ?_, ?_⟩
  · have cw := ctx_write c rd (t.readReg64 rn + t.readReg64 rm) hF h31
    exact cw.regsOnly rfl rfl rfl (fun j _ => rfl)
  · refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · show (t.writeReg64 (.gpr rd) (t.readReg64 rn + t.readReg64 rm)).pc + 4#64 = _
      rw [pc_writeReg64, pc, pc_next]
    · show (t.writeReg64 (.gpr rd) (t.readReg64 rn + t.readReg64 rm)).readReg64 (.gpr rd) = _
      rw [read_write_eq _ _ _ h31]
    · intro j hj
      show (t.writeReg64 (.gpr rd) (t.readReg64 rn + t.readReg64 rm)).readReg64 (.gpr j) = _
      rw [read_write_ne _ _ _ _ h31 hj]

theorem hstep_csinv {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : HPlain o)
    (code : instrAt o = some (.condSelect .W64 .CSINV (.gpr rd) rn .xzr .CC)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (if t.pstate.c = false then t.readReg64 rn else 0xffffffffffffffff#64) :=
  hstep_plainReg c pc ho code rfl (exec_csinv_cc _ _ _ _) rfl hF h31

theorem addFlags_c (a b : BitVec 64) : (addFlags a b).c = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold addFlags AddWithCarry64
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.msb_eq_decide]
  apply decide_eq_decide.mpr
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
  have : (0#65).toNat = 0 := rfl
  omega

/-- The saturating add: `adds` then `csinv ..., lo` leaves `min (x + y) (2^64 - 1)`. -/
theorem sat_val (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if (addFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).c = false then BitVec.ofNat 64 x + BitVec.ofNat 64 y
      else 0xffffffffffffffff#64) = BitVec.ofNat 64 (min (x + y) (2 ^ 64 - 1)) := by
  rw [addFlags_c, Ssz.ARM64.Bridge.toNat_ofNat_lt hx, Ssz.ARM64.Bridge.toNat_ofNat_lt hy]
  by_cases h : 2 ^ 64 ≤ x + y
  · have hd : decide (2 ^ 64 ≤ x + y) = true := decide_eq_true h
    rw [hd, if_neg (by decide), Nat.min_eq_right (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [Ssz.ARM64.Bridge.toNat_ofNat_lt (by omega)]; rfl
  · have hd : decide (2 ^ 64 ≤ x + y) = false := decide_eq_false h
    rw [hd, if_pos rfl, Nat.min_eq_left (by omega), ← BitVec.ofNat_add]

end Ssz.ARM64.MerkleRec
