import SszProofs.ARM64.ssz_hash_tree_root.HStepX

/-!
Step lemmas over `HPlain` for the instruction forms of the `ssz_build_proof` loop that the
Merkle helpers lack: TBNZ on bit 0 (both ways), AND and EOR with an immediate, ORR with
the second register shifted left by 1.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut JumpOut pc_next pc_jump)

set_option maxRecDepth 100000

section
variable (prog : Program) (s : State)

theorem exec_tbnz0 (w : RegWidth) (rt : Reg) (off : BitVec 64) :
    prog.evalInst (.tbz w true rt 0 off) s =
      if (s.readReg64 rt).getLsbD 0 = true then s.setPC (s.pc + off) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc]
  by_cases h : (s.readReg64 rt).getLsbD 0 = true <;> simp [h]

theorem exec_and_imm (rd rn : Reg) (mask : BitVec 64) :
    prog.evalInst (.logicalImm .W64 .AND rd rn mask) s = (s.writeReg64 rd (s.readReg64 rn &&& mask)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg]

theorem exec_eor_imm (rd rn : Reg) (mask : BitVec 64) :
    prog.evalInst (.logicalImm .W64 .EOR rd rn mask) s = (s.writeReg64 rd (s.readReg64 rn ^^^ mask)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg]

theorem exec_orr_lsl1 (rd rn rm : Reg) :
    prog.evalInst (.logicalShift .W64 .ORR rd rn rm .LSL 1) s =
      (s.writeReg64 rd (s.readReg64 rn ||| (s.readReg64 rm <<< 1))).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg]

end

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem hstep_tbnz_taken {t : State} {o d : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : HPlain o)
    (code : instrAt o = some (.tbz w true rt 0 off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (set : (t.readReg64 rt).getLsbD 0 = true) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.tbz w true rt 0 off) t = t.setPC (t.pc + off) := by
    rw [exec_tbnz0, if_pos set]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, hstep_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem hstep_tbnz_next {t : State} {o : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : HPlain o)
    (code : instrAt o = some (.tbz w true rt 0 off)) (clear : (t.readReg64 rt).getLsbD 0 = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.tbz w true rt 0 off) t = t.advancePC := by
    rw [exec_tbnz0, if_neg (by rw [clear]; decide)]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, hstep_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

theorem hstep_andi {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {mask : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : HPlain o)
    (code : instrAt o = some (.logicalImm .W64 .AND (.gpr rd) rn mask)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn &&& mask) :=
  hstep_plainReg c pc ho code rfl (exec_and_imm _ _ _ _ _) rfl hF h31

theorem hstep_eori {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {mask : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : HPlain o)
    (code : instrAt o = some (.logicalImm .W64 .EOR (.gpr rd) rn mask)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn ^^^ mask) :=
  hstep_plainReg c pc ho code rfl (exec_eor_imm _ _ _ _ _) rfl hF h31

theorem hstep_orr1 {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : HPlain o)
    (code : instrAt o = some (.logicalShift .W64 .ORR (.gpr rd) rn rm .LSL 1)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn ||| (t.readReg64 rm <<< 1)) :=
  hstep_plainReg c pc ho code rfl (exec_orr_lsl1 _ _ _ _ _) rfl hF h31

end Ssz.ARM64.ssz_build_proof
