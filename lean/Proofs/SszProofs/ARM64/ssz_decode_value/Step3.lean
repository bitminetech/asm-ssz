import SszProofs.ARM64.ssz_decode_value.Step2

/-!
The instruction forms of `ssz_decode_value` that `Step` and `Step2` do not cover, one
traced step each over `ssz_value_level.Ctx`:

- branches: `cbnz` and `cbz` at either width (`step_cbnz_taken`, `step_cbnz_next`,
  `step_cbzw_taken`, `step_cbzw_next`), `tbnz` (`step_tbnz_taken`, `step_tbnz_next`);
- loads: `ldrb` at an offset (`step_ldrb_off`), `ldr w` at an offset (`step_ldrw_off`),
  `ldr w` at a register offset (`step_ldrw_reg`);
- 32 bit forms: `cmp w, #imm` (`step_cmpi32`), `sub w` (`step_sub32`), `clz w`
  (`step_clz32`), `lsrv w` (`step_lsrv32`), `bic w` (`step_bic32`);
- 64 bit forms: `and #imm` (`step_andi`), `tst #imm` (`step_tst`), `lsl` as `UBFM`
  (`step_lslb`), `udiv` (`step_udiv`), `msub` (`step_msub`);
- flag facts: `hi32_iff` (the `HI` test after `cmp w, #imm`).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut pc_next pc_jump subFlags)
open Ssz.ARM64.ssz_value_level (Ctx pev aev plain_event)

set_option maxRecDepth 100000

/-! ## The successor states -/

section
variable (prog : Program) (s : State)

theorem ex_cbnz (w : RegWidth) (rt : Reg) (off : BitVec 64) :
    prog.evalInst (.cbz w true rt off) s =
      if s.readReg w rt = 0#64 then s.advancePC else s.setPC (s.pc + off) := by
  simp only [Program.evalInst, execInstWithSvc]
  by_cases h : s.readReg w rt = 0#64 <;> simp [h]

theorem ex_cbzw (w : RegWidth) (rt : Reg) (off : BitVec 64) :
    prog.evalInst (.cbz w false rt off) s =
      if s.readReg w rt = 0#64 then s.setPC (s.pc + off) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc]
  by_cases h : s.readReg w rt = 0#64 <;> simp [h]

theorem ex_tbnz (w : RegWidth) (rt : Reg) (k : Nat) (off : BitVec 64) :
    prog.evalInst (.tbz w true rt k off) s =
      if (s.readReg64 rt).getLsbD k = true then s.setPC (s.pc + off) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc]
  by_cases h : (s.readReg64 rt).getLsbD k = true <;> simp [h]

theorem ex_ldrb_off (rt n : BitVec 5) (off : BitVec 64) (r : s.mem.canRead (s.readReg64 (.gpr n) + off) 1 = true) :
    prog.evalInst (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr n) off)) s =
      (s.writeReg64 (.gpr rt) ((s.mem.read8 (s.readReg64 (.gpr n) + off)).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, r, Bool.not_true, Bool.false_eq_true, ite_false, Memory.readSized, State.writeReg,
    checkRegSPAligned, Ssz.ARM64.ssz_encode_value.trunc32_byte]

theorem trunc32_word (b : BitVec 32) : (((b.zeroExtend 64).truncate 32).zeroExtend 64 : BitVec 64) = b.zeroExtend 64 := by
  bv_omega

theorem ex_ldrw_off (rt n : BitVec 5) (off : BitVec 64) (r : s.mem.canRead (s.readReg64 (.gpr n) + off) 4 = true) :
    prog.evalInst (.ldr .W32 .W32 false (.gpr rt) (.Offset (.gpr n) off)) s =
      (s.writeReg64 (.gpr rt) ((s.mem.read32 (s.readReg64 (.gpr n) + off)).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, r, Bool.not_true, Bool.false_eq_true, ite_false, Memory.readSized, State.writeReg,
    checkRegSPAligned, trunc32_word]

theorem ex_ldrw_reg (rt n k : BitVec 5) (amount : Nat)
    (r : s.mem.canRead (s.readReg64 (.gpr n) + (s.readReg64 (.gpr k) <<< amount)) 4 = true) :
    prog.evalInst (.ldr .W32 .W32 false (.gpr rt) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)) s =
      (s.writeReg64 (.gpr rt)
        ((s.mem.read32 (s.readReg64 (.gpr n) + (s.readReg64 (.gpr k) <<< amount))).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    extendVal, MemWidth.bytes, r, Bool.not_true, Bool.false_eq_true, ite_false, Memory.readSized, State.writeReg,
    checkRegSPAligned, trunc32_word]

/-- The flags of `cmp w, #imm`. -/
def flags32 (x : BitVec 64) (imm : BitVec 12) : PState :=
  (AddWithCarry32 (((x.truncate 32).zeroExtend 64 : BitVec 64).truncate 32)
    (~~~((imm.zeroExtend 64 : BitVec 64).truncate 32)) true).2

theorem ex_cmpi32 (rn : Reg) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W32 .SUBS .xzr rn imm false) s =
      ((s.writeReg64 .xzr ((AddWithCarry32 (((s.readReg64 rn).truncate 32).zeroExtend 64 |>.truncate 32)
        (~~~((imm.zeroExtend 64 : BitVec 64).truncate 32)) true).1.zeroExtend 64 |>.truncate 32 |>.zeroExtend 64)).setPState
        (flags32 (s.readReg64 rn) imm)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg32,
    State.writeReg, flags32, Bool.false_eq_true, ite_false, ite_true]

theorem ex_sub32 (rd rn rm : Reg) :
    prog.evalInst (.addSubShift .W32 .SUB rd rn rm .LSL 0) s =
      (s.writeReg .W32 rd ((AddWithCarry32 ((s.readReg .W32 rn).truncate 32)
        (~~~((shiftVal .W32 (s.readReg .W32 rm) .LSL 0).truncate 32)) true).1.zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, ite_true, Bool.false_eq_true,
    ite_false]

theorem ex_clz32 (rd rn : Reg) :
    prog.evalInst (.dataProc1 .W32 .CLZ rd rn) s =
      (s.writeReg .W32 rd (BitVec.ofNat 64 (countLeadingZeros ((s.readReg .W32 rn).truncate 32)))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc1]

theorem ex_lsrv32 (rd rn rm : Reg) :
    prog.evalInst (.dataProc2 .W32 .LSRV rd rn rm) s =
      (s.writeReg .W32 rd ((shift32 ((s.readReg .W32 rn).truncate 32) .LSR
        ((s.readReg .W32 rm).truncate 32).toNat).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc2]

theorem ex_bic32 (rd rn rm : Reg) :
    prog.evalInst (.logicalShift .W32 .BIC rd rn rm .LSL 0) s =
      (s.writeReg .W32 rd (evalLogical .W32 .BIC (s.readReg .W32 rn) (shiftVal .W32 (s.readReg .W32 rm) .LSL 0)
        s.pstate).1).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLogicalShift]
  rfl

theorem ex_andi (rd rn : Reg) (mask : BitVec 64) :
    prog.evalInst (.logicalImm .W64 .AND rd rn mask) s =
      (s.writeReg64 rd (s.readReg64 rn &&& mask)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg,
    Bool.false_eq_true, ite_false]

theorem ex_lslb (rd rn : Reg) (k : Nat) (hk : 0 < k) (hk' : k < 64) :
    prog.evalInst (.bitfield .W64 .UBFM rd rn (64 - k) (63 - k)) s =
      (s.writeReg64 rd (s.readReg64 rn <<< k)).advancePC := by
  have h : evalBitfield .W64 .UBFM (s.readReg64 rd) (s.readReg64 rn) (64 - k) (63 - k) = s.readReg64 rn <<< k := by
    simp only [evalBitfield, Nat.mod_eq_of_lt (show 64 - k < 64 by omega),
      Nat.mod_eq_of_lt (show 63 - k < 64 by omega)]
    simp (config := { decide := true }) [show 63 - k + 1 ≠ 64 by omega, show 63 - k < 64 - k by omega,
      show 63 - k + 1 = 64 - k by omega, show 64 - (64 - k) = k by omega]
    intro h; omega
  simp only [Program.evalInst, execInstWithSvc, execBitfield, State.readReg, State.writeReg, h]

theorem ex_udiv (rd rn rm : Reg) :
    prog.evalInst (.dataProc2 .W64 .UDIV rd rn rm) s =
      (s.writeReg64 rd (if s.readReg64 rm = 0#64 then 0#64 else s.readReg64 rn / s.readReg64 rm)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc2, State.readReg, State.writeReg]
  by_cases h : s.readReg64 rm = 0#64 <;> simp [h]

theorem ex_msub (rd rn rm ra : Reg) :
    prog.evalInst (.dataProc3 .W64 .MSUB rd rn rm ra) s =
      (s.writeReg64 rd (s.readReg64 ra - s.readReg64 rn * s.readReg64 rm)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg]

/-- `cmp rn, rm, lsr #k`. -/
theorem ex_cmp_lsr (rn rm : Reg) (k : Nat) (hk : k < 64) :
    prog.evalInst (.addSubShift .W64 .SUBS .xzr rn rm .LSR k) s =
      ((s.writeReg64 .xzr (s.readReg64 rn - (s.readReg64 rm >>> k))).setPState
        (subFlags (s.readReg64 rn) (s.readReg64 rm >>> k))).advancePC := by
  simp (config := { decide := true }) [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, addWithCarry64_sub, subFlags, Nat.mod_eq_of_lt hk]

/-- The flags of `tst rn, #mask`. -/
def tstFlags (v : BitVec 64) : PState := { n := v.msb, z := v == 0#64, c := false, v := false }

theorem ex_tst (rn : Reg) (mask : BitVec 64) :
    prog.evalInst (.logicalImm .W64 .ANDS .xzr rn mask) s =
      ((s.writeReg64 .xzr (s.readReg64 rn &&& mask)).setPState (tstFlags (s.readReg64 rn &&& mask))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg, if_true,
    tstFlags]

end

/-! ## Flag facts -/

/-- After `cmp w, #imm` on a value below 2^32, `HI` holds iff the value is above `imm`. -/
theorem hi32_iff (x : BitVec 64) (imm : BitVec 12) (hx : x.toNat < 2 ^ 32) :
    ConditionHolds .HI (flags32 x imm) = decide (imm.toNat < x.toNat) := by
  have hi := imm.isLt
  simp only [ConditionHolds, flags32, AddWithCarry32, ite_true, BitVec.msb_eq_decide]
  have hu : (1#33 + ((~~~((imm.zeroExtend 64 : BitVec 64).truncate 32)).zeroExtend 33 +
      (((x.truncate 32).zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 33)).toNat =
      2 ^ 32 + x.toNat - imm.toNat := by
    simp only [BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not,
      BitVec.toNat_ofNat]
    omega
  have hz : ((BitVec.truncate 32 (1#33 + ((~~~((imm.zeroExtend 64 : BitVec 64).truncate 32)).zeroExtend 33 +
      (((x.truncate 32).zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 33))) == 0#32) =
      decide (x.toNat = imm.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    rw [← BitVec.toNat_inj, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hu]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [hz, hu]
  by_cases h1 : imm.toNat < x.toNat
  · simp only [h1, decide_true]; simp; omega
  · simp only [h1, decide_false]; by_cases h2 : x.toNat = imm.toNat
    · simp [h2]
    · simp [h2]; omega

/-! ## Steps -/

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem step_cbnz_taken {t : State} {o d : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.cbz w true rt off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (nz : t.readReg w rt ≠ 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.cbz w true rt off) t = t.setPC (t.pc + off) := by
    rw [ex_cbnz, if_neg nz]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_cbnz_next {t : State} {o : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.cbz w true rt off)) (zero : t.readReg w rt = 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.cbz w true rt off) t = t.advancePC := by
    rw [ex_cbnz, if_pos zero]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

theorem step_cbzw_taken {t : State} {o d : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.cbz w false rt off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (zero : t.readReg w rt = 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.cbz w false rt off) t = t.setPC (t.pc + off) := by
    rw [ex_cbzw, if_pos zero]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_cbzw_next {t : State} {o : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.cbz w false rt off)) (nz : t.readReg w rt ≠ 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.cbz w false rt off) t = t.advancePC := by
    rw [ex_cbzw, if_neg nz]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

theorem step_tbnz_taken {t : State} {o d k : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.tbz w true rt k off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (set : (t.readReg64 rt).getLsbD k = true) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.tbz w true rt k off) t = t.setPC (t.pc + off) := by
    rw [ex_tbnz, if_pos set]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_tbnz_next {t : State} {o k : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.tbz w true rt k off)) (clear : (t.readReg64 rt).getLsbD k = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.tbz w true rt k off) t = t.advancePC := by
    rw [ex_tbnz, if_neg (by rw [clear]; decide)]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

theorem step_ldrb_off {t : State} {o : Nat} {rd n : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W32 .B8 false (.gpr rd) (.Offset (.gpr n) off))) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) (readable : t.mem.canRead (t.readReg64 (.gpr n) + off) 1 = true) :
    ∃ u, Seg base sha ret t u [bev base o s.sp false (t.readReg64 (.gpr n) + off) 1] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd ((t.mem.read8 (t.readReg64 (.gpr n) + off)).zeroExtend 64) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (ex_ldrb_off _ _ _ _ _ readable) hF h31
  have ev : mkEvent sha (.ldr .W32 .B8 false (.gpr rd) (.Offset (.gpr n) off)) t =
      bev base o s.sp false (t.readReg64 (.gpr n) + off) 1 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, bev, pc, c.sp, MemWidth.bytes]
  rw [ev] at h
  exact ⟨u, h, cu, r⟩

theorem step_ldrw_off {t : State} {o : Nat} {rd n : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W32 .W32 false (.gpr rd) (.Offset (.gpr n) off))) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) (readable : t.mem.canRead (t.readReg64 (.gpr n) + off) 4 = true) :
    ∃ u, Seg base sha ret t u [bev base o s.sp false (t.readReg64 (.gpr n) + off) 4] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd ((t.mem.read32 (t.readReg64 (.gpr n) + off)).zeroExtend 64) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (ex_ldrw_off _ _ _ _ _ readable) hF h31
  have ev : mkEvent sha (.ldr .W32 .W32 false (.gpr rd) (.Offset (.gpr n) off)) t =
      bev base o s.sp false (t.readReg64 (.gpr n) + off) 4 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, bev, pc, c.sp, MemWidth.bytes]
  rw [ev] at h
  exact ⟨u, h, cu, r⟩

theorem step_ldrw_reg {t : State} {o : Nat} {rd n k : BitVec 5} {amount : Nat}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W32 .W32 false (.gpr rd) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)))
    (hF : F rd.toNat = false) (h31 : rd ≠ 31#5)
    (readable : t.mem.canRead (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) 4 = true) :
    ∃ u, Seg base sha ret t u [bev base o s.sp false (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) 4] ∧
      Ctx base sha s F W u ∧
      RegOut base o t u rd ((t.mem.read32 (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount))).zeroExtend 64) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (ex_ldrw_reg _ _ _ _ _ _ readable) hF h31
  have ev : mkEvent sha (.ldr .W32 .W32 false (.gpr rd) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)) t =
      bev base o s.sp false (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) 4 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, extendVal, bev, pc, c.sp,
      MemWidth.bytes]
  rw [ev] at h
  exact ⟨u, h, cu, r⟩

theorem step_cmpi32 {t : State} {o : Nat} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubImm .W32 .SUBS .xzr rn imm false)) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      FlagOut base o t u (flags32 (t.readReg64 rn) imm) :=
  step_flags c pc ho code rfl (ex_cmpi32 _ _ _ _) rfl

theorem step_tst {t : State} {o : Nat} {rn : Reg} {mask : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalImm .W64 .ANDS .xzr rn mask)) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      FlagOut base o t u (tstFlags (t.readReg64 rn &&& mask)) :=
  step_flags c pc ho code rfl (ex_tst _ _ _ _) rfl

theorem step_sub32 {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubShift .W32 .SUB (.gpr rd) rn rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (match RegWidth.W32 with
        | .W32 => ((((AddWithCarry32 ((t.readReg .W32 rn).truncate 32)
            (~~~((shiftVal .W32 (t.readReg .W32 rm) .LSL 0).truncate 32)) true).1.zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64)
        | .W64 => 0) :=
  step_plainReg c pc ho code rfl (ex_sub32 _ _ _ _ _) rfl hF h31

theorem step_clz32 {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc1 .W32 .CLZ (.gpr rd) rn)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (match RegWidth.W32 with
        | .W32 => (((BitVec.ofNat 64 (countLeadingZeros ((t.readReg .W32 rn).truncate 32)) : BitVec 64).truncate 32).zeroExtend 64)
        | .W64 => 0) :=
  step_plainReg c pc ho code rfl (ex_clz32 _ _ _ _) rfl hF h31

theorem step_lsrv32 {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc2 .W32 .LSRV (.gpr rd) rn rm)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (match RegWidth.W32 with
        | .W32 => (((shift32 ((t.readReg .W32 rn).truncate 32) .LSR ((t.readReg .W32 rm).truncate 32).toNat).zeroExtend 64 :
            BitVec 64).truncate 32).zeroExtend 64
        | .W64 => 0) :=
  step_plainReg c pc ho code rfl (ex_lsrv32 _ _ _ _ _) rfl hF h31

theorem step_bic32 {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalShift .W32 .BIC (.gpr rd) rn rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (match RegWidth.W32 with
        | .W32 => (((evalLogical .W32 .BIC (t.readReg .W32 rn) (shiftVal .W32 (t.readReg .W32 rm) .LSL 0)
            t.pstate).1.truncate 32).zeroExtend 64)
        | .W64 => 0) :=
  step_plainReg c pc ho code rfl (ex_bic32 _ _ _ _ _) rfl hF h31

theorem step_andi {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {mask : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalImm .W64 .AND (.gpr rd) rn mask)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn &&& mask) :=
  step_plainReg c pc ho code rfl (ex_andi _ _ _ _ _) rfl hF h31

theorem step_lslb {t : State} {o k : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bitfield .W64 .UBFM (.gpr rd) rn (64 - k) (63 - k))) (hk : 0 < k) (hk' : k < 64)
    (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn <<< k) :=
  step_plainReg c pc ho code rfl (ex_lslb _ _ _ _ _ hk hk') rfl hF h31

theorem step_cmp_lsr {t : State} {o k : Nat} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubShift .W64 .SUBS .xzr rn rm .LSR k)) (hk : k < 64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      FlagOut base o t u (subFlags (t.readReg64 rn) (t.readReg64 rm >>> k)) :=
  step_flags c pc ho code rfl (ex_cmp_lsr _ _ _ _ _ hk) rfl

theorem step_udiv {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc2 .W64 .UDIV (.gpr rd) rn rm)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (if t.readReg64 rm = 0#64 then 0#64 else t.readReg64 rn / t.readReg64 rm) :=
  step_plainReg c pc ho code rfl (ex_udiv _ _ _ _ _) rfl hF h31

theorem step_msub {t : State} {o : Nat} {rd : BitVec 5} {rn rm ra : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc3 .W64 .MSUB (.gpr rd) rn rm ra)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 ra - t.readReg64 rn * t.readReg64 rm) :=
  step_plainReg c pc ho code rfl (ex_msub _ _ _ _ _ _) rfl hF h31

end Ssz.ARM64.ssz_decode_value
