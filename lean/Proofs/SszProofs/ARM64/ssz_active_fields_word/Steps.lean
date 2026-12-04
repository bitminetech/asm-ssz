import SszProofs.ARM64.ssz_active_fields_word.Code
import SszProofs.ARM64.ssz_value_level.Lv
import SszProofs.ARM64.ssz_encode_value.Exec
import SszProofs.ARM64.Instructions

/-!
One traced step at a word of `ssz_active_fields_word`, for the instruction forms
that `ssz_value_level.Step` does not cover: STP of two zero registers, LDRB and
STRB at a register offset, LSLV, AND with an immediate and ORR at 32 bits. They
run over `ssz_value_level.Ctx` (the facts that hold along a stretch that starts at
a state `s`); the words 2160 to 2243 are `ssz_value_level.Plain`.
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write64 keep_write8 RegOut regOut_write FlagOut JumpOut pc_next)
open Ssz.ARM64.ssz_value_level

set_option maxRecDepth 100000

section Exec

variable (prog : Program) (s : State)

theorem exec_lslv64 (rd rn rm : Reg) :
    prog.evalInst (.dataProc2 .W64 .LSLV rd rn rm) s =
      (s.writeReg64 rd (s.readReg64 rn <<< ((s.readReg64 rm).toNat % 64))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64]

theorem exec_and_imm (rd rn : Reg) (mask : BitVec 64) :
    prog.evalInst (.logicalImm .W64 .AND rd rn mask) s = (s.writeReg64 rd (s.readReg64 rn &&& mask)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg]

theorem exec_ldrb_reg (rt n k : BitVec 5) (amount : Nat)
    (r : s.mem.canRead (s.readReg64 (.gpr n) + (s.readReg64 (.gpr k) <<< amount)) 1 = true) :
    prog.evalInst (.ldr .W32 .B8 false (.gpr rt) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)) s =
      (s.writeReg64 (.gpr rt)
        ((s.mem.read8 (s.readReg64 (.gpr n) + (s.readReg64 (.gpr k) <<< amount))).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    extendVal, MemWidth.bytes, r, Bool.not_true, Bool.false_eq_true, ite_false, Memory.readSized, State.writeReg,
    checkRegSPAligned, Ssz.ARM64.ssz_encode_value.trunc32_byte]

theorem exec_strb_reg (rt n k : BitVec 5) (amount : Nat)
    (w : s.mem.canWrite (s.readReg64 (.gpr n) + (s.readReg64 (.gpr k) <<< amount)) 1 = true) :
    prog.evalInst (.str .B8 (.gpr rt) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)) s =
      (s.setMem (s.mem.write8 (s.readReg64 (.gpr n) + (s.readReg64 (.gpr k) <<< amount))
        ((s.readReg64 (.gpr rt)).truncate 8))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    extendVal, MemWidth.bytes, w, Bool.not_true, Bool.false_eq_true, ite_false, Memory.writeSized,
    checkRegSPAligned]

end Exec

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- An event of one byte access at `a`. -/
def bev (base : BitVec 64) (o : Nat) (S : BitVec 64) (write : Bool) (a : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 o, S, [⟨write, a, 1⟩], none⟩

/-- An event of one STP or LDP of two X registers at `a`. -/
def pairEv (base : BitVec 64) (o : Nat) (S : BitVec 64) (write : Bool) (a : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 o, S, [⟨write, a, 8⟩, ⟨write, a + 8#64, 8⟩], none⟩

theorem linked_writeB {m : Arm64.Memory} (linked : Linked base sha m) (a v : BitVec 64)
    (w : m.canWrite a 1 = true) : Linked base sha (m.write8 a (v.truncate 8)) :=
  ⟨codeLoaded_writeSized linked.library .B8 a v w, codeLoaded_writeSized linked.crypto .B8 a v w, linked.reach⟩

/-- `Ctx` after a store of one byte at `a`, a byte of `W`. -/
theorem ctx_store8 {t : State} (c : Ctx base sha s F W t) (a v : BitVec 64) (w : t.mem.canWrite a 1 = true)
    (region : W a) : Ctx base sha s F W ((t.setMem (t.mem.write8 a (v.truncate 8))).advancePC) := by
  refine ⟨?_, c.running, c.sp, fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
  · rw [advance_mem, setMem_mem]; exact linked_writeB c.linked _ _ w
  · rw [advance_mem, setMem_mem]; exact c.keep.trans (keep_write8 _ _ _)
  · intro p hp
    rw [advance_mem, setMem_mem, read8_write8, if_neg (fun e => hp (by rw [e]; exact region))]
    exact c.same p hp

/-- `stp r1, r2, [b, #off]`. -/
theorem step_stp {t : State} {o : Nat} {r1 r2 b : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.stp .W64 r1 r2 (.Offset b off)))
    (aligned : checkRegSPAligned t b = true)
    (w1 : t.mem.canWrite (t.readReg64 b + off) 8 = true)
    (w2 : t.mem.canWrite (t.readReg64 b + off + 8#64) 8 = true)
    (region : ∀ p, Within (t.readReg64 b + off) 8 p ∨ Within (t.readReg64 b + off + 8#64) 8 p → W p) :
    ∃ u, Seg base sha ret t u [pairEv base o s.sp true (t.readReg64 b + off)] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = (t.mem.write64 (t.readReg64 b + off) (t.readReg64 r1)).write64 (t.readReg64 b + off + 8#64)
        (t.readReg64 r2) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.sp = t.sp ∧ u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_stp_off _ _ _ _ _ _ aligned w1 w2] at h
  have ev : mkEvent sha (.stp .W64 r1 r2 (.Offset b off)) t = pairEv base o s.sp true (t.readReg64 b + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, pairEv, pc, c.sp,
      MemWidth.bytes]
  rw [ev] at h
  refine ⟨_, h, ?_, by rw [advance_pc, setMem_pc, pc, pc_next], by rw [advance_mem, setMem_mem],
    fun j => by rw [advance_read, setMem_read], by rw [advance_sp, setMem_sp], by cases t; rfl⟩
  refine ⟨?_, c.running, by rw [advance_sp, setMem_sp]; exact c.sp,
    fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
  · rw [advance_mem, setMem_mem]
    exact linked_write64 (linked_write64 c.linked _ _ w1) _ _ (by rw [canWrite_write64]; exact w2)
  · rw [advance_mem, setMem_mem]; exact (c.keep.trans (keep_write64 _ _ _)).trans (keep_write64 _ _ _)
  · intro p hp
    rw [advance_mem, setMem_mem, read8_write64_out _ _ _ _ (fun hw => hp (region p (Or.inr hw))),
      read8_write64_out _ _ _ _ (fun hw => hp (region p (Or.inl hw)))]
    exact c.same p hp

/-- `ldrb rd, [n, k]`: the byte at `n + (k <<< amount)`. -/
theorem step_ldrb_reg {t : State} {o : Nat} {rd n k : BitVec 5} {amount : Nat}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W32 .B8 false (.gpr rd) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)))
    (hF : F rd.toNat = false) (h31 : rd ≠ 31#5)
    (readable : t.mem.canRead (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) 1 = true) :
    ∃ u, Seg base sha ret t u [bev base o s.sp false (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount))] ∧
      Ctx base sha s F W u ∧
      RegOut base o t u rd ((t.mem.read8 (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount))).zeroExtend 64) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_ldrb_reg _ _ _ _ _ _ readable) hF h31
  have ev : mkEvent sha (.ldr .W32 .B8 false (.gpr rd) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)) t =
      bev base o s.sp false (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, extendVal, bev, pc, c.sp,
      MemWidth.bytes]
  rw [ev] at h
  exact ⟨u, h, cu, r⟩

/-- `strb rt, [n, k]`. -/
theorem step_strb_reg {t : State} {o : Nat} {rt n k : BitVec 5} {amount : Nat}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .B8 (.gpr rt) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)))
    (writable : t.mem.canWrite (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) 1 = true)
    (region : W (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount))) :
    ∃ u, Seg base sha ret t u [bev base o s.sp true (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount))] ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write8 (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount))
        ((t.readReg64 (.gpr rt)).truncate 8) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_strb_reg _ _ _ _ _ _ writable] at h
  have ev : mkEvent sha (.str .B8 (.gpr rt) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)) t =
      bev base o s.sp true (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, extendVal, bev, pc, c.sp,
      MemWidth.bytes]
  rw [ev] at h
  exact ⟨_, h, ctx_store8 c _ _ writable region, by rw [advance_pc, setMem_pc, pc, pc_next],
    by rw [advance_mem, setMem_mem], fun j => by rw [advance_read, setMem_read], rfl⟩

theorem step_lslv {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc2 .W64 .LSLV (.gpr rd) rn rm)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn <<< ((t.readReg64 rm).toNat % 64)) :=
  step_plainReg c pc ho code rfl (exec_lslv64 _ _ _ _ _) rfl hF h31

theorem step_andi {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {mask : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalImm .W64 .AND (.gpr rd) rn mask)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn &&& mask) :=
  step_plainReg c pc ho code rfl (exec_and_imm _ _ _ _ _) rfl hF h31

theorem step_orr32 {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalShift .W32 .ORR (.gpr rd) rn rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (match RegWidth.W32 with
        | .W32 => (((evalLogical .W32 .ORR (t.readReg .W32 rn) (shiftVal .W32 (t.readReg .W32 rm) .LSL 0)
            t.pstate).1.truncate 32).zeroExtend 64)
        | .W64 => 0) :=
  step_plainReg c pc ho code rfl (Ssz.ARM64.ssz_encode_value.exec_orr32 _ _ _ _ _) rfl hF h31

end Ssz.ARM64.ssz_active_fields_word
