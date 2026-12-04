import SszProofs.ARM64.Trace
import SszProofs.ARM64.FrameMacros

/-!
One step of each instruction form of `ssz_get_generalized_index` under the
imported model, as a trace segment with its event in closed form.

`St C o r p s`: the state `s` runs at text offset `o`, with the entry memory
`C.mem`, the entry SP, the general registers `r` and the flags `p`. The
function is a leaf that writes no memory before its last store, so memory and
SP stay fixed until then.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

/-- The fixed facts of one call: placement, return address, SP and memory. -/
structure Ctx where
  base : BitVec 64
  sha : BitVec 64
  ret : BitVec 64
  sp : BitVec 64
  mem : Arm64.Memory

/-- Register file update. -/
def upd (r : BitVec 5 → BitVec 64) (d : BitVec 5) (v : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = d then v else r j

@[simp] theorem upd_same (r : BitVec 5 → BitVec 64) (d : BitVec 5) (v : BitVec 64) : upd r d v d = v := by
  simp [upd]

theorem upd_other (r : BitVec 5 → BitVec 64) (d j : BitVec 5) (v : BitVec 64) (h : j ≠ d) :
    upd r d v j = r j := by
  simp [upd, h]

/-- The machine state at text offset `o` with registers `r` and flags `p`. -/
structure St (C : Ctx) (o : Nat) (r : BitVec 5 → BitVec 64) (p : PState) (s : State) : Prop where
  running : s.status = .Running
  pc : s.pc = C.base + BitVec.ofNat 64 o
  mem : s.mem = C.mem
  sp : s.sp = C.sp
  regs : ∀ j, s.regs.read j = r j
  flags : s.pstate = p

/-- The code facts of one plain instruction. -/
structure Code (o : Nat) (i : Instr) : Prop where
  aligned : o % 4 = 0
  inText : o < textBytes
  plain : relocations.any (·.offset == o) = false
  decoded : instrAt o = some i

/-- The event of an asm-ssz instruction at offset `o`. -/
def ev (C : Ctx) (o : Nat) (acc : List DataAccess) : Event :=
  ⟨C.base + BitVec.ofNat 64 o, C.sp, acc, none⟩

/-- The event of an 8-byte load at `a`. -/
def ld (C : Ctx) (o : Nat) (a : BitVec 64) : Event := ev C o [⟨false, a, 8⟩]

/-- The event of an instruction without a data access. -/
def pl (C : Ctx) (o : Nat) : Event := ev C o []

theorem readReg64_xzr (s : State) : s.readReg64 .xzr = 0#64 := rfl

theorem pc_next (base : BitVec 64) (o : Nat) : base + BitVec.ofNat 64 o + 4#64 = base + BitVec.ofNat 64 (o + 4) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]

namespace St

variable {C : Ctx} {o : Nat} {r : BitVec 5 → BitVec 64} {p : PState} {s : State}

theorem read (h : St C o r p s) (j : BitVec 5) (hj : j ≠ 31#5) : s.readReg64 (.gpr j) = r j := by
  simp only [State.readReg64, beq_iff_eq, hj, ite_false]
  exact h.regs j

theorem write (h : St C o r p s) (d : BitVec 5) (hd : d ≠ 31#5) (v : BitVec 64) :
    St C (o + 4) (upd r d v) p ((s.writeReg64 (.gpr d) v).advancePC) where
  running := by simp only [advance_status, status_writeReg64]; exact h.running
  pc := by simp only [advance_pc, pc_writeReg64]; rw [h.pc, pc_next]
  mem := by simp only [advance_mem, mem_writeReg64]; exact h.mem
  sp := by simp only [advance_sp, sp_writeReg64_gpr]; exact h.sp
  regs := by
    intro j
    simp only [State.advancePC, State.writeReg64, beq_iff_eq, hd, ite_false, RegFile.write, RegFile.read, upd]
    split
    · rfl
    · exact h.regs j
  flags := h.flags

theorem setFlags (h : St C o r p s) (q : PState) : St C (o + 4) r q ((s.setPState q).advancePC) where
  running := h.running
  pc := by show s.pc + 4#64 = _; rw [h.pc, pc_next]
  mem := h.mem
  sp := h.sp
  regs := h.regs
  flags := rfl

theorem writeFlags (h : St C o r p s) (d : BitVec 5) (hd : d ≠ 31#5) (v : BitVec 64) (q : PState) :
    St C (o + 4) (upd r d v) q (((s.writeReg64 (.gpr d) v).setPState q).advancePC) where
  running := h.running
  pc := by show s.pc + 4#64 = _; rw [h.pc, pc_next]
  mem := h.mem
  sp := h.sp
  regs := by
    intro j
    simp only [State.advancePC, State.setPState, State.writeReg64, beq_iff_eq, hd, ite_false, RegFile.write,
      RegFile.read, upd]
    split
    · rfl
    · exact h.regs j
  flags := rfl

theorem jump (h : St C o r p s) (off : BitVec 64) (o' : Nat) (ho : BitVec.ofNat 64 o + off = BitVec.ofNat 64 o') :
    St C o' r p (s.setPC (s.pc + off)) where
  running := h.running
  pc := by simp only [setPC_pc]; rw [h.pc, BitVec.add_assoc, ho]
  mem := h.mem
  sp := h.sp
  regs := h.regs
  flags := h.flags

theorem next (h : St C o r p s) : St C (o + 4) r p s.advancePC where
  running := h.running
  pc := by simp only [advance_pc]; rw [h.pc, pc_next]
  mem := h.mem
  sp := h.sp
  regs := h.regs
  flags := h.flags

/-- One plain step as a segment. -/
theorem seg (h : St C o r p s) (L : Linked C.base C.sha C.mem) {i : Instr} (c : Code o i)
    (nr : retInstr i = false) (nc : callInstr i = false := by first | rfl | decide) :
    Seg C.base C.sha C.ret s ((program C.base C.sha).evalInst i s) [mkEvent C.sha i s] :=
  seg_plain (by rw [h.mem]; exact L) h.running h.pc c.aligned c.inText c.plain c.decoded nr (Seg.nil _) nc

theorem event (h : St C o r p s) (i : Instr) (acc : List DataAccess) (hacc : dataAccesses i s = acc)
    (nb : ∀ off, i ≠ .bl off) : mkEvent C.sha i s = ev C o acc := by
  cases i
  case bl off => exact absurd rfl (nb off)
  all_goals simp only [mkEvent, lowOf, accessesOf, targetOf, ev, h.pc, h.sp, hacc]

end St

/-! ## Instruction forms -/

section

variable {C : Ctx} {o : Nat} {r : BitVec 5 → BitVec 64} {p : PState} {s : State}

/-- A plain step whose result is described by `St` at the next state. -/
theorem step_of {o' : Nat} {r' : BitVec 5 → BitVec 64} {p' : PState} {i : Instr} {acc : List DataAccess}
    (h : St C o r p s) (L : Linked C.base C.sha C.mem) (c : Code o i) (nr : retInstr i = false)
    (nb : ∀ off, i ≠ .bl off) (hacc : dataAccesses i s = acc)
    (next : St C o' r' p' ((program C.base C.sha).evalInst i s)) (nc : callInstr i = false := by first | rfl | decide) :
    ∃ t, Seg C.base C.sha C.ret s t [ev C o acc] ∧ St C o' r' p' t := by
  refine ⟨_, ?_, next⟩
  have g := h.seg L c nr (nc := nc)
  rwa [h.event i acc hacc nb] at g

theorem step_ldrOff {d b : BitVec 5} {off : BitVec 64} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off))) (hd : d ≠ 31#5) (hb : b ≠ 31#5)
    (perm : C.mem.canRead (r b + off) 8 = true) :
    ∃ t, Seg C.base C.sha C.ret s t [ld C o (r b + off)] ∧
      St C (o + 4) (upd r d (C.mem.read64 (r b + off))) p t := by
  have rb := h.read b hb
  apply step_of h L c rfl (fun _ => nofun)
  · simp only [dataAccesses, evalAddrMode, rb, MemWidth.bytes]
  · rw [exec_ldr_off _ _ _ _ _ rfl (by rw [rb, h.mem]; exact perm), rb, ← h.mem]
    exact h.write d hd _

theorem step_ldrReg {d b k : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.ldr .W64 .X64 false (.gpr d) (.RegOffset (.gpr b) (.gpr k) .UXTX 3))) (hd : d ≠ 31#5)
    (hb : b ≠ 31#5) (hk : k ≠ 31#5) (perm : C.mem.canRead (r b + (r k <<< 3)) 8 = true) :
    ∃ t, Seg C.base C.sha C.ret s t [ld C o (r b + (r k <<< 3))] ∧
      St C (o + 4) (upd r d (C.mem.read64 (r b + (r k <<< 3)))) p t := by
  have rb := h.read b hb
  have rk := h.read k hk
  apply step_of h L c rfl (fun _ => nofun)
  · simp only [dataAccesses, evalAddrMode, extendVal, rb, rk, MemWidth.bytes]
  · have perm' : s.mem.canRead (s.readReg64 (.gpr b) + (s.readReg64 (.gpr k) <<< 3)) 8 = true := by
      rw [rb, rk, h.mem]; exact perm
    simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned, evalAddrMode, extendVal, MemWidth.bytes, perm', Bool.not_true, Bool.false_eq_true,
      ite_false, Memory.readSized, State.writeReg]
    rw [rb, rk, h.mem]
    exact h.write d hd _

theorem step_addReg {d n m : BitVec 5} {k : Nat} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL k)) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C (o + 4) (upd r d (r n + r m <<< (k % 64))) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, State.readReg, State.writeReg,
    shiftVal, shift64, h.read n hn, h.read m hm, addWithCarry64_add, Bool.false_eq_true, ite_false]
  exact h.write d hd _

theorem step_subReg {d n m : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0)) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d (AddWithCarry64 (r n) (~~~(r m)) true).1) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, State.readReg, State.writeReg,
    shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, h.read n hn, h.read m hm]
  exact h.write d hd _

theorem step_cmpReg {n m : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0)) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) r (AddWithCarry64 (r n) (~~~(r m)) true).2 t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, State.readReg, State.writeReg,
    shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, h.read n hn, h.read m hm]
  exact h.setFlags _

theorem step_addImm {d n : BitVec 5} {imm : BitVec 12} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false)) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C (o + 4) (upd r d (r n + imm.zeroExtend 64)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  rw [exec_add_imm, h.read n hn]
  exact h.write d hd _

theorem step_subImm {d n : BitVec 5} {imm : BitVec 12} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false)) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).1) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    h.read n hn, Bool.false_eq_true, ite_false]
  exact h.write d hd _

theorem step_cmpImm {n : BitVec 5} {imm : BitVec 12} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false)) (hn : n ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) r (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    h.read n hn, Bool.false_eq_true, ite_false]
  exact h.setFlags _

theorem step_subsImm {d n : BitVec 5} {imm : BitVec 12} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false)) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).1)
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    h.read n hn, Bool.false_eq_true, ite_false]
  exact h.writeFlags d hd _ _

theorem step_cmnImm {n : BitVec 5} {imm : BitVec 12} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.addSubImm .W64 .ADDS .xzr (.gpr n) imm false)) (hn : n ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) r (AddWithCarry64 (r n) (imm.zeroExtend 64) false).2 t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    h.read n hn, Bool.false_eq_true, ite_false]
  exact h.setFlags _

theorem step_movz {d : BitVec 5} {imm : BitVec 16} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.moveWide .W64 .MOVZ (.gpr d) imm 0)) (hd : d ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C (o + 4) (upd r d (imm.zeroExtend 64)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  rw [exec_movz]
  exact h.write d hd _

theorem step_madd {d n m a : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) (.gpr a))) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) (ha : a ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C (o + 4) (upd r d (r a + r n * r m)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg, h.read n hn, h.read m hm,
    h.read a ha]
  exact h.write d hd _

theorem step_mul {d n m : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr)) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C (o + 4) (upd r d (r n * r m)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg, h.read n hn, h.read m hm,
    readReg64_xzr, BitVec.zero_add]
  exact h.write d hd _

theorem step_umulh {d n m : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr m) .xzr)) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d ((((r n).zeroExtend 128 * (r m).zeroExtend 128) >>> 64).truncate 64)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg, h.read n hn, h.read m hm]
  exact h.write d hd _

theorem step_ubfm {d n : BitVec 5} {immr imms : Nat} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.bitfield .W64 .UBFM (.gpr d) (.gpr n) immr imms)) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d (evalBitfield .W64 .UBFM (r d) (r n) immr imms)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execBitfield, State.readReg, State.writeReg, h.read n hn,
    h.read d hd]
  exact h.write d hd _

theorem step_orr {d n m : BitVec 5} {sh : ShiftType} {k : Nat} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr m) sh k)) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C (o + 4) (upd r d (r n ||| shift64 (r m) sh k)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg,
    shiftVal, h.read n hn, h.read m hm]
  exact h.write d hd _

theorem step_mov {d m : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0)) (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C (o + 4) (upd r d (r m)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  rw [exec_mov_reg, h.read m hm]
  exact h.write d hd _

theorem step_csel {d m : BitVec 5} {cond : CondCode} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr m) cond)) (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d (if ConditionHolds cond p then 0#64 else r m)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execCondSelect, State.readReg, State.writeReg, h.read m hm,
    h.flags, readReg64_xzr]
  exact h.write d hd _

theorem step_cset {d : BitVec 5} {cond : CondCode} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.condSelect .W64 .CSINC (.gpr d) .xzr .xzr cond)) (hd : d ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d (if ConditionHolds cond p then 0#64 else 0#64 + 1#64)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execCondSelect, State.readReg, State.writeReg, h.flags,
    readReg64_xzr]
  exact h.write d hd _

theorem step_clz {d n : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.dataProc1 .W64 .CLZ (.gpr d) (.gpr n))) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d (BitVec.ofNat 64 (countLeadingZeros (r n)))) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execDataProc1, State.readReg, State.writeReg, h.read n hn]
  exact h.write d hd _

theorem step_lsrv {d n m : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.dataProc2 .W64 .LSRV (.gpr d) (.gpr n) (.gpr m))) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d (shift64 (r n) .LSR (r m).toNat)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execDataProc2, State.readReg, State.writeReg, h.read n hn,
    h.read m hm]
  exact h.write d hd _

theorem step_lslv {d n m : BitVec 5} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.dataProc2 .W64 .LSLV (.gpr d) (.gpr n) (.gpr m))) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧
      St C (o + 4) (upd r d (shift64 (r n) .LSL (r m).toNat)) p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, execDataProc2, State.readReg, State.writeReg, h.read n hn,
    h.read m hm]
  exact h.write d hd _

theorem step_b {off : BitVec 64} {o' : Nat} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.b off)) (ho : BitVec.ofNat 64 o + off = BitVec.ofNat 64 o') :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C o' r p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc]
  exact h.jump off o' ho

theorem step_bcond_yes {cond : CondCode} {off : BitVec 64} {o' : Nat} (h : St C o r p s)
    (L : Linked C.base C.sha C.mem) (c : Code o (.bCond cond off)) (hc : ConditionHolds cond p = true)
    (ho : BitVec.ofNat 64 o + off = BitVec.ofNat 64 o') :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C o' r p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, h.flags, hc, ite_true]
  exact h.jump off o' ho

theorem step_bcond_no {cond : CondCode} {off : BitVec 64} (h : St C o r p s)
    (L : Linked C.base C.sha C.mem) (c : Code o (.bCond cond off)) (hc : ConditionHolds cond p = false) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C (o + 4) r p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, h.flags, hc, Bool.false_eq_true, ite_false]
  exact h.next

theorem step_cbz_yes {nz : Bool} {k : BitVec 5} {off : BitVec 64} {o' : Nat} (h : St C o r p s)
    (L : Linked C.base C.sha C.mem) (c : Code o (.cbz .W64 nz (.gpr k) off)) (hk : k ≠ 31#5)
    (hc : (if nz then (r k == 0#64) != true else r k == 0#64) = true)
    (ho : BitVec.ofNat 64 o + off = BitVec.ofNat 64 o') :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C o' r p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, State.readReg, h.read k hk, hc, ite_true]
  exact h.jump off o' ho

theorem step_cbz_no {nz : Bool} {k : BitVec 5} {off : BitVec 64} (h : St C o r p s)
    (L : Linked C.base C.sha C.mem) (c : Code o (.cbz .W64 nz (.gpr k) off)) (hk : k ≠ 31#5)
    (hc : (if nz then (r k == 0#64) != true else r k == 0#64) = false) :
    ∃ t, Seg C.base C.sha C.ret s t [pl C o] ∧ St C (o + 4) r p t := by
  apply step_of h L c rfl (fun _ => nofun) rfl
  simp only [Program.evalInst, execInstWithSvc, State.readReg, h.read k hk, hc, Bool.false_eq_true, ite_false]
  exact h.next

end

end Ssz.ARM64.ssz_get_generalized_index
