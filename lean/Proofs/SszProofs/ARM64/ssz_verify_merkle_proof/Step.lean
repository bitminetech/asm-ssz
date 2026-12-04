import SszProofs.ARM64.ssz_verify_merkle_proof.Exec
import SszProofs.ARM64.ssz_verify_merkle_proof.Keep
import SszProofs.ARM64.ssz_verify_merkle_proof.Code
import SszProofs.ARM64.TraceMacros

/-!
One traced step of `ssz_verify_merkle_proof` after ENTER, for each
instruction form of its body.

`Ctx base sha s W t`: the facts that hold at every instruction between ENTER
and LEAVE, for the entry state `s`: the images linked, the machine running, SP
at the frame record `frameOf s.sp`, X18 as at entry, the frame record holding
the saved registers, the permissions of entry kept, and every byte outside the
640 stack bytes below the entry SP and outside `W` as at entry.

Each `step_*` lemma takes `Ctx` at a word, gives the call segment of that word
with its event in closed form, `Ctx` after it, and the registers, memory and
flags after it.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

/-- The frame record address: SP at entry less 224. -/
abbrev frameOf (S : BitVec 64) : BitVec 64 := S + (0 - BitVec.ofNat 64 224)

/-- The 640 stack bytes below the entry SP: the frame and the callee's stack. -/
def InStack (S p : BitVec 64) : Prop := Within (S + (0 - BitVec.ofNat 64 640)) 640 p

/-- A plain word of the function: inside it, aligned, and not the BL. -/
def Plain (o : Nat) : Prop := 3264 ≤ o ∧ o < 3628 ∧ o % 4 = 0 ∧ o ≠ 3500

instance (o : Nat) : Decidable (Plain o) := by unfold Plain; infer_instance

structure Ctx (base sha : BitVec 64) (s : State) (W : BitVec 64 → Prop) (t : State) : Prop where
  linked : Linked base sha t.mem
  running : t.status = .Running
  sp : t.sp = frameOf s.sp
  x18 : t.readReg64 (x 18) = s.readReg64 (x 18)
  slots : SlotsHold t.mem (frameOf s.sp) (fun n => s.readReg64 (x n))
  keep : Keep s.mem t.mem
  same : ∀ p, ¬InStack s.sp p → ¬W p → t.mem.read8 p = s.mem.read8 p

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

/-! ## Generic facts -/

theorem slots_of_frame {m m' : Arm64.Memory} {fp : BitVec 64} {r : Nat → BitVec 64}
    (same : ∀ p, Within fp 96 p → m'.read8 p = m.read8 p) (h : SlotsHold m fp r) : SlotsHold m' fp r := by
  have slot : ∀ c, c + 8 ≤ 96 → m'.read64 (fp + BitVec.ofNat 64 c) = m.read64 (fp + BitVec.ofNat 64 c) := by
    intro c hc
    apply read64_congr
    intro k hk
    rw [add_lit]
    exact same _ (within_offset fp (c + k) 96 (by omega) (by omega))
  have slot0 : m'.read64 fp = m.read64 fp := by simpa using slot 0 (by omega)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  exact ⟨slot0.trans a0, (slot 8 (by omega)).trans a1, (slot 16 (by omega)).trans a2,
    (slot 24 (by omega)).trans a3, (slot 32 (by omega)).trans a4, (slot 40 (by omega)).trans a5,
    (slot 48 (by omega)).trans a6, (slot 56 (by omega)).trans a7, (slot 64 (by omega)).trans a8,
    (slot 72 (by omega)).trans a9, (slot 80 (by omega)).trans a10, (slot 88 (by omega)).trans a11⟩

/-- `Ctx` after a step that changes registers other than X18, SP and PC only. -/
theorem Ctx.regs {t u : State} (c : Ctx base sha s W t) (mem : u.mem = t.mem) (st : u.status = t.status)
    (sp : u.sp = t.sp) (x18 : u.readReg64 (x 18) = t.readReg64 (x 18)) : Ctx base sha s W u where
  linked := mem ▸ c.linked
  running := st ▸ c.running
  sp := sp ▸ c.sp
  x18 := x18 ▸ c.x18
  slots := mem ▸ c.slots
  keep := mem ▸ c.keep
  same := mem ▸ c.same

/-- `Ctx` after a step that changes memory only inside the stack (outside the
frame record) or inside `W`. -/
theorem Ctx.mem {t u : State} (c : Ctx base sha s W t) (st : u.status = t.status) (sp : u.sp = t.sp)
    (x18 : u.readReg64 (x 18) = t.readReg64 (x 18)) (linked : Linked base sha u.mem) (keep : Keep t.mem u.mem)
    (frame : ∀ p, Within (frameOf s.sp) 96 p → u.mem.read8 p = t.mem.read8 p)
    (outside : ∀ p, ¬InStack s.sp p → ¬W p → u.mem.read8 p = t.mem.read8 p) : Ctx base sha s W u where
  linked := linked
  running := st ▸ c.running
  sp := sp ▸ c.sp
  x18 := x18 ▸ c.x18
  slots := slots_of_frame frame c.slots
  keep := c.keep.trans keep
  same := fun p h1 h2 => (outside p h1 h2).trans (c.same p h1 h2)

theorem plain_facts {o : Nat} (ho : Plain o) :
    o % 4 = 0 ∧ o < textBytes ∧ relocations.any (·.offset == o) = false := by
  obtain ⟨h1, h2, h3, h4⟩ := ho
  exact ⟨h3, by have : textBytes = 10480 := rfl; omega, plain_at o h1 h2 h3 h4⟩

/-- One plain step as a call segment. -/
theorem seg_one {t : State} {o : Nat} {i : Instr} (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (ho : Plain o) (code : instrAt o = some i) (nr : retInstr i = false) (nc : callInstr i = false := by first | rfl | decide) :
    Seg base sha ret t ((program base sha).evalInst i t) [mkEvent sha i t] := by
  obtain ⟨al, it, pl⟩ := plain_facts ho
  exact seg_plain c.linked c.running pc al it pl code nr (Seg.nil _) nc

theorem pc_next (base : BitVec 64) (o : Nat) : base + BitVec.ofNat 64 o + 4#64 = base + BitVec.ofNat 64 (o + 4) := by
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_lit]

theorem pc_jump (base : BitVec 64) (o d : Nat) (off : BitVec 64) (h : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d) :
    base + BitVec.ofNat 64 o + off = base + BitVec.ofNat 64 d := by
  rw [BitVec.add_assoc, h]

/-- The facts of a step that writes one general register. -/
structure RegOut (base : BitVec 64) (o : Nat) (t u : State) (rd : BitVec 5) (v : BitVec 64) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o + 4)
  mem : u.mem = t.mem
  val : u.readReg64 (.gpr rd) = v
  other : ∀ j, j ≠ rd → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  pstate : u.pstate = t.pstate

theorem regOut_write {t : State} {o : Nat} (pc : t.pc = base + BitVec.ofNat 64 o) (rd : BitVec 5) (v : BitVec 64)
    (h31 : rd ≠ 31#5) : RegOut base o t ((t.writeReg64 (.gpr rd) v).advancePC) rd v where
  pc := by rw [advance_pc, pc_writeReg64, pc, pc_next]
  mem := by rw [advance_mem, mem_writeReg64]
  val := by rw [advance_read, read_write_eq _ _ _ h31]
  other := fun j h => by rw [advance_read, read_write_ne _ _ _ _ h31 h]
  pstate := by cases t; rfl

theorem ctx_write {t : State} (c : Ctx base sha s W t) (rd : BitVec 5) (v : BitVec 64) (h18 : rd ≠ 18#5)
    (h31 : rd ≠ 31#5) : Ctx base sha s W ((t.writeReg64 (.gpr rd) v).advancePC) :=
  c.regs (by rw [advance_mem, mem_writeReg64]) (by rw [advance_status, status_writeReg64])
    (by rw [advance_sp, sp_writeReg64_gpr])
    (by rw [advance_read, x, read_write_ne _ _ _ _ h31 (by intro h; apply h18; rw [h])])

/-- A step at a plain word that writes one general register. -/
theorem step_reg {t : State} {o : Nat} {i : Instr} {rd : BitVec 5} {v : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (eval : (program base sha).evalInst i t = (t.writeReg64 (.gpr rd) v).advancePC)
    (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) (nc : callInstr i = false := by first | rfl | decide) :
    ∃ u, Seg base sha ret t u [mkEvent sha i t] ∧ Ctx base sha s W u ∧ RegOut base o t u rd v := by
  have h := seg_one (ret := ret) c pc ho code nr (nc := nc)
  rw [eval] at h
  exact ⟨_, h, ctx_write c rd v h18 h31, regOut_write pc rd v h31⟩

/-- An event without memory access or call. -/
def plainEv (base : BitVec 64) (o : Nat) (S : BitVec 64) : Event := plainEvent (base + BitVec.ofNat 64 o) (frameOf S)

/-- An event of one 8-byte access at `a`. -/
def oneEv (base : BitVec 64) (o : Nat) (S : BitVec 64) (write : Bool) (a : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 o, frameOf S, [⟨write, a, 8⟩], none⟩

/-- An event of one pair access at `a`. -/
def pairEv (base : BitVec 64) (o : Nat) (S : BitVec 64) (write : Bool) (a : BitVec 64) : Event :=
  pairEvent (base + BitVec.ofNat 64 o) (frameOf S) write a

theorem plain_event {t : State} {o : Nat} (i : Instr) (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (h : mkEvent sha i t = plainEvent t.pc t.sp) : mkEvent sha i t = plainEv base o s.sp := by
  rw [h, pc, c.sp]; rfl

/-! ## Register steps -/

theorem step_movz {t : State} {o : Nat} {rd : BitVec 5} {imm : BitVec 16}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.moveWide .W64 .MOVZ (.gpr rd) imm 0)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (imm.zeroExtend 64) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_movz _ _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_mov {t : State} {o : Nat} {rd : BitVec 5} {rm : Reg}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalShift .W64 .ORR (.gpr rd) .xzr rm .LSL 0)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (t.readReg64 rm) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_mov_reg _ _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_addi {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubImm .W64 .ADD (.gpr rd) rn imm false)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (t.readReg64 rn + imm.zeroExtend 64) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_add_imm _ _ _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_addr {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubShift .W64 .ADD (.gpr rd) rn rm .LSL 0)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (t.readReg64 rn + t.readReg64 rm) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_add_reg _ _ _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_subr {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubShift .W64 .SUB (.gpr rd) rn rm .LSL 0)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (t.readReg64 rn - t.readReg64 rm) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_sub_reg _ _ _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_clz {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc1 .W64 .CLZ (.gpr rd) rn)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (BitVec.ofNat 64 (countLeadingZeros (t.readReg64 rn))) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_clz _ _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_lsrv {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc2 .W64 .LSRV (.gpr rd) rn rm)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (t.readReg64 rn >>> ((t.readReg64 rm).toNat % 64)) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_lsrv _ _ _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_eor {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalShift .W64 .EOR (.gpr rd) rn rm .LSL 0)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (t.readReg64 rn ^^^ t.readReg64 rm) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_eor _ _ _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_orr {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalShift .W64 .ORR (.gpr rd) rn rm .LSL 0)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (t.readReg64 rn ||| t.readReg64 rm) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_orr _ _ _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_cset {t : State} {o : Nat} {rd : BitVec 5}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.condSelect .W64 .CSINC (.gpr rd) .xzr .xzr .NE)) (h18 : rd ≠ 18#5) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (if t.pstate.z = true then 1#64 else 0#64) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_cset_eq _ _ _) h18 h31
  rw [plain_event _ c pc rfl] at h
  exact ⟨u, h, cu, r⟩

theorem step_ldr {t : State} {o : Nat} {rd : BitVec 5} {b : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr b) off))) (h18 : rd ≠ 18#5)
    (h31 : rd ≠ 31#5) (readable : t.mem.canRead (t.readReg64 (.gpr b) + off) 8 = true) :
    ∃ u, Seg base sha ret t u [oneEv base o s.sp false (t.readReg64 (.gpr b) + off)] ∧ Ctx base sha s W u ∧
      RegOut base o t u rd (t.mem.read64 (t.readReg64 (.gpr b) + off)) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_ldr_off _ _ _ _ _ rfl readable) h18 h31
  have ev : mkEvent sha (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr b) off)) t =
      oneEv base o s.sp false (t.readReg64 (.gpr b) + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, oneEv, pc, c.sp]
  rw [ev] at h
  exact ⟨u, h, cu, r⟩

/-- The facts of an LDP into two general registers. -/
structure PairOut (base : BitVec 64) (o : Nat) (t u : State) (r1 r2 : BitVec 5) (a : BitVec 64) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o + 4)
  mem : u.mem = t.mem
  val1 : u.readReg64 (.gpr r1) = t.mem.read64 a
  val2 : u.readReg64 (.gpr r2) = t.mem.read64 (a + 8#64)
  other : ∀ j, j ≠ r1 → j ≠ r2 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)

theorem step_ldp {t : State} {o : Nat} {r1 r2 : BitVec 5} {b : Reg} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldp .W64 false (.gpr r1) (.gpr r2) (.Offset b off)))
    (h18a : r1 ≠ 18#5) (h31a : r1 ≠ 31#5) (h18b : r2 ≠ 18#5) (h31b : r2 ≠ 31#5) (ne : r1 ≠ r2)
    (aligned : checkRegSPAligned t b = true)
    (rd1 : t.mem.canRead (t.readReg64 b + off) 8 = true)
    (rd2 : t.mem.canRead (t.readReg64 b + off + 8#64) 8 = true) :
    ∃ u, Seg base sha ret t u [pairEv base o s.sp false (t.readReg64 b + off)] ∧ Ctx base sha s W u ∧
      PairOut base o t u r1 r2 (t.readReg64 b + off) := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_ldp_off _ _ _ _ _ _ aligned rd1 rd2] at h
  have ev : mkEvent sha (.ldp .W64 false (.gpr r1) (.gpr r2) (.Offset b off)) t =
      pairEv base o s.sp false (t.readReg64 b + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, pairEv, pairEvent, pc, c.sp,
      Bool.false_eq_true, ite_false]
  rw [ev] at h
  refine ⟨_, h, ?_, ?_⟩
  · apply c.regs
    · rw [advance_mem, mem_writeReg64, mem_writeReg64]
    · rw [advance_status, status_writeReg64, status_writeReg64]
    · rw [advance_sp, sp_writeReg64_gpr, sp_writeReg64_gpr]
    · rw [advance_read, x, read_write_ne _ _ _ _ h31b (by intro h; apply h18b; rw [← h]),
        read_write_ne _ _ _ _ h31a (by intro h; apply h18a; rw [← h])]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [advance_pc, pc_writeReg64, pc_writeReg64, pc, pc_next]
    · rw [advance_mem, mem_writeReg64, mem_writeReg64]
    · rw [advance_read, read_write_ne _ _ _ _ h31b ne, read_write_eq _ _ _ h31a]
    · rw [advance_read, read_write_eq _ _ _ h31b]
    · intro j n1 n2
      rw [advance_read, read_write_ne _ _ _ _ h31b n2, read_write_ne _ _ _ _ h31a n1]

/-! ## Flag steps -/

/-- The facts of a step that sets the flags only. -/
structure FlagOut (base : BitVec 64) (o : Nat) (t u : State) (ps : PState) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o + 4)
  mem : u.mem = t.mem
  regs : ∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  pstate : u.pstate = ps

theorem xzr_read (t : State) (v : BitVec 64) (j : BitVec 5) : (t.writeReg64 .xzr v).readReg64 (.gpr j) = t.readReg64 (.gpr j) := rfl

theorem step_flags {t : State} {o : Nat} {i : Instr} {v : BitVec 64} {ps : PState}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (eval : (program base sha).evalInst i t = ((t.writeReg64 .xzr v).setPState ps).advancePC)
    (ev : mkEvent sha i t = plainEvent t.pc t.sp) (nc : callInstr i = false := by first | rfl | decide) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧ FlagOut base o t u ps := by
  have h := seg_one (ret := ret) c pc ho code nr (nc := nc)
  rw [eval, plain_event i c pc ev] at h
  refine ⟨_, h, c.regs rfl rfl rfl rfl, ?_, rfl, fun j => rfl, rfl⟩
  show t.pc + 4#64 = _
  rw [pc, pc_next]

theorem step_cmp {t : State} {o : Nat} {rn rm : Reg}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0)) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      FlagOut base o t u (subFlags (t.readReg64 rn) (t.readReg64 rm)) :=
  step_flags c pc ho code rfl (exec_cmp_reg _ _ _ _) rfl

theorem step_cmp0 {t : State} {o : Nat} {rn : Reg}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubImm .W64 .SUBS .xzr rn 0#12 false)) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧
      FlagOut base o t u (subFlags (t.readReg64 rn) 0#64) :=
  step_flags c pc ho code rfl (exec_cmp_imm0 _ _ _) rfl

/-! ## Branch steps -/

/-- The facts of a branch step: only PC changes. -/
structure JumpOut (base : BitVec 64) (d : Nat) (t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 d
  mem : u.mem = t.mem
  regs : ∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  pstate : u.pstate = t.pstate

theorem step_goto {t : State} {o d : Nat} {i : Instr} {u : State}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (ev : mkEvent sha i t = plainEvent t.pc t.sp)
    (eval : (program base sha).evalInst i t = u) (upc : u.pc = base + BitVec.ofNat 64 d)
    (same : u = t.setPC u.pc ∨ u = t.advancePC) (nc : callInstr i = false := by first | rfl | decide) :
    Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧ JumpOut base d t u := by
  have h := seg_one (ret := ret) c pc ho code nr (nc := nc)
  rw [eval, plain_event i c pc ev] at h
  refine ⟨h, ?_, ?_⟩
  · rcases same with e | e <;> rw [e] <;> exact c.regs rfl rfl rfl rfl
  · rcases same with e | e <;> rw [e] <;> exact ⟨by rw [← e]; exact upc, rfl, fun j => by cases t; rfl,
      by cases t; rfl⟩

theorem step_b {t : State} {o d : Nat} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.b off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧ JumpOut base d t u := by
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl (exec_b _ _ _) upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_cbz_taken {t : State} {o d : Nat} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.cbz .W64 false rt off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (zero : t.readReg64 rt = 0#64) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.cbz .W64 false rt off) t = t.setPC (t.pc + off) := by
    rw [exec_cbz, if_pos zero]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_cbz_next {t : State} {o : Nat} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.cbz .W64 false rt off)) (nz : t.readReg64 rt ≠ 0#64) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.cbz .W64 false rt off) t = t.advancePC := by
    rw [exec_cbz, if_neg nz]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

theorem step_bcond_taken {t : State} {o d : Nat} {cc : CondCode} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bCond cc off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (holds : ConditionHolds cc t.pstate = true) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.bCond cc off) t = t.setPC (t.pc + off) := by
    rw [exec_bcond, if_pos holds]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_bcond_next {t : State} {o : Nat} {cc : CondCode} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bCond cc off)) (fails : ConditionHolds cc t.pstate = false) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.bCond cc off) t = t.advancePC := by
    rw [exec_bcond, if_neg (by rw [fails]; decide)]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

theorem step_tbz_taken {t : State} {o d : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.tbz w false rt 0 off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (clear : (t.readReg64 rt).getLsbD 0 = false) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.tbz w false rt 0 off) t = t.setPC (t.pc + off) := by
    rw [exec_tbz0, if_pos clear]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_tbz_next {t : State} {o : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.tbz w false rt 0 off)) (set : (t.readReg64 rt).getLsbD 0 = true) :
    ∃ u, Seg base sha ret t u [plainEv base o s.sp] ∧ Ctx base sha s W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.tbz w false rt 0 off) t = t.advancePC := by
    rw [exec_tbz0, if_neg (by rw [set]; decide)]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

end Ssz.ARM64.ssz_verify_merkle_proof
