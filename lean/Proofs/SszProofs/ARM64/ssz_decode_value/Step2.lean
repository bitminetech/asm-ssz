import SszProofs.ARM64.ssz_decode_value.Step

/-!
Traced steps of `ssz_decode_value` for the byte, 32-bit and test forms: SUB by
an immediate, LDRB and STRB with post-index, STRB and STURB at an offset,
LDURB, STR of 32 bits at a register offset, ANDS, MOVZ, LSLV and ORR at 32
bits, and TBZ on bit 0.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_encode_value (trunc32_byte exec_ldrb_post exec_strb_post exec_strb_off exec_sturb exec_ldurb
  exec_sub_imm exec_str_w_reg exec_ands_imm exec_movz32 exec_lslv32 exec_orr32)
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write8 keep_writeSized RegOut regOut_write FlagOut JumpOut pc_next
  pc_jump exec_tbz0)
open Ssz.ARM64.ssz_value_level (Ctx pev ctx_write ne_of_free plain_event)

set_option maxRecDepth 100000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- An event of one access of `n` bytes at `a`. -/
def bev (base : BitVec 64) (o : Nat) (S : BitVec 64) (write : Bool) (a : BitVec 64) (n : Nat) : Event :=
  ⟨base + BitVec.ofNat 64 o, S, [⟨write, a, n⟩], none⟩

theorem step_subi {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubImm .W64 .SUB (.gpr rd) rn imm false)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn - imm.zeroExtend 64) :=
  step_plainReg c pc ho code rfl (exec_sub_imm _ _ _ _ _) rfl hF h31

theorem step_movz32 {t : State} {o : Nat} {rd : BitVec 5} {imm : BitVec 16}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.moveWide .W32 .MOVZ (.gpr rd) imm 0)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (((imm.zeroExtend 64 <<< 0 : BitVec 64).truncate 32).zeroExtend 64) :=
  step_plainReg c pc ho code rfl (exec_movz32 _ _ _ _) rfl hF h31

theorem step_lslv32 {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc2 .W32 .LSLV (.gpr rd) rn rm)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (match RegWidth.W32 with
        | .W32 => (((shift32 ((t.readReg .W32 rn).truncate 32) .LSL ((t.readReg .W32 rm).truncate 32).toNat).zeroExtend 64 :
            BitVec 64).truncate 32).zeroExtend 64
        | .W64 => 0) :=
  step_plainReg c pc ho code rfl (exec_lslv32 _ _ _ _ _) rfl hF h31

theorem step_orr32 {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalShift .W32 .ORR (.gpr rd) rn rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (match RegWidth.W32 with
        | .W32 => (((evalLogical .W32 .ORR (t.readReg .W32 rn) (shiftVal .W32 (t.readReg .W32 rm) .LSL 0)
            t.pstate).1.truncate 32).zeroExtend 64)
        | .W64 => 0) :=
  step_plainReg c pc ho code rfl (exec_orr32 _ _ _ _ _) rfl hF h31

/-- The facts of `ands rd, rn, #mask`. -/
theorem step_ands {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {mask : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalImm .W64 .ANDS (.gpr rd) rn mask)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr rd) = (t.readReg64 rn &&& mask) ∧
      (∀ j, j ≠ rd → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧
      u.pstate.z = ((t.readReg64 rn &&& mask) == 0#64) := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_ands_imm, plain_event _ c pc rfl] at h
  refine ⟨_, h, ?_, ?_, rfl, ?_, ?_, rfl⟩
  · exact (ctx_write c rd (t.readReg64 rn &&& mask) hF h31).regsOnly rfl rfl rfl (fun j _ => rfl)
  · show (t.writeReg64 (.gpr rd) (t.readReg64 rn &&& mask)).pc + 4#64 = _
    rw [pc_writeReg64, pc, pc_next]
  · show (t.writeReg64 (.gpr rd) (t.readReg64 rn &&& mask)).readReg64 (.gpr rd) = _
    rw [read_write_eq _ _ _ h31]
  · intro j hj
    show (t.writeReg64 (.gpr rd) (t.readReg64 rn &&& mask)).readReg64 (.gpr j) = _
    rw [read_write_ne _ _ _ _ h31 hj]

theorem step_tbz_taken {t : State} {o d : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.tbz w false rt 0 off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (clear : (t.readReg64 rt).getLsbD 0 = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.tbz w false rt 0 off) t = t.setPC (t.pc + off) := by
    rw [exec_tbz0, if_pos clear]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_tbz_next {t : State} {o : Nat} {w : RegWidth} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.tbz w false rt 0 off)) (set : (t.readReg64 rt).getLsbD 0 = true) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.tbz w false rt 0 off) t = t.advancePC := by
    rw [exec_tbz0, if_neg (by rw [set]; decide)]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

/-! ## Bytes -/

theorem linked_writeB {m : Arm64.Memory} (linked : Linked base sha m) (a v : BitVec 64)
    (w : m.canWrite a 1 = true) : Linked base sha (m.write8 a (v.truncate 8)) :=
  ⟨codeLoaded_writeSized linked.library .B8 a v w, codeLoaded_writeSized linked.crypto .B8 a v w, linked.reach⟩

theorem linked_writeW {m : Arm64.Memory} (linked : Linked base sha m) (a v : BitVec 64)
    (w : m.canWrite a 4 = true) : Linked base sha (m.write32 a (v.truncate 32)) :=
  ⟨codeLoaded_writeSized linked.library .W32 a v w, codeLoaded_writeSized linked.crypto .W32 a v w, linked.reach⟩

/-- The facts of a step that writes two general registers. -/
structure Reg2Out (base : BitVec 64) (o : Nat) (t u : State) (r1 : BitVec 5) (v1 : BitVec 64) (r2 : BitVec 5)
    (v2 : BitVec 64) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o + 4)
  val1 : u.readReg64 (.gpr r1) = v1
  val2 : u.readReg64 (.gpr r2) = v2
  other : ∀ j, j ≠ r1 → j ≠ r2 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  pstate : u.pstate = t.pstate

theorem step_ldrb_post {t : State} {o : Nat} {rt n : BitVec 5}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W32 .B8 false (.gpr rt) (.PostIndex (.gpr n) 1#64))) (hFt : F rt.toNat = false)
    (hFn : F n.toNat = false) (ht : rt ≠ 31#5) (hn : n ≠ 31#5) (hne : rt ≠ n)
    (readable : t.mem.canRead (t.readReg64 (.gpr n)) 1 = true) :
    ∃ u, Seg base sha ret t u [bev base o s.sp false (t.readReg64 (.gpr n)) 1] ∧ Ctx base sha s F W u ∧
      u.mem = t.mem ∧ Reg2Out base o t u rt ((t.mem.read8 (t.readReg64 (.gpr n))).zeroExtend 64) n
        (t.readReg64 (.gpr n) + 1#64) := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_ldrb_post _ _ _ _ readable] at h
  have ev : mkEvent sha (.ldr .W32 .B8 false (.gpr rt) (.PostIndex (.gpr n) 1#64)) t =
      bev base o s.sp false (t.readReg64 (.gpr n)) 1 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, bev, pc, c.sp, MemWidth.bytes]
  rw [ev] at h
  have c1 := ctx_write c n (t.readReg64 (.gpr n) + 1#64) hFn hn
  have c2 := ctx_write (s := s) (t := (t.writeReg64 (.gpr n) (t.readReg64 (.gpr n) + 1#64)).advancePC) c1 rt
    ((t.mem.read8 (t.readReg64 (.gpr n))).zeroExtend 64) hFt ht
  refine ⟨_, h, ?_, by simp only [advance_mem, mem_writeReg64], ?_⟩
  · exact c2.regsOnly (by simp only [advance_mem, mem_writeReg64]) (by simp only [advance_status, status_writeReg64])
      (by simp only [advance_sp, sp_writeReg64_gpr]) (fun j _ => by cases t; rfl)
  · refine ⟨by rw [advance_pc, pc_writeReg64, pc_writeReg64, pc, pc_next], ?_, ?_, ?_, rfl⟩
    · rw [advance_read, read_write_eq _ _ _ ht]
    · rw [advance_read, read_write_ne _ _ _ _ ht (Ne.symm hne), read_write_eq _ _ _ hn]
    · intro j h1 h2
      rw [advance_read, read_write_ne _ _ _ _ ht h1, read_write_ne _ _ _ _ hn h2]

/-- `Ctx` after a store of one byte at `a`, a byte of `W`. -/
theorem ctx_store8 {t : State} (c : Ctx base sha s F W t) (a v : BitVec 64) (w : t.mem.canWrite a 1 = true)
    (region : W a) : Ctx base sha s F W ((t.setMem (t.mem.write8 a (v.truncate 8))).advancePC) := by
  refine ⟨?_, c.running, c.sp, fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
  · rw [advance_mem, setMem_mem]; exact linked_writeB c.linked _ _ w
  · rw [advance_mem, setMem_mem]; exact c.keep.trans (keep_write8 _ _ _)
  · intro p hp
    rw [advance_mem, setMem_mem, read8_write8, if_neg (fun e => hp (by rw [e]; exact region))]
    exact c.same p hp

theorem step_strb_post {t : State} {o : Nat} {rt n : BitVec 5}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .B8 (.gpr rt) (.PostIndex (.gpr n) 1#64))) (hFn : F n.toNat = false)
    (hn : n ≠ 31#5) (writable : t.mem.canWrite (t.readReg64 (.gpr n)) 1 = true) (region : W (t.readReg64 (.gpr n))) :
    ∃ u, Seg base sha ret t u [bev base o s.sp true (t.readReg64 (.gpr n)) 1] ∧ Ctx base sha s F W u ∧
      u.mem = t.mem.write8 (t.readReg64 (.gpr n)) ((t.readReg64 (.gpr rt)).truncate 8) ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧ u.readReg64 (.gpr n) = t.readReg64 (.gpr n) + 1#64 ∧
      (∀ j, j ≠ n → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_strb_post _ _ _ _ writable] at h
  have ev : mkEvent sha (.str .B8 (.gpr rt) (.PostIndex (.gpr n) 1#64)) t =
      bev base o s.sp true (t.readReg64 (.gpr n)) 1 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, bev, pc, c.sp, MemWidth.bytes]
  rw [ev] at h
  have c1 := ctx_store8 c (t.readReg64 (.gpr n)) (t.readReg64 (.gpr rt)) writable region
  have c2 := ctx_write c1 n (t.readReg64 (.gpr n) + 1#64) hFn hn
  refine ⟨_, h, ?_, by simp only [advance_mem, mem_writeReg64, setMem_mem], ?_⟩
  · exact c2.regsOnly (by simp only [advance_mem, mem_writeReg64, setMem_mem])
      (by simp only [advance_status, status_writeReg64, setMem_status])
      (by simp only [advance_sp, sp_writeReg64_gpr, setMem_sp]) (fun j _ => by cases t; rfl)
  · refine ⟨by rw [advance_pc, pc_writeReg64, setMem_pc, pc, pc_next], ?_, ?_, rfl⟩
    · rw [advance_read, read_write_eq _ _ _ hn]
    · intro j hj
      rw [advance_read, read_write_ne _ _ _ _ hn hj, setMem_read]

theorem step_strb_off {t : State} {o : Nat} {rt n : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .B8 (.gpr rt) (.Offset (.gpr n) off)))
    (writable : t.mem.canWrite (t.readReg64 (.gpr n) + off) 1 = true) (region : W (t.readReg64 (.gpr n) + off)) :
    ∃ u, Seg base sha ret t u [bev base o s.sp true (t.readReg64 (.gpr n) + off) 1] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write8 (t.readReg64 (.gpr n) + off) ((t.readReg64 (.gpr rt)).truncate 8) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_strb_off _ _ _ _ _ writable] at h
  have ev : mkEvent sha (.str .B8 (.gpr rt) (.Offset (.gpr n) off)) t =
      bev base o s.sp true (t.readReg64 (.gpr n) + off) 1 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, bev, pc, c.sp, MemWidth.bytes]
  rw [ev] at h
  exact ⟨_, h, ctx_store8 c _ _ writable region, by rw [advance_pc, setMem_pc, pc, pc_next],
    by rw [advance_mem, setMem_mem], fun j => by rw [advance_read, setMem_read], rfl⟩

theorem step_sturb {t : State} {o : Nat} {rt n : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .B8 (.gpr rt) (.UnscaledOffset (.gpr n) off)))
    (writable : t.mem.canWrite (t.readReg64 (.gpr n) + off) 1 = true) (region : W (t.readReg64 (.gpr n) + off)) :
    ∃ u, Seg base sha ret t u [bev base o s.sp true (t.readReg64 (.gpr n) + off) 1] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write8 (t.readReg64 (.gpr n) + off) ((t.readReg64 (.gpr rt)).truncate 8) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_sturb _ _ _ _ _ writable] at h
  have ev : mkEvent sha (.str .B8 (.gpr rt) (.UnscaledOffset (.gpr n) off)) t =
      bev base o s.sp true (t.readReg64 (.gpr n) + off) 1 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, bev, pc, c.sp, MemWidth.bytes]
  rw [ev] at h
  exact ⟨_, h, ctx_store8 c _ _ writable region, by rw [advance_pc, setMem_pc, pc, pc_next],
    by rw [advance_mem, setMem_mem], fun j => by rw [advance_read, setMem_read], rfl⟩

theorem step_ldurb {t : State} {o : Nat} {rd n : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W32 .B8 false (.gpr rd) (.UnscaledOffset (.gpr n) off))) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) (readable : t.mem.canRead (t.readReg64 (.gpr n) + off) 1 = true) :
    ∃ u, Seg base sha ret t u [bev base o s.sp false (t.readReg64 (.gpr n) + off) 1] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd ((t.mem.read8 (t.readReg64 (.gpr n) + off)).zeroExtend 64) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_ldurb _ _ _ _ _ readable) hF h31
  have ev : mkEvent sha (.ldr .W32 .B8 false (.gpr rd) (.UnscaledOffset (.gpr n) off)) t =
      bev base o s.sp false (t.readReg64 (.gpr n) + off) 1 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, bev, pc, c.sp, MemWidth.bytes]
  rw [ev] at h
  exact ⟨u, h, cu, r⟩

/-- `Ctx` after a store of four bytes at `a`, bytes of `W`. -/
theorem ctx_store32 {t : State} (c : Ctx base sha s F W t) (a v : BitVec 64) (w : t.mem.canWrite a 4 = true)
    (region : ∀ p, Within a 4 p → W p) :
    Ctx base sha s F W ((t.setMem (t.mem.write32 a (v.truncate 32))).advancePC) := by
  refine ⟨?_, c.running, c.sp, fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
  · rw [advance_mem, setMem_mem]; exact linked_writeW c.linked _ _ w
  · rw [advance_mem, setMem_mem]; exact c.keep.trans (keep_writeSized t.mem .W32 a v)
  · intro p hp
    have n := fun k (hk : k < 4) => ne_of_not_within (fun hw => hp (region p hw)) hk
    rw [advance_mem, setMem_mem]
    simp only [Arm64.Memory.write32, read8_write8]
    rw [if_neg (n 3 (by omega)), if_neg (n 2 (by omega)), if_neg (n 1 (by omega)),
      if_neg (by have := n 0 (by omega); simpa using this)]
    exact c.same p hp

theorem step_str_w_reg {t : State} {o : Nat} {rt n k : BitVec 5} {amount : Nat}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .W32 (.gpr rt) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)))
    (writable : t.mem.canWrite (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) 4 = true)
    (region : ∀ p, Within (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) 4 p → W p) :
    ∃ u, Seg base sha ret t u [bev base o s.sp true (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) 4] ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write32 (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount))
        ((t.readReg64 (.gpr rt)).truncate 32) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_str_w_reg _ _ _ _ _ _ writable] at h
  have ev : mkEvent sha (.str .W32 (.gpr rt) (.RegOffset (.gpr n) (.gpr k) .UXTX amount)) t =
      bev base o s.sp true (t.readReg64 (.gpr n) + (t.readReg64 (.gpr k) <<< amount)) 4 := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, extendVal, bev, pc, c.sp,
      MemWidth.bytes]
  rw [ev] at h
  exact ⟨_, h, ctx_store32 c _ _ writable region, by rw [advance_pc, setMem_pc, pc, pc_next],
    by rw [advance_mem, setMem_mem], fun j => by rw [advance_read, setMem_read], rfl⟩

end Ssz.ARM64.ssz_decode_value
