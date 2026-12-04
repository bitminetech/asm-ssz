import SszProofs.ARM64.MerkleRecStep4
import SszProofs.ARM64.ssz_deserialize_size.QStep2

/-!
Traced steps of `ssz_level_leaf` under `MerkleRec.Ctx`: CBNZ (both ways), LSL #5,
CSEL of two registers on CC, SUB by an immediate, LDRB and STRB with post-index
(the byte copy of a packed leaf).
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write8 RegOut JumpOut pc_next pc_jump)

set_option maxRecDepth 100000

section
variable (prog : Program) (s : State)

end

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem qstep_cbnz_taken {t : State} {o d : Nat} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.cbz .W64 true rt off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (nz : t.readReg64 rt ≠ 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.cbz .W64 true rt off) t = t.setPC (t.pc + off) := by
    rw [exec_cbnz, if_neg nz]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, qstep_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem qstep_cbnz_next {t : State} {o : Nat} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.cbz .W64 true rt off)) (zero : t.readReg64 rt = 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.cbz .W64 true rt off) t = t.advancePC := by
    rw [exec_cbnz, if_pos zero]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, qstep_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

theorem qstep_lsl5 {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.bitfield .W64 .UBFM (.gpr rd) rn 59 58)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn <<< 5) :=
  qstep_plainReg c pc ho code rfl (exec_lsl5 _ _ _ _) rfl hF h31

theorem qstep_csel_rr {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.condSelect .W64 .CSEL (.gpr rd) rn rm .CC)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (if t.pstate.c = false then t.readReg64 rn else t.readReg64 rm) :=
  qstep_plainReg c pc ho code rfl (exec_csel_rr _ _ _ _ _) rfl hF h31

theorem qstep_subi {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.addSubImm .W64 .SUB (.gpr rd) rn imm false)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn - imm.zeroExtend 64) :=
  qstep_plainReg c pc ho code rfl (exec_sub_imm _ _ _ _ _) rfl hF h31

/-! ## Bytes -/

theorem qstep_ldrb_post {t : State} {o : Nat} {rt n : BitVec 5}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.ldr .W32 .B8 false (.gpr rt) (.PostIndex (.gpr n) 1#64))) (hFt : F rt.toNat = false)
    (hFn : F n.toNat = false) (ht : rt ≠ 31#5) (hn : n ≠ 31#5) (hne : rt ≠ n)
    (readable : t.mem.canRead (t.readReg64 (.gpr n)) 1 = true) :
    ∃ u, Seg base sha ret t u [bev base o s.sp false (t.readReg64 (.gpr n)) 1] ∧ Ctx base sha s F W u ∧
      u.mem = t.mem ∧ Reg2Out base o t u rt ((t.mem.read8 (t.readReg64 (.gpr n))).zeroExtend 64) n
        (t.readReg64 (.gpr n) + 1#64) := by
  have h := qseg_one (ret := ret) c pc ho code rfl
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

theorem qstep_strb_post {t : State} {o : Nat} {rt n : BitVec 5}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.str .B8 (.gpr rt) (.PostIndex (.gpr n) 1#64))) (hFn : F n.toNat = false)
    (hn : n ≠ 31#5) (writable : t.mem.canWrite (t.readReg64 (.gpr n)) 1 = true) (region : W (t.readReg64 (.gpr n))) :
    ∃ u, Seg base sha ret t u [bev base o s.sp true (t.readReg64 (.gpr n)) 1] ∧ Ctx base sha s F W u ∧
      u.mem = t.mem.write8 (t.readReg64 (.gpr n)) ((t.readReg64 (.gpr rt)).truncate 8) ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧ u.readReg64 (.gpr n) = t.readReg64 (.gpr n) + 1#64 ∧
      (∀ j, j ≠ n → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := qseg_one (ret := ret) c pc ho code rfl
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

end Ssz.ARM64.MerkleRec
