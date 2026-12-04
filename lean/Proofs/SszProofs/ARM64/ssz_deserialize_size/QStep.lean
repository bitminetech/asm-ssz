import SszProofs.ARM64.MerkleRecStep
import SszProofs.ARM64.MerkleRecCopy
import SszProofs.ARM64.MerkleRecCall
import SszProofs.ARM64.ssz_deserialize_size.QPlain

/-!
One traced step at a word of `ssz_level_leaf`, `ssz_level_root` or
`ssz_subtree_root`, for each instruction form of their bodies (the lemmas of
`ssz_value_level/Step.lean` over this text range).

`Ctx base sha s F W t`: the facts that hold at every instruction of a stretch
that starts at state `s`: the images linked, the machine running, SP as in
`s`, every general register `j` with `F j` as in `s`, the permissions of `s`
kept, and every byte outside `W` as in `s`.

Each `step_*` lemma takes `Ctx` at a word, gives the call segment of that word
with its event in closed form, `Ctx` after it, and the registers, memory and
flags after it.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write64 RegOut regOut_write FlagOut JumpOut pc_next pc_jump
  subFlags exec_cbz exec_b exec_bcond exec_clz exec_add_reg exec_sub_reg exec_cmp_reg exec_str_off xzr_read)

set_option maxRecDepth 100000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem qplain_facts {o : Nat} (ho : QPlain o) :
    o % 4 = 0 ∧ o < textBytes ∧ relocations.any (·.offset == o) = false := by
  obtain ⟨h1, h2, h3⟩ := ho
  refine ⟨h3, by have : textBytes = 10416 := rfl; omega, ?_⟩
  simp only [relocations, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  constructor <;> (intro h; omega)

theorem qfetch_at {t : State} {o : Nat} {i : Instr} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (ho : QPlain o) (code : instrAt o = some i) : (program base sha).fetchMem t.mem t.pc = some i := by
  obtain ⟨al, it, pl⟩ := qplain_facts ho
  rw [pc]
  exact loaded_fetch_of_fetch c.linked.library ((fetch_plain base sha o al it pl).trans code)

/-- One plain step as a call segment. -/
theorem qseg_one {t : State} {o : Nat} {i : Instr} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (ho : QPlain o) (code : instrAt o = some i) (nr : retInstr i = false) (nc : callInstr i = false := by first | rfl | decide) :
    Seg base sha ret t ((program base sha).evalInst i t) [mkEvent sha i t] := by
  obtain ⟨al, it, pl⟩ := qplain_facts ho
  exact seg_plain c.linked c.running pc al it pl code nr (Seg.nil _) nc

/-! ## Events -/

/-! ## Register steps -/

/-- A step at a plain word that writes one general register. -/
theorem qstep_reg {t : State} {o : Nat} {i : Instr} {rd : BitVec 5} {v : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (eval : (program base sha).evalInst i t = (t.writeReg64 (.gpr rd) v).advancePC)
    (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) (nc : callInstr i = false := by first | rfl | decide) :
    ∃ u, Seg base sha ret t u [mkEvent sha i t] ∧ Ctx base sha s F W u ∧ RegOut base o t u rd v := by
  have h := qseg_one (ret := ret) c pc ho code nr (nc := nc)
  rw [eval] at h
  exact ⟨_, h, ctx_write c rd v hF h31, regOut_write pc rd v h31⟩

theorem qstep_plainReg {t : State} {o : Nat} {i : Instr} {rd : BitVec 5} {v : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (eval : (program base sha).evalInst i t = (t.writeReg64 (.gpr rd) v).advancePC)
    (ev : mkEvent sha i t = plainEvent t.pc t.sp) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) (nc : callInstr i = false := by first | rfl | decide) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ RegOut base o t u rd v := by
  obtain ⟨u, h, cu, r⟩ := qstep_reg (ret := ret) c pc ho code nr eval hF h31 (nc := nc)
  rw [plain_event _ c pc ev] at h
  exact ⟨u, h, cu, r⟩

theorem qstep_movz {t : State} {o : Nat} {rd : BitVec 5} {imm : BitVec 16}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.moveWide .W64 .MOVZ (.gpr rd) imm 0)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (imm.zeroExtend 64) :=
  qstep_plainReg c pc ho code rfl (exec_movz _ _ _ _) rfl hF h31

theorem qstep_mov {t : State} {o : Nat} {rd : BitVec 5} {rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.logicalShift .W64 .ORR (.gpr rd) .xzr rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ RegOut base o t u rd (t.readReg64 rm) :=
  qstep_plainReg c pc ho code rfl (exec_mov_reg _ _ _ _) rfl hF h31

theorem qstep_addi {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.addSubImm .W64 .ADD (.gpr rd) rn imm false)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn + imm.zeroExtend 64) :=
  qstep_plainReg c pc ho code rfl (exec_add_imm _ _ _ _ _) rfl hF h31

theorem qstep_addr {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.addSubShift .W64 .ADD (.gpr rd) rn rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn + t.readReg64 rm) :=
  qstep_plainReg c pc ho code rfl (exec_add_reg _ _ _ _ _) rfl hF h31

theorem qstep_addl {t : State} {o k : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.addSubShift .W64 .ADD (.gpr rd) rn rm .LSL k)) (hk : k < 64)
    (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn + (t.readReg64 rm <<< k)) :=
  qstep_plainReg c pc ho code rfl (exec_add_lsl _ _ _ _ _ _ hk) rfl hF h31

theorem qstep_subr {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.addSubShift .W64 .SUB (.gpr rd) rn rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn - t.readReg64 rm) :=
  qstep_plainReg c pc ho code rfl (exec_sub_reg _ _ _ _ _) rfl hF h31

theorem qstep_clz {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.dataProc1 .W64 .CLZ (.gpr rd) rn)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (BitVec.ofNat 64 (countLeadingZeros (t.readReg64 rn))) :=
  qstep_plainReg c pc ho code rfl (exec_clz _ _ _ _) rfl hF h31

theorem qstep_csel {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.condSelect .W64 .CSEL (.gpr rd) .xzr rn .CC)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (if t.pstate.c = false then 0#64 else t.readReg64 rn) :=
  qstep_plainReg c pc ho code rfl (exec_csel_cc _ _ _ _) rfl hF h31

theorem qstep_madd {t : State} {o : Nat} {rd : BitVec 5} {rn rm ra : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.dataProc3 .W64 .MADD (.gpr rd) rn rm ra)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 ra + t.readReg64 rn * t.readReg64 rm) :=
  qstep_plainReg c pc ho code rfl (exec_madd _ _ _ _ _ _) rfl hF h31

theorem qstep_lsr {t : State} {o k : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.bitfield .W64 .UBFM (.gpr rd) rn k 63)) (hk : k < 63) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn >>> k) :=
  qstep_plainReg c pc ho code rfl (exec_lsr _ _ _ _ _ hk) rfl hF h31

theorem qstep_ldr {t : State} {o : Nat} {rd : BitVec 5} {b : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr b) off))) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) (readable : t.mem.canRead (t.readReg64 (.gpr b) + off) 8 = true) :
    ∃ u, Seg base sha ret t u [aev base o s.sp false (t.readReg64 (.gpr b) + off)] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.mem.read64 (t.readReg64 (.gpr b) + off)) := by
  obtain ⟨u, h, cu, r⟩ := qstep_reg (ret := ret) c pc ho code rfl (exec_ldr_off _ _ _ _ _ rfl readable) hF h31
  have ev : mkEvent sha (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr b) off)) t =
      aev base o s.sp false (t.readReg64 (.gpr b) + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, aev, pc, c.sp]
  rw [ev] at h
  exact ⟨u, h, cu, r⟩

/-! ## Flag steps -/

theorem qstep_subs {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.addSubImm .W64 .SUBS (.gpr rd) rn imm false)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      SubsOut base o t u rd (t.readReg64 rn - imm.zeroExtend 64) (subFlags (t.readReg64 rn) (imm.zeroExtend 64)) := by
  have h := qseg_one (ret := ret) c pc ho code rfl
  rw [exec_subs_imm, plain_event _ c pc rfl] at h
  refine ⟨_, h, ?_, ?_⟩
  · have cw := ctx_write c rd (t.readReg64 rn - imm.zeroExtend 64) hF h31
    exact cw.regsOnly rfl rfl rfl (fun j _ => rfl)
  · refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · show (t.writeReg64 (.gpr rd) (t.readReg64 rn - imm.zeroExtend 64)).pc + 4#64 = _
      rw [pc_writeReg64, pc, pc_next]
    · show (t.writeReg64 (.gpr rd) (t.readReg64 rn - imm.zeroExtend 64)).readReg64 (.gpr rd) = _
      rw [read_write_eq _ _ _ h31]
    · intro j hj
      show (t.writeReg64 (.gpr rd) (t.readReg64 rn - imm.zeroExtend 64)).readReg64 (.gpr j) = _
      rw [read_write_ne _ _ _ _ h31 hj]

theorem qstep_flags {t : State} {o : Nat} {i : Instr} {v : BitVec 64} {ps : PState}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (eval : (program base sha).evalInst i t = ((t.writeReg64 .xzr v).setPState ps).advancePC)
    (ev : mkEvent sha i t = plainEvent t.pc t.sp) (nc : callInstr i = false := by first | rfl | decide) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ FlagOut base o t u ps := by
  have h := qseg_one (ret := ret) c pc ho code nr (nc := nc)
  rw [eval, plain_event i c pc ev] at h
  refine ⟨_, h, c.regsOnly rfl rfl rfl (fun _ _ => rfl), ?_, rfl, fun j => rfl, rfl⟩
  show t.pc + 4#64 = _
  rw [pc, pc_next]

theorem qstep_cmp {t : State} {o : Nat} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0)) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      FlagOut base o t u (subFlags (t.readReg64 rn) (t.readReg64 rm)) :=
  qstep_flags c pc ho code rfl (exec_cmp_reg _ _ _ _) rfl

theorem qstep_cmpi {t : State} {o : Nat} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.addSubImm .W64 .SUBS .xzr rn imm false)) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      FlagOut base o t u (subFlags (t.readReg64 rn) (imm.zeroExtend 64)) :=
  qstep_flags c pc ho code rfl (exec_subs_imm _ _ _ _ _) rfl

/-! ## Branch steps -/

theorem qstep_goto {t : State} {o d : Nat} {i : Instr} {u : State}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (ev : mkEvent sha i t = plainEvent t.pc t.sp)
    (eval : (program base sha).evalInst i t = u) (upc : u.pc = base + BitVec.ofNat 64 d)
    (same : u = t.setPC u.pc ∨ u = t.advancePC) (nc : callInstr i = false := by first | rfl | decide) :
    Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have h := qseg_one (ret := ret) c pc ho code nr (nc := nc)
  rw [eval, plain_event i c pc ev] at h
  refine ⟨h, ?_, ?_⟩
  · rcases same with e | e <;> rw [e] <;> exact c.regsOnly rfl rfl rfl (fun _ _ => by cases t; rfl)
  · rcases same with e | e <;> rw [e] <;> exact ⟨by rw [← e]; exact upc, rfl, fun j => by cases t; rfl,
      by cases t; rfl⟩

theorem qstep_b {t : State} {o d : Nat} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.b off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, qstep_goto c pc ho code rfl rfl (exec_b _ _ _) upc (Or.inl (by rw [setPC_pc]))⟩

theorem qstep_cbz_taken {t : State} {o d : Nat} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.cbz .W64 false rt off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (zero : t.readReg64 rt = 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.cbz .W64 false rt off) t = t.setPC (t.pc + off) := by
    rw [exec_cbz, if_pos zero]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, qstep_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem qstep_cbz_next {t : State} {o : Nat} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.cbz .W64 false rt off)) (nz : t.readReg64 rt ≠ 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.cbz .W64 false rt off) t = t.advancePC := by
    rw [exec_cbz, if_neg nz]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, qstep_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

theorem qstep_bcond_taken {t : State} {o d : Nat} {cc : CondCode} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.bCond cc off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (holds : ConditionHolds cc t.pstate = true) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.bCond cc off) t = t.setPC (t.pc + off) := by
    rw [exec_bcond, if_pos holds]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, qstep_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem qstep_bcond_next {t : State} {o : Nat} {cc : CondCode} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.bCond cc off)) (fails : ConditionHolds cc t.pstate = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.bCond cc off) t = t.advancePC := by
    rw [exec_bcond, if_neg (by rw [fails]; decide)]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, qstep_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

/-! ## STR -/

theorem qstep_str {t : State} {o : Nat} {rt : Reg} {b : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.str .X64 rt (.Offset (.gpr b) off)))
    (writable : t.mem.canWrite (t.readReg64 (.gpr b) + off) 8 = true)
    (region : ∀ p, Within (t.readReg64 (.gpr b) + off) 8 p → W p) :
    ∃ u, Seg base sha ret t u [aev base o s.sp true (t.readReg64 (.gpr b) + off)] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write64 (t.readReg64 (.gpr b) + off) (t.readReg64 rt) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := qseg_one (ret := ret) c pc ho code rfl
  rw [exec_str_off _ _ _ _ _ rfl writable] at h
  have ev : mkEvent sha (.str .X64 rt (.Offset (.gpr b) off)) t =
      aev base o s.sp true (t.readReg64 (.gpr b) + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, aev, pc, c.sp]
  rw [ev] at h
  refine ⟨_, h, ?_, by rw [advance_pc, setMem_pc, pc, pc_next], by rw [advance_mem, setMem_mem],
    fun j => by rw [advance_read, setMem_read], rfl⟩
  refine ⟨?_, c.running, c.sp, fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
  · rw [advance_mem, setMem_mem]; exact linked_write64 c.linked _ _ writable
  · rw [advance_mem, setMem_mem]; exact c.keep.trans (keep_write64 _ _ _)
  · intro p hp
    rw [advance_mem, setMem_mem, read8_write64_out _ _ _ _ (fun hw => hp (region p hw))]
    exact c.same p hp

/-! ## RET -/

/-- The final RET through X30, which holds the caller's return address. -/
theorem qwalk_ret {t : State} {o : Nat} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (ho : QPlain o) (code : instrAt o = some (.ret (.gpr 30#5))) (hF : F 30 = true) :
    Walk base sha (s.readReg64 (.gpr 30#5)) t (t.setPC (s.readReg64 (.gpr 30#5))) [pev base o s.sp] := by
  have e30 : t.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := c.regs 30#5 hF
  have ev : mkEvent sha (.ret (.gpr 30#5)) t = pev base o s.sp := by
    apply plain_event _ c pc
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, plainEvent]
  have w := Walk.last (base := base) (sha := sha) (ret := s.readReg64 (.gpr 30#5)) c.running (qfetch_at c pc ho code)
    rfl (by rw [exec_ret, setPC_pc, e30]) (by rw [exec_ret, setPC_status]; exact c.running)
  rw [exec_ret, e30, ev] at w
  exact w

end Ssz.ARM64.MerkleRec
