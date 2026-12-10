import SszProofs.ARM64.ssz_value_level.Exec
import SszProofs.ARM64.ssz_value_level.Code
import SszProofs.ARM64.ssz_verify_merkle_proof.Step

/-!
One traced step at a word of `ssz_value_level` or `ssz_child_level`, for each
instruction form of their bodies.

`Ctx base sha s F W t`: the facts that hold at every instruction of a stretch
that starts at state `s`: the images linked, the machine running, SP as in
`s`, every general register `j` with `F j` as in `s`, the permissions of `s`
kept, and every byte outside `W` as in `s`.

Each `step_*` lemma takes `Ctx` at a word, gives the call segment of that word
with its event in closed form, `Ctx` after it, and the registers, memory and
flags after it.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write64 RegOut regOut_write FlagOut JumpOut pc_next pc_jump
  subFlags exec_cbz exec_b exec_bcond exec_clz exec_add_reg exec_sub_reg exec_cmp_reg exec_str_off xzr_read)

set_option maxRecDepth 100000

/-- A word of `ssz_value_level`, `ssz_child_level` (128 to 967) or `ssz_active_fields_word`
(2160 to 2243): none is a relocation. -/
def Plain (o : Nat) : Prop := (128 ≤ o ∧ o < 968 ∨ 2160 ≤ o ∧ o < 2244) ∧ o % 4 = 0

instance (o : Nat) : Decidable (Plain o) := by unfold Plain; infer_instance

structure Ctx (base sha : BitVec 64) (s : State) (F : Nat → Bool) (W : BitVec 64 → Prop) (t : State) : Prop where
  linked : Linked base sha t.mem
  running : t.status = .Running
  sp : t.sp = s.sp
  regs : ∀ j : BitVec 5, F j.toNat = true → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)
  keep : Keep s.mem t.mem
  same : ∀ p, ¬W p → t.mem.read8 p = s.mem.read8 p

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem Ctx.start (linked : Linked base sha s.mem) (running : s.status = .Running) : Ctx base sha s F W s :=
  ⟨linked, running, rfl, fun _ _ => rfl, Ssz.ARM64.ssz_verify_merkle_proof.Keep.refl _, fun _ _ => rfl⟩

/-- `Ctx` for fewer fixed registers. -/
theorem Ctx.weaken {F' : Nat → Bool} {t : State} (c : Ctx base sha s F W t) (h : ∀ n, F' n = true → F n = true) :
    Ctx base sha s F' W t :=
  ⟨c.linked, c.running, c.sp, fun j hj => c.regs j (h _ hj), c.keep, c.same⟩

/-- `Ctx` after a step that changes registers other than SP and PC only. -/
theorem Ctx.regsOnly {t u : State} (c : Ctx base sha s F W t) (mem : u.mem = t.mem) (st : u.status = t.status)
    (sp : u.sp = t.sp) (regs : ∀ j : BitVec 5, F j.toNat = true → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) :
    Ctx base sha s F W u where
  linked := mem ▸ c.linked
  running := st ▸ c.running
  sp := sp ▸ c.sp
  regs := fun j h => (regs j h).trans (c.regs j h)
  keep := mem ▸ c.keep
  same := mem ▸ c.same

theorem plain_facts {o : Nat} (ho : Plain o) :
    o % 4 = 0 ∧ o < textBytes ∧ relocations.any (·.offset == o) = false := by
  obtain ⟨h12, h3⟩ := ho
  have : textBytes = 11728 := rfl
  rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h3, by omega, plain_at o h1 (by omega) h3⟩
  · exact ⟨h3, by omega, plain_at2 o h1 (by omega) h3⟩

theorem fetch_at {t : State} {o : Nat} {i : Instr} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (ho : Plain o) (code : instrAt o = some i) : (program base sha).fetchMem t.mem t.pc = some i := by
  obtain ⟨al, it, pl⟩ := plain_facts ho
  rw [pc]
  exact loaded_fetch_of_fetch c.linked.library ((fetch_plain base sha o al it pl).trans code)

/-- One plain step as a call segment. -/
theorem seg_one {t : State} {o : Nat} {i : Instr} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (ho : Plain o) (code : instrAt o = some i) (nr : retInstr i = false) (nc : callInstr i = false := by first | rfl | decide) :
    Seg base sha ret t ((program base sha).evalInst i t) [mkEvent sha i t] := by
  obtain ⟨al, it, pl⟩ := plain_facts ho
  exact seg_plain c.linked c.running pc al it pl code nr (Seg.nil _) nc

/-! ## Events -/

/-- An event without memory access or call. -/
def pev (base : BitVec 64) (o : Nat) (S : BitVec 64) : Event := plainEvent (base + BitVec.ofNat 64 o) S

/-- An event of one 8-byte access at `a`. -/
def aev (base : BitVec 64) (o : Nat) (S : BitVec 64) (write : Bool) (a : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 o, S, [⟨write, a, 8⟩], none⟩

theorem plain_event {t : State} {o : Nat} (i : Instr) (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (h : mkEvent sha i t = plainEvent t.pc t.sp) : mkEvent sha i t = pev base o s.sp := by
  rw [h, pc, c.sp]; rfl

/-! ## Register steps -/

theorem ne_of_free {F : Nat → Bool} {rd j : BitVec 5} (hF : F rd.toNat = false) (hj : F j.toNat = true) : j ≠ rd := by
  intro h; rw [h, hF] at hj; cases hj

theorem ctx_write {t : State} (c : Ctx base sha s F W t) (rd : BitVec 5) (v : BitVec 64) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) : Ctx base sha s F W ((t.writeReg64 (.gpr rd) v).advancePC) :=
  c.regsOnly (by rw [advance_mem, mem_writeReg64]) (by rw [advance_status, status_writeReg64])
    (by rw [advance_sp, sp_writeReg64_gpr])
    (fun j hj => by rw [advance_read, read_write_ne _ _ _ _ h31 (ne_of_free hF hj)])

/-- A step at a plain word that writes one general register. -/
theorem step_reg {t : State} {o : Nat} {i : Instr} {rd : BitVec 5} {v : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (eval : (program base sha).evalInst i t = (t.writeReg64 (.gpr rd) v).advancePC)
    (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) (nc : callInstr i = false := by first | rfl | decide) :
    ∃ u, Seg base sha ret t u [mkEvent sha i t] ∧ Ctx base sha s F W u ∧ RegOut base o t u rd v := by
  have h := seg_one (ret := ret) c pc ho code nr (nc := nc)
  rw [eval] at h
  exact ⟨_, h, ctx_write c rd v hF h31, regOut_write pc rd v h31⟩

theorem step_plainReg {t : State} {o : Nat} {i : Instr} {rd : BitVec 5} {v : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (eval : (program base sha).evalInst i t = (t.writeReg64 (.gpr rd) v).advancePC)
    (ev : mkEvent sha i t = plainEvent t.pc t.sp) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) (nc : callInstr i = false := by first | rfl | decide) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ RegOut base o t u rd v := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code nr eval hF h31 (nc := nc)
  rw [plain_event _ c pc ev] at h
  exact ⟨u, h, cu, r⟩

theorem step_movz {t : State} {o : Nat} {rd : BitVec 5} {imm : BitVec 16}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.moveWide .W64 .MOVZ (.gpr rd) imm 0)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (imm.zeroExtend 64) :=
  step_plainReg c pc ho code rfl (exec_movz _ _ _ _) rfl hF h31

theorem step_mov {t : State} {o : Nat} {rd : BitVec 5} {rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.logicalShift .W64 .ORR (.gpr rd) .xzr rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ RegOut base o t u rd (t.readReg64 rm) :=
  step_plainReg c pc ho code rfl (exec_mov_reg _ _ _ _) rfl hF h31

theorem step_addi {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubImm .W64 .ADD (.gpr rd) rn imm false)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn + imm.zeroExtend 64) :=
  step_plainReg c pc ho code rfl (exec_add_imm _ _ _ _ _) rfl hF h31

theorem step_addr {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubShift .W64 .ADD (.gpr rd) rn rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn + t.readReg64 rm) :=
  step_plainReg c pc ho code rfl (exec_add_reg _ _ _ _ _) rfl hF h31

theorem step_addl {t : State} {o k : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubShift .W64 .ADD (.gpr rd) rn rm .LSL k)) (hk : k < 64)
    (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn + (t.readReg64 rm <<< k)) :=
  step_plainReg c pc ho code rfl (exec_add_lsl _ _ _ _ _ _ hk) rfl hF h31

theorem step_subr {t : State} {o : Nat} {rd : BitVec 5} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubShift .W64 .SUB (.gpr rd) rn rm .LSL 0)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn - t.readReg64 rm) :=
  step_plainReg c pc ho code rfl (exec_sub_reg _ _ _ _ _) rfl hF h31

theorem step_subi {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubImm .W64 .SUB (.gpr rd) rn imm false)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn - imm.zeroExtend 64) :=
  step_plainReg c pc ho code rfl (exec_sub_imm _ _ _ _ _) rfl hF h31

theorem step_clz {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc1 .W64 .CLZ (.gpr rd) rn)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (BitVec.ofNat 64 (countLeadingZeros (t.readReg64 rn))) :=
  step_plainReg c pc ho code rfl (exec_clz _ _ _ _) rfl hF h31

theorem step_csel {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.condSelect .W64 .CSEL (.gpr rd) .xzr rn .CC)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (if t.pstate.c = false then 0#64 else t.readReg64 rn) :=
  step_plainReg c pc ho code rfl (exec_csel_cc _ _ _ _) rfl hF h31

theorem step_madd {t : State} {o : Nat} {rd : BitVec 5} {rn rm ra : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.dataProc3 .W64 .MADD (.gpr rd) rn rm ra)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 ra + t.readReg64 rn * t.readReg64 rm) :=
  step_plainReg c pc ho code rfl (exec_madd _ _ _ _ _ _) rfl hF h31

theorem step_lsr {t : State} {o k : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bitfield .W64 .UBFM (.gpr rd) rn k 63)) (hk : k < 63) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn >>> k) :=
  step_plainReg c pc ho code rfl (exec_lsr _ _ _ _ _ hk) rfl hF h31

theorem step_ldr {t : State} {o : Nat} {rd : BitVec 5} {b : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr b) off))) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) (readable : t.mem.canRead (t.readReg64 (.gpr b) + off) 8 = true) :
    ∃ u, Seg base sha ret t u [aev base o s.sp false (t.readReg64 (.gpr b) + off)] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.mem.read64 (t.readReg64 (.gpr b) + off)) := by
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl (exec_ldr_off _ _ _ _ _ rfl readable) hF h31
  have ev : mkEvent sha (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr b) off)) t =
      aev base o s.sp false (t.readReg64 (.gpr b) + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, aev, pc, c.sp]
  rw [ev] at h
  exact ⟨u, h, cu, r⟩

/-! ## Flag steps -/

/-- The facts of `subs rd, rn, #imm`: `rd` written and the flags set. -/
structure SubsOut (base : BitVec 64) (o : Nat) (t u : State) (rd : BitVec 5) (v : BitVec 64) (ps : PState) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o + 4)
  mem : u.mem = t.mem
  val : u.readReg64 (.gpr rd) = v
  other : ∀ j, j ≠ rd → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  pstate : u.pstate = ps

theorem step_subs {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubImm .W64 .SUBS (.gpr rd) rn imm false)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      SubsOut base o t u rd (t.readReg64 rn - imm.zeroExtend 64) (subFlags (t.readReg64 rn) (imm.zeroExtend 64)) := by
  have h := seg_one (ret := ret) c pc ho code rfl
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

theorem step_flags {t : State} {o : Nat} {i : Instr} {v : BitVec 64} {ps : PState}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (eval : (program base sha).evalInst i t = ((t.writeReg64 .xzr v).setPState ps).advancePC)
    (ev : mkEvent sha i t = plainEvent t.pc t.sp) (nc : callInstr i = false := by first | rfl | decide) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ FlagOut base o t u ps := by
  have h := seg_one (ret := ret) c pc ho code nr (nc := nc)
  rw [eval, plain_event i c pc ev] at h
  refine ⟨_, h, c.regsOnly rfl rfl rfl (fun _ _ => rfl), ?_, rfl, fun j => rfl, rfl⟩
  show t.pc + 4#64 = _
  rw [pc, pc_next]

theorem step_cmp {t : State} {o : Nat} {rn rm : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0)) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      FlagOut base o t u (subFlags (t.readReg64 rn) (t.readReg64 rm)) :=
  step_flags c pc ho code rfl (exec_cmp_reg _ _ _ _) rfl

theorem step_cmpi {t : State} {o : Nat} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubImm .W64 .SUBS .xzr rn imm false)) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      FlagOut base o t u (subFlags (t.readReg64 rn) (imm.zeroExtend 64)) :=
  step_flags c pc ho code rfl (exec_subs_imm _ _ _ _ _) rfl

theorem step_cmni {t : State} {o : Nat} {rn : Reg} {imm : BitVec 12}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.addSubImm .W64 .ADDS .xzr rn imm false)) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      FlagOut base o t u (addFlags (t.readReg64 rn) (imm.zeroExtend 64)) :=
  step_flags c pc ho code rfl (exec_cmn_imm _ _ _ _ _) rfl

/-! ## Branch steps -/

theorem step_goto {t : State} {o d : Nat} {i : Instr} {u : State}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (code : instrAt o = some i)
    (nr : retInstr i = false) (ev : mkEvent sha i t = plainEvent t.pc t.sp)
    (eval : (program base sha).evalInst i t = u) (upc : u.pc = base + BitVec.ofNat 64 d)
    (same : u = t.setPC u.pc ∨ u = t.advancePC) (nc : callInstr i = false := by first | rfl | decide) :
    Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have h := seg_one (ret := ret) c pc ho code nr (nc := nc)
  rw [eval, plain_event i c pc ev] at h
  refine ⟨h, ?_, ?_⟩
  · rcases same with e | e <;> rw [e] <;> exact c.regsOnly rfl rfl rfl (fun _ _ => by cases t; rfl)
  · rcases same with e | e <;> rw [e] <;> exact ⟨by rw [← e]; exact upc, rfl, fun j => by cases t; rfl,
      by cases t; rfl⟩

theorem step_b {t : State} {o d : Nat} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.b off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl (exec_b _ _ _) upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_cbz_taken {t : State} {o d : Nat} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.cbz .W64 false rt off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (zero : t.readReg64 rt = 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.cbz .W64 false rt off) t = t.setPC (t.pc + off) := by
    rw [exec_cbz, if_pos zero]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_cbz_next {t : State} {o : Nat} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.cbz .W64 false rt off)) (nz : t.readReg64 rt ≠ 0#64) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.cbz .W64 false rt off) t = t.advancePC := by
    rw [exec_cbz, if_neg nz]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

theorem step_bcond_taken {t : State} {o d : Nat} {cc : CondCode} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bCond cc off)) (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 d)
    (holds : ConditionHolds cc t.pstate = true) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base d t u := by
  have eval : (program base sha).evalInst (.bCond cc off) t = t.setPC (t.pc + off) := by
    rw [exec_bcond, if_pos holds]
  have upc : (t.setPC (t.pc + off)).pc = base + BitVec.ofNat 64 d := by
    rw [setPC_pc, pc, pc_jump base o d off hd]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inl (by rw [setPC_pc]))⟩

theorem step_bcond_next {t : State} {o : Nat} {cc : CondCode} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bCond cc off)) (fails : ConditionHolds cc t.pstate = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base (o + 4) t u := by
  have eval : (program base sha).evalInst (.bCond cc off) t = t.advancePC := by
    rw [exec_bcond, if_neg (by rw [fails]; decide)]
  have upc : t.advancePC.pc = base + BitVec.ofNat 64 (o + 4) := by rw [advance_pc, pc, pc_next]
  exact ⟨_, step_goto c pc ho code rfl rfl eval upc (Or.inr rfl)⟩

/-! ## STR -/

theorem step_str {t : State} {o : Nat} {rt : Reg} {b : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 rt (.Offset (.gpr b) off)))
    (writable : t.mem.canWrite (t.readReg64 (.gpr b) + off) 8 = true)
    (region : ∀ p, Within (t.readReg64 (.gpr b) + off) 8 p → W p) :
    ∃ u, Seg base sha ret t u [aev base o s.sp true (t.readReg64 (.gpr b) + off)] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write64 (t.readReg64 (.gpr b) + off) (t.readReg64 rt) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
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
theorem walk_ret {t : State} {o : Nat} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (ho : Plain o) (code : instrAt o = some (.ret (.gpr 30#5))) (hF : F 30 = true) :
    Walk base sha (s.readReg64 (.gpr 30#5)) t (t.setPC (s.readReg64 (.gpr 30#5))) [pev base o s.sp] := by
  have e30 : t.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := c.regs 30#5 hF
  have ev : mkEvent sha (.ret (.gpr 30#5)) t = pev base o s.sp := by
    apply plain_event _ c pc
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, plainEvent]
  have w := Walk.last (base := base) (sha := sha) (ret := s.readReg64 (.gpr 30#5)) c.running (fetch_at c pc ho code)
    rfl (by rw [exec_ret, setPC_pc, e30]) (by rw [exec_ret, setPC_status]; exact c.running)
  rw [exec_ret, e30, ev] at w
  exact w

end Ssz.ARM64.ssz_value_level
