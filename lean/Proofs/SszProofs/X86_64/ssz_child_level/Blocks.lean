import SszProofs.X86_64.ssz_child_level.Entry

/-! The straight blocks of `ssz_child_level`, over any live state: final registers,
memory, RIP and flags, data accesses, and the RSP of every state. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

/-- Offsets 0x0e to 0x22: the arguments and the mode compare with `SSZ_MODE_FIXED`. -/
def pre : List Instr := [movR .rbx .rdi, movR .r12 .rsi, ld .r13 .rdx 0 3, movR .r14 .rcx, ld .rax .r12 0 4, cmpI .rax 1]
/-- Offsets 0x24 to 0x49: fixed mode. -/
def fixB : List Instr :=
  [ld .rax .r12 0x20 5, imul2 .rax .r13, addM .rax .r12 0x18 5, stR .rsp .rax 0 4, stR .rsp .rax 8 5,
   stI .rsp 0x10 0 9, ld .rsi .r12 0x10 5]
/-- Offsets 0x54 to 0x5e: the walk fields and the restart compare. -/
def varA : List Instr := [ld .rcx .r12 0x40 5, ld .rdx .r12 0x48 5, cmpR .r13 .rcx]
/-- Offsets 0x63 to 0x65: restart the walk. -/
def varB : List Instr := [zeroD .rcx, ld .rdx .r12 0x18 5]
/-- Offsets 0x6f to 0x72: one walk step. -/
def stepB : List Instr := [addM .rdx .rdx 0 3, incI .rcx]
/-- Offsets 0x77 to 0x93: label 4. -/
def varC : List Instr :=
  [stR .r12 .rcx 0x40 5, stR .r12 .rdx 0x48 5, stR .rsp .rdx 0 4, stR .rsp .rdx 8 5, stI .rsp 0x10 1 9,
   ld .rsi .r12 0x10 5]
/-- Offsets 0xd7 to 0x110: label 6, fields mode. -/
def fldB : List Instr :=
  [ld .rax .r12 0x10 5, ld .rax .rax 0x10 4, addR .rax .r13, shlI .rax 5, addM .rax .rbx 8 4, ld .rcx .r12 0x18 5,
   ld .rdx .rax 8 4, addR .rdx .rcx, stR .rsp .rdx 0 4, stR .rsp .rcx 8 5, stI .rsp 0x10 0 9, ld .rsi .rax 0 3,
   imul3 .rsi .rsi 0x48, addM .rsi .rbx 0 3]
/-- Offsets 0x113 to 0xdc: label 9, the arguments of `ssz_value_level`. -/
def argB : List Instr := [movR .rdi .rbx, movR .rdx .rsp, movR .rcx .r14]

theorem l_pre : listed cl 0x0e pre = true := by decide +kernel
theorem l_fix : listed cl 0x24 fixB = true := by decide +kernel
theorem l_varA : listed cl 0x54 varA = true := by decide +kernel
theorem l_varB : listed cl 0x63 varB = true := by decide +kernel
theorem l_step : listed cl 0x6f stepB = true := by decide +kernel
theorem l_varC : listed cl 0x77 varC = true := by decide +kernel
theorem l_fld : listed cl 0xd7 fldB = true := by decide +kernel
theorem l_arg : listed cl 0x113 argB = true := by decide +kernel

theorem rip_add (x : Val) (a b : Nat) : x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem plain_of (blk : List Instr) (h : blk.all (fun i => !Crypto.X86_64.isReturn i && !isCall i) = true) :
    ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  intro i hi
  have := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem pre_facts :
    (runBlock pre s).ms = none ∧ (runBlock pre s).rip = s.rip + BitVec.ofNat 64 20 ∧
    (runBlock pre s).regs = (((((s.regs.set .rbx (s.regs.get .rdi)).set .r12 (s.regs.get .rsi)).set .r13
      (s.mem.readSize .q (s.regs.get .rdx + 0))).set .r14 (s.regs.get .rcx)).set .rax
      (s.mem.readSize .q (s.regs.get .rsi + 0))) ∧
    (runBlock pre s).mem = s.mem ∧
    (runBlock pre s).flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .rsi + 0)) 1 s.flags := by
  simp only [runBlock, pre, List.foldl, ld, movR, cmpI]
  simp only [movLoad_step, movReg_step, cmpRegImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Regs.get_set_ne]

theorem pre_access :
    accessList (observe s pre) = [⟨false, s.regs.get .rdx + 0, 8⟩, ⟨false, s.regs.get .rsi + 0, 8⟩] := by
  simp only [observe, pre, ld, movR, cmpI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movReg_step, live, accessOf_load, accessOf_movReg,
    accessOf_cmpRI, Regs.get_set_ne]

theorem pre_rsp : ∀ x ∈ observe s pre, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, pre, ld, movR, cmpI]
  simp (config := {decide := true}) [movLoad_step, movReg_step, live, Regs.get_set_ne]

theorem pre_straight (link : Link) (text : TextLoaded link s.mem) : Straight link pre s := by
  simp only [Straight, pre, ld, movR, cmpI]
  simp [movLoad_step, movReg_step, cmpRegImm_step, live, text]

theorem pre_df : (runBlock pre s).flags.df = s.flags.df := by
  rw [(pre_facts s live).2.2.2.2, df_sub]

/-! ## Fixed mode -/

/-- The slot address of fixed mode. -/
def fixP (s : Cpu) : Val :=
  s.mem.readSize .q (s.regs.get .r12 + 0x20) * s.regs.get .r13 + s.mem.readSize .q (s.regs.get .r12 + 0x18)

def fixM (s : Cpu) : Mem :=
  ((s.mem.writeSize .q (s.regs.get .rsp + 0) (fixP s)).writeSize .q (s.regs.get .rsp + 8) (fixP s)).writeSize .q
    (s.regs.get .rsp + 0x10) 0

theorem fix_facts :
    (runBlock fixB s).ms = none ∧ (runBlock fixB s).rip = s.rip + BitVec.ofNat 64 37 ∧
    (runBlock fixB s).regs = ((s.regs.set .rax (fixP s)).set .rsi ((fixM s).readSize .q (s.regs.get .r12 + 0x10))) ∧
    (runBlock fixB s).mem = fixM s ∧ (runBlock fixB s).flags.df = s.flags.df := by
  simp only [runBlock, fixB, List.foldl, ld, imul2, addM, stR, stI]
  simp only [movLoad_step, imul2_step, addRMd_step, movStore_step, stImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [Regs.get_set_ne, fixP, fixM, df_add, df_mul]

theorem fix_access :
    accessList (observe s fixB) = [⟨false, s.regs.get .r12 + 0x20, 8⟩, ⟨false, s.regs.get .r12 + 0x18, 8⟩,
      ⟨true, s.regs.get .rsp + 0, 8⟩, ⟨true, s.regs.get .rsp + 8, 8⟩, ⟨true, s.regs.get .rsp + 0x10, 8⟩,
      ⟨false, s.regs.get .r12 + 0x10, 8⟩] := by
  simp only [observe, fixB, ld, imul2, addM, stR, stI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, imul2_step, addRMd_step, movStore_step, stImm_step, live,
    accessOf_load, accessOf_store, accessOf_stImm, accessOf_addRMd, accessOf_imulr, Regs.get_set_ne]

theorem fix_rsp : ∀ x ∈ observe s fixB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, fixB, ld, imul2, addM, stR, stI]
  simp (config := {decide := true}) [movLoad_step, imul2_step, addRMd_step, movStore_step, stImm_step, live,
    Regs.get_set_ne]

theorem fix_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10] → TextApart link (s.regs.get .rsp + d)) : Straight link fixB s := by
  have t0 : TextApart link (s.regs.get .rsp) := by simpa using ta 0 (by simp)
  have t8 : TextApart link (s.regs.get .rsp + 8#64) := ta 8 (by simp)
  have t16 : TextApart link (s.regs.get .rsp + 16#64) := ta 0x10 (by simp)
  simp only [Straight, fixB, ld, imul2, addM, stR, stI]
  simp [movLoad_step, imul2_step, addRMd_step, movStore_step, stImm_step, live, text,
    textLoaded_store t0, textLoaded_store t8, textLoaded_store t16]

/-! ## Variable mode -/

theorem varA_facts :
    (runBlock varA s).ms = none ∧ (runBlock varA s).rip = s.rip + BitVec.ofNat 64 13 ∧
    (runBlock varA s).regs = ((s.regs.set .rcx (s.mem.readSize .q (s.regs.get .r12 + 0x40))).set .rdx
      (s.mem.readSize .q (s.regs.get .r12 + 0x48))) ∧
    (runBlock varA s).mem = s.mem ∧
    (runBlock varA s).flags = Flags.sub .q (s.regs.get .r13) (s.mem.readSize .q (s.regs.get .r12 + 0x40)) s.flags := by
  simp only [runBlock, varA, List.foldl, ld, cmpR]
  simp only [movLoad_step, cmpRegReg_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Regs.get_set_ne]

theorem varA_access :
    accessList (observe s varA) = [⟨false, s.regs.get .r12 + 0x40, 8⟩, ⟨false, s.regs.get .r12 + 0x48, 8⟩] := by
  simp only [observe, varA, ld, cmpR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, live, accessOf_load, accessOf_cmpRR, Regs.get_set_ne]

theorem varA_rsp : ∀ x ∈ observe s varA, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, varA, ld, cmpR]
  simp (config := {decide := true}) [movLoad_step, live, Regs.get_set_ne]

theorem varA_straight (link : Link) (text : TextLoaded link s.mem) : Straight link varA s := by
  simp only [Straight, varA, ld, cmpR]
  simp [movLoad_step, cmpRegReg_step, live, text]

theorem varB_facts :
    (runBlock varB s).ms = none ∧ (runBlock varB s).rip = s.rip + BitVec.ofNat 64 7 ∧
    (runBlock varB s).regs = ((s.regs.set .rcx 0).set .rdx (s.mem.readSize .q (s.regs.get .r12 + 0x18))) ∧
    (runBlock varB s).mem = s.mem ∧ (runBlock varB s).flags.df = s.flags.df := by
  simp only [runBlock, varB, List.foldl, ld, zeroD]
  simp only [movLoad_step, zeroD_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [Regs.get_set_ne, df_logic]

theorem varB_access : accessList (observe s varB) = [⟨false, s.regs.get .r12 + 0x18, 8⟩] := by
  simp only [observe, varB, ld, zeroD, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [zeroD_step, live, accessOf_load, accessOf_binRegReg, Regs.get_set_ne]

theorem varB_rsp : ∀ x ∈ observe s varB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, varB, ld, zeroD]
  simp (config := {decide := true}) [zeroD_step, live, Regs.get_set_ne]

theorem varB_straight (link : Link) (text : TextLoaded link s.mem) : Straight link varB s := by
  simp only [Straight, varB, ld, zeroD]
  simp [movLoad_step, zeroD_step, live, text]

theorem step_facts :
    (runBlock stepB s).ms = none ∧ (runBlock stepB s).rip = s.rip + BitVec.ofNat 64 6 ∧
    (runBlock stepB s).regs = ((s.regs.set .rdx (s.regs.get .rdx + s.mem.readSize .q (s.regs.get .rdx + 0))).set .rcx
      (s.regs.get .rcx + 1#64)) ∧
    (runBlock stepB s).mem = s.mem ∧ (runBlock stepB s).flags.df = s.flags.df := by
  simp only [runBlock, stepB, List.foldl, addM, incI]
  simp only [addRMd_step, inc_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [Regs.get_set_ne, df_add, df_inc]

theorem step_access : accessList (observe s stepB) = [⟨false, s.regs.get .rdx + 0, 8⟩] := by
  simp only [observe, stepB, addM, incI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [addRMd_step, live, accessOf_addRMd, accessOf_inc]

theorem step_rsp : ∀ x ∈ observe s stepB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, stepB, addM, incI]
  simp (config := {decide := true}) [addRMd_step, live, Regs.get_set_ne]

theorem step_straight (link : Link) (text : TextLoaded link s.mem) : Straight link stepB s := by
  simp only [Straight, stepB, addM, incI]
  simp [addRMd_step, inc_step, live, text]

def varM (s : Cpu) : Mem :=
  ((((s.mem.writeSize .q (s.regs.get .r12 + 0x40) (s.regs.get .rcx)).writeSize .q (s.regs.get .r12 + 0x48)
    (s.regs.get .rdx)).writeSize .q (s.regs.get .rsp + 0) (s.regs.get .rdx)).writeSize .q (s.regs.get .rsp + 8)
    (s.regs.get .rdx)).writeSize .q (s.regs.get .rsp + 0x10) 1

theorem varC_facts :
    (runBlock varC s).ms = none ∧ (runBlock varC s).rip = s.rip + BitVec.ofNat 64 33 ∧
    (runBlock varC s).regs = s.regs.set .rsi ((varM s).readSize .q (s.regs.get .r12 + 0x10)) ∧
    (runBlock varC s).mem = varM s ∧ (runBlock varC s).flags = s.flags := by
  simp only [runBlock, varC, List.foldl, ld, stR, stI]
  simp only [movLoad_step, movStore_step, stImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [Regs.get_set_ne, varM]

theorem varC_access :
    accessList (observe s varC) = [⟨true, s.regs.get .r12 + 0x40, 8⟩, ⟨true, s.regs.get .r12 + 0x48, 8⟩,
      ⟨true, s.regs.get .rsp + 0, 8⟩, ⟨true, s.regs.get .rsp + 8, 8⟩, ⟨true, s.regs.get .rsp + 0x10, 8⟩,
      ⟨false, s.regs.get .r12 + 0x10, 8⟩] := by
  simp only [observe, varC, ld, stR, stI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movStore_step, stImm_step, live, accessOf_load, accessOf_store,
    accessOf_stImm]

theorem varC_rsp : ∀ x ∈ observe s varC, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, varC, ld, stR, stI]
  simp (config := {decide := true}) [movStore_step, stImm_step, live]

theorem varC_straight (link : Link) (text : TextLoaded link s.mem)
    (tl : ∀ d : Val, d ∈ [(0x40 : Val), 0x48] → TextApart link (s.regs.get .r12 + d))
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10] → TextApart link (s.regs.get .rsp + d)) : Straight link varC s := by
  have l0 : TextApart link (s.regs.get .r12 + 64#64) := tl 0x40 (by simp)
  have l8 : TextApart link (s.regs.get .r12 + 72#64) := tl 0x48 (by simp)
  have t0 : TextApart link (s.regs.get .rsp) := by simpa using ta 0 (by simp)
  have t8 : TextApart link (s.regs.get .rsp + 8#64) := ta 8 (by simp)
  have t16 : TextApart link (s.regs.get .rsp + 16#64) := ta 0x10 (by simp)
  simp only [Straight, varC, ld, stR, stI]
  simp [movLoad_step, movStore_step, stImm_step, live, text, textLoaded_store l0, textLoaded_store l8,
    textLoaded_store t0, textLoaded_store t8, textLoaded_store t16]

/-! ## Fields mode -/

/-- The field record address of fields mode. -/
def fldA (s : Cpu) : Val :=
  ((s.mem.readSize .q (s.mem.readSize .q (s.regs.get .r12 + 0x10) + 0x10) + s.regs.get .r13) <<< 5) +
    s.mem.readSize .q (s.regs.get .rbx + 8)

def fldC (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .r12 + 0x18)

def fldM (s : Cpu) : Mem :=
  ((s.mem.writeSize .q (s.regs.get .rsp + 0) (s.mem.readSize .q (fldA s + 8) + fldC s)).writeSize .q
    (s.regs.get .rsp + 8) (fldC s)).writeSize .q (s.regs.get .rsp + 0x10) 0

def fldN (s : Cpu) : Val := (fldM s).readSize .q (fldA s + 0) * 0x48 + (fldM s).readSize .q (s.regs.get .rbx + 0)

theorem fld_facts :
    (runBlock fldB s).ms = none ∧ (runBlock fldB s).rip = s.rip + BitVec.ofNat 64 60 ∧
    (runBlock fldB s).regs = ((((s.regs.set .rax (fldA s)).set .rcx (fldC s)).set .rdx
      (s.mem.readSize .q (fldA s + 8) + fldC s)).set .rsi (fldN s)) ∧
    (runBlock fldB s).mem = fldM s ∧ (runBlock fldB s).flags.df = s.flags.df := by
  simp only [runBlock, fldB, List.foldl, ld, addR, shlI, addM, stR, stI, imul3]
  simp (config := {decide := true}) only [movLoad_step, addRR_step, shlRI_step, addRMd_step, movStore_step,
    stImm_step, imul3_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [Regs.get_set_ne, fldA, fldC, fldM, fldN, df_add, df_mul, df_shift]

theorem fld_access :
    accessList (observe s fldB) = [⟨false, s.regs.get .r12 + 0x10, 8⟩,
      ⟨false, s.mem.readSize .q (s.regs.get .r12 + 0x10) + 0x10, 8⟩, ⟨false, s.regs.get .rbx + 8, 8⟩,
      ⟨false, s.regs.get .r12 + 0x18, 8⟩, ⟨false, fldA s + 8, 8⟩,
      ⟨true, s.regs.get .rsp + 0, 8⟩, ⟨true, s.regs.get .rsp + 8, 8⟩, ⟨true, s.regs.get .rsp + 0x10, 8⟩,
      ⟨false, fldA s + 0, 8⟩, ⟨false, s.regs.get .rbx + 0, 8⟩] := by
  simp only [observe, fldB, ld, addR, shlI, addM, stR, stI, imul3, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, addRR_step, shlRI_step, addRMd_step, movStore_step,
    stImm_step, imul3_step, live, accessOf_load, accessOf_store, accessOf_stImm, accessOf_addRMd, accessOf_imulr,
    accessOf_shl, accessOf_binRegReg, Regs.get_set_ne, fldA, fldC]

theorem fld_rsp : ∀ x ∈ observe s fldB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, fldB, ld, addR, shlI, addM, stR, stI, imul3]
  simp (config := {decide := true}) [movLoad_step, addRR_step, shlRI_step, addRMd_step, movStore_step,
    stImm_step, imul3_step, live, Regs.get_set_ne]

theorem fld_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10] → TextApart link (s.regs.get .rsp + d)) : Straight link fldB s := by
  have t0 : TextApart link (s.regs.get .rsp) := by simpa using ta 0 (by simp)
  have t8 : TextApart link (s.regs.get .rsp + 8#64) := ta 8 (by simp)
  have t16 : TextApart link (s.regs.get .rsp + 16#64) := ta 0x10 (by simp)
  simp only [Straight, fldB, ld, addR, shlI, addM, stR, stI, imul3]
  simp (config := {decide := true}) [movLoad_step, addRR_step, shlRI_step, addRMd_step, movStore_step,
    stImm_step, imul3_step, live, text, textLoaded_store t0, textLoaded_store t8, textLoaded_store t16]

/-! ## Label 9 -/

theorem arg_facts :
    (runBlock argB s).ms = none ∧ (runBlock argB s).rip = s.rip + BitVec.ofNat 64 9 ∧
    (runBlock argB s).regs = ((s.regs.set .rdi (s.regs.get .rbx)).set .rdx (s.regs.get .rsp)).set .rcx
      (s.regs.get .r14) ∧
    (runBlock argB s).mem = s.mem ∧ (runBlock argB s).flags = s.flags := by
  simp only [runBlock, argB, List.foldl, movR]
  simp only [movReg_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Regs.get_set_ne]

theorem arg_access : accessList (observe s argB) = [] := by
  simp only [observe, argB, movR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [movReg_step, live, accessOf_movReg]

theorem arg_rsp : ∀ x ∈ observe s argB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, argB, movR]
  simp (config := {decide := true}) [movReg_step, live, Regs.get_set_ne]

theorem arg_straight (link : Link) (text : TextLoaded link s.mem) : Straight link argB s := by
  simp only [Straight, argB, movR]
  simp [movReg_step, live, text]

end

end Ssz.X86_64.ssz_child_level
