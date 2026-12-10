import SszProofs.X86_64.ssz_child_level.Blocks

/-! The straight blocks of the positions mode of `ssz_child_level` (label 5, scan label 51,
found tail label 7): final registers, memory, RIP and flags, data accesses and RSP. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

/-- Offsets 0xa0 to 0xb4: the first field record of the container node. -/
def posHead : List Instr :=
  [ld .rcx .r12 0x10 5, ld .rdx .rcx 8 4, ld .rax .rcx 0x10 4, shlI .rax 5, addM .rax .rbx 8 4]
/-- Offsets 0xba to 0xc4: the position of the record. -/
def posLoad : List Instr := [ld .rcx .rax 0x18 4, shrI .rcx 8, cmpR .rcx .r13]
/-- Offsets 0xc7 to 0xce: the next record. -/
def posAdv : List Instr := [addI .rax 0x20, decI .rdx]
/-- Offsets 0xeb to 0x110: label 7, the slot of the found record. -/
def posFound : List Instr :=
  [ld .rcx .r12 0x18 5, ld .rdx .rax 8 4, addR .rdx .rcx, stR .rsp .rdx 0 4, stR .rsp .rcx 8 5, stI .rsp 0x10 0 9,
   ld .rsi .rax 0 3, imul3 .rsi .rsi 0x48, addM .rsi .rbx 0 3]

theorem l_posHead : listed cl 0xa0 posHead = true := by decide +kernel
theorem l_posLoad : listed cl 0xba posLoad = true := by decide +kernel
theorem l_posAdv : listed cl 0xc7 posAdv = true := by decide +kernel
theorem l_posFound : listed cl 0xeb posFound = true := by decide +kernel

theorem df_dec (sz : Size) (a : Val) (f : Flags) : (Flags.dec sz a f).df = f.df := by
  simp only [Flags.dec, Flags.fromResult]

theorem accessOf_shr (s : Cpu) (len : Nat) (a : GPR) (k : BitVec 8) :
    accessOf ⟨.shift .shr .q (.reg a) (.imm8 k), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem pos_testRR_step (a : GPR) (len : Nat) :
    X86.step ⟨.bin .test .q (.reg a) (.reg a), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.regs.get a) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q, Cpu.undefBit]

theorem pos_addRI_step (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg a) (.imm imm), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get a) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

/-- The head: the first record address and the record count. -/
def phN (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .r12 + 0x10)
def phA (s : Cpu) : Val :=
  ((s.mem.readSize .q (phN s + 0x10)) <<< 5) + s.mem.readSize .q (s.regs.get .rbx + 8)

theorem posHead_facts :
    (runBlock posHead s).ms = none ∧ (runBlock posHead s).rip = s.rip + BitVec.ofNat 64 21 ∧
    (runBlock posHead s).regs = (((s.regs.set .rcx (phN s)).set .rdx (s.mem.readSize .q (phN s + 8))).set .rax
      (phA s)) ∧
    (runBlock posHead s).mem = s.mem ∧ (runBlock posHead s).flags.df = s.flags.df := by
  simp only [runBlock, posHead, List.foldl, ld, addM, shlI]
  simp (config := {decide := true}) only [movLoad_step, shlRI_step, addRMd_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, trivial, ?_⟩ <;>
    simp (config := {decide := true}) [Regs.get_set_ne, phN, phA, df_add, df_shift]

theorem posHead_access :
    accessList (observe s posHead) = [⟨false, s.regs.get .r12 + 0x10, 8⟩, ⟨false, phN s + 8, 8⟩,
      ⟨false, phN s + 0x10, 8⟩, ⟨false, s.regs.get .rbx + 8, 8⟩] := by
  simp only [observe, posHead, ld, addM, shlI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, shlRI_step, addRMd_step, live, accessOf_load,
    accessOf_addRMd, accessOf_shl, Regs.get_set_ne, phN]

theorem posHead_rsp : ∀ x ∈ observe s posHead, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, posHead, ld, addM, shlI]
  simp (config := {decide := true}) [movLoad_step, shlRI_step, addRMd_step, live, Regs.get_set_ne]

theorem posHead_straight (link : Link) (text : TextLoaded link s.mem) : Straight link posHead s := by
  simp only [Straight, posHead, ld, addM, shlI]
  simp (config := {decide := true}) [movLoad_step, shlRI_step, addRMd_step, live, text]

/-- The load: the position of the record at RAX. -/
def plC (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rax + 0x18) >>> 8

theorem posLoad_facts :
    (runBlock posLoad s).ms = none ∧ (runBlock posLoad s).rip = s.rip + BitVec.ofNat 64 11 ∧
    (runBlock posLoad s).regs = s.regs.set .rcx (plC s) ∧
    (runBlock posLoad s).mem = s.mem ∧ (runBlock posLoad s).flags.df = s.flags.df ∧
    ∃ f, (runBlock posLoad s).flags = Flags.sub .q (plC s) (s.regs.get .r13) f := by
  simp only [runBlock, posLoad, List.foldl, ld, shrI, cmpR]
  simp (config := {decide := true}) only [movLoad_step, shrRI_step, cmpRegReg_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, trivial, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, plC]
  · simp (config := {decide := true}) [df_sub, df_shift]
  · simp (config := {decide := true}) [Regs.get_set_same, plC]
    try exact ⟨_, rfl⟩

theorem posLoad_access :
    accessList (observe s posLoad) = [⟨false, s.regs.get .rax + 0x18, 8⟩] := by
  simp only [observe, posLoad, ld, shrI, cmpR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, shrRI_step, cmpRegReg_step, live, accessOf_load, accessOf_shr,
    accessOf_cmpRR, Regs.get_set_ne]

theorem posLoad_rsp : ∀ x ∈ observe s posLoad, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, posLoad, ld, shrI, cmpR]
  simp (config := {decide := true}) [movLoad_step, shrRI_step, cmpRegReg_step, live, Regs.get_set_ne]

theorem posLoad_straight (link : Link) (text : TextLoaded link s.mem) : Straight link posLoad s := by
  simp only [Straight, posLoad, ld, shrI, cmpR]
  simp (config := {decide := true}) [movLoad_step, shrRI_step, cmpRegReg_step, live, text]

theorem posAdv_facts :
    (runBlock posAdv s).ms = none ∧ (runBlock posAdv s).rip = s.rip + BitVec.ofNat 64 7 ∧
    (runBlock posAdv s).regs = (s.regs.set .rax (s.regs.get .rax + 0x20)).set .rdx (s.regs.get .rdx - 1) ∧
    (runBlock posAdv s).mem = s.mem ∧ (runBlock posAdv s).flags.df = s.flags.df := by
  simp only [runBlock, posAdv, List.foldl, addI, decI]
  simp (config := {decide := true}) only [pos_addRI_step, dec_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, trivial, ?_⟩ <;>
    simp (config := {decide := true}) [Regs.get_set_ne, df_add, df_dec]

theorem posAdv_access : accessList (observe s posAdv) = [] := by
  simp only [observe, posAdv, addI, decI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [pos_addRI_step, dec_step, live, accessOf_binRegImm, accessOf_dec]

theorem posAdv_rsp : ∀ x ∈ observe s posAdv, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, posAdv, addI, decI]
  simp (config := {decide := true}) [pos_addRI_step, dec_step, live, Regs.get_set_ne]

theorem posAdv_straight (link : Link) (text : TextLoaded link s.mem) : Straight link posAdv s := by
  simp only [Straight, posAdv, addI, decI]
  simp (config := {decide := true}) [pos_addRI_step, dec_step, live, text]

/-- The found tail. -/
def pfC (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .r12 + 0x18)
def pfM (s : Cpu) : Mem :=
  ((s.mem.writeSize .q (s.regs.get .rsp + 0) (s.mem.readSize .q (s.regs.get .rax + 8) + pfC s)).writeSize .q
    (s.regs.get .rsp + 8) (pfC s)).writeSize .q (s.regs.get .rsp + 0x10) 0
def pfN (s : Cpu) : Val :=
  (pfM s).readSize .q (s.regs.get .rax + 0) * 0x48 + (pfM s).readSize .q (s.regs.get .rbx + 0)

theorem posFound_facts :
    (runBlock posFound s).ms = none ∧ (runBlock posFound s).rip = s.rip + BitVec.ofNat 64 40 ∧
    (runBlock posFound s).regs = (((s.regs.set .rcx (pfC s)).set .rdx
      (s.mem.readSize .q (s.regs.get .rax + 8) + pfC s)).set .rsi (pfN s)) ∧
    (runBlock posFound s).mem = pfM s ∧ (runBlock posFound s).flags.df = s.flags.df := by
  simp only [runBlock, posFound, List.foldl, ld, addR, addM, stR, stI, imul3]
  simp (config := {decide := true}) only [movLoad_step, addRR_step, addRMd_step, movStore_step,
    stImm_step, imul3_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [Regs.get_set_ne, pfC, pfM, pfN, df_add, df_mul]

theorem posFound_access :
    accessList (observe s posFound) = [⟨false, s.regs.get .r12 + 0x18, 8⟩, ⟨false, s.regs.get .rax + 8, 8⟩,
      ⟨true, s.regs.get .rsp + 0, 8⟩, ⟨true, s.regs.get .rsp + 8, 8⟩, ⟨true, s.regs.get .rsp + 0x10, 8⟩,
      ⟨false, s.regs.get .rax + 0, 8⟩, ⟨false, s.regs.get .rbx + 0, 8⟩] := by
  simp only [observe, posFound, ld, addR, addM, stR, stI, imul3, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, addRR_step, addRMd_step, movStore_step,
    stImm_step, imul3_step, live, accessOf_load, accessOf_store, accessOf_stImm, accessOf_addRMd, accessOf_imulr,
    accessOf_binRegReg, Regs.get_set_ne, pfC]

theorem posFound_rsp : ∀ x ∈ observe s posFound, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, posFound, ld, addR, addM, stR, stI, imul3]
  simp (config := {decide := true}) [movLoad_step, addRR_step, addRMd_step, movStore_step,
    stImm_step, imul3_step, live, Regs.get_set_ne]

theorem posFound_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10] → TextApart link (s.regs.get .rsp + d)) :
    Straight link posFound s := by
  have t0 : TextApart link (s.regs.get .rsp) := by simpa using ta 0 (by simp)
  have t8 : TextApart link (s.regs.get .rsp + 8#64) := ta 8 (by simp)
  have t16 : TextApart link (s.regs.get .rsp + 16#64) := ta 0x10 (by simp)
  simp only [Straight, posFound, ld, addR, addM, stR, stI, imul3]
  simp (config := {decide := true}) [movLoad_step, addRR_step, addRMd_step, movStore_step,
    stImm_step, imul3_step, live, text, textLoaded_store t0, textLoaded_store t8, textLoaded_store t16]

end

end Ssz.X86_64.ssz_child_level
