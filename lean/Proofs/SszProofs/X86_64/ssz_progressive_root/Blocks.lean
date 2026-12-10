import SszProofs.X86_64.ssz_progressive_root.Entry
import SszProofs.X86_64.ssz_get_generalized_index.Steps
import SszProofs.X86_64.ssz_get_generalized_index.Arith
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps
import SszProofs.X86_64.ssz_value_level.Steps2
import SszProofs.X86_64.MerkleSteps
import SszProofs.X86_64.ssz_child_level.Steps

/-! The straight blocks of `ssz_progressive_root` over any live state: final registers, memory,
RIP and flags, the exact data accesses, the RSP of every state, `Straight`. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

theorem rip_add (x : Val) (a b : Nat) : x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem plain_of (blk : List Instr) (h : blk.all (fun i => !Crypto.X86_64.isReturn i && !isCall i) = true) :
    ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  intro i hi
  have := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this

theorem arg_plain : ∀ i ∈ argB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem zero_plain : ∀ i ∈ zeroB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem cnt_plain : ∀ i ∈ cntB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem lev_plain : ∀ i ∈ levB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem step_plain : ∀ i ∈ stepB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem slot_plain : ∀ i ∈ slotB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem subArg_plain : ∀ i ∈ subArgB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem hashArg_plain : ∀ i ∈ hashArgB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem d_plain : ∀ i ∈ dB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem up_plain : ∀ i ∈ upB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem cmpRR_step' (a b : GPR) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.reg b), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

theorem cmpRI_step (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

theorem subMR_step (b r : GPR) (len : Nat) :
    X86.step ⟨.bin .sub .q (.mem {base := some b}) (.reg r), len⟩ s = {s with
      mem := s.mem.writeSize .q (s.regs.get b) (s.mem.readSize .q (s.regs.get b) - s.regs.get r),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get b)) (s.regs.get r) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
    Value.trunc, Op.lockIllegal, and_mask_q, Flags.subResult]

theorem acc_subMR (b r : GPR) (len : Nat) :
    accessOf ⟨.bin .sub .q (.mem {base := some b}) (.reg r), len⟩ s =
      [⟨false, s.regs.get b, 8⟩, ⟨true, s.regs.get b, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

end

/-! ### The argument block (0x0e) -/

/-- The memory after the argument block: the first depth at RSP + 0x10. -/
def argM (s : Cpu) : Mem := s.mem.writeSize .q (s.regs.get .rsp + 0x10) (s.mem.readSize .q (s.regs.get .rdx + 8))

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem arg_facts :
    (runBlock argB s).ms = none ∧ (runBlock argB s).rip = s.rip + BitVec.ofNat 64 24 ∧
    (runBlock argB s).mem = argM s ∧ (runBlock argB s).flags = s.flags ∧
    (runBlock argB s).regs.get .rbx = s.regs.get .rdi ∧ (runBlock argB s).regs.get .r12 = s.regs.get .rsi ∧
    (runBlock argB s).regs.get .r13 = s.regs.get .rcx ∧ (runBlock argB s).regs.get .r14 = s.regs.get .r8 ∧
    (runBlock argB s).regs.get .rax = s.mem.readSize .q (s.regs.get .rdx + 0) ∧
    (runBlock argB s).regs.get .rcx = s.mem.readSize .q (s.regs.get .rdx + 8) ∧
    (∀ g, g ≠ .rbx → g ≠ .r12 → g ≠ .r13 → g ≠ .r14 → g ≠ .rax → g ≠ .rcx →
      (runBlock argB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, argB, List.foldl, ld, movR, stR]
  simp only [movLoad_step, movReg_step, movStore_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, argM]
  intro g n1 n2 n3 n4 n5 n6
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4),
    Regs.get_set_ne _ _ _ _ (Ne.symm n5), Regs.get_set_ne _ _ _ _ (Ne.symm n6)]

theorem arg_access :
    accessList (observe s argB) = [⟨false, s.regs.get .rdx + 0, 8⟩, ⟨false, s.regs.get .rdx + 8, 8⟩,
      ⟨true, s.regs.get .rsp + 0x10, 8⟩] := by
  simp only [observe, argB, ld, movR, stR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem arg_rsp : ∀ x ∈ observe s argB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, argB, ld, movR, stR]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, live, Regs.get_set_ne]

theorem arg_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : TextApart link (s.regs.get .rsp + 0x10)) : Straight link argB s := by
  simp only [Straight, argB, ld, movR, stR]
  simp only [movLoad_step, movReg_step, movStore_step, live]
  simp [text, Regs.get_set_ne, textLoaded_store ta]

/-! ### The zero node (0x26) -/

def zeroM (s : Cpu) : Mem :=
  (((s.mem.writeSize .q (s.regs.get .r14 + 0) 0).writeSize .q (s.regs.get .r14 + 8) 0).writeSize .q
    (s.regs.get .r14 + 0x10) 0).writeSize .q (s.regs.get .r14 + 0x18) 0

theorem zero_facts :
    (runBlock zeroB s).ms = none ∧ (runBlock zeroB s).rip = s.rip + BitVec.ofNat 64 31 ∧
    (runBlock zeroB s).mem = zeroM s ∧ (runBlock zeroB s).flags = s.flags ∧
    (∀ g, (runBlock zeroB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, zeroB, List.foldl, stI]
  simp only [ssz_get_generalized_index.stImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, trivial, fun g => trivial⟩
  simp [zeroM]

theorem zero_access :
    accessList (observe s zeroB) = [⟨true, s.regs.get .r14 + 0, 8⟩, ⟨true, s.regs.get .r14 + 8, 8⟩,
      ⟨true, s.regs.get .r14 + 0x10, 8⟩, ⟨true, s.regs.get .r14 + 0x18, 8⟩] := by
  simp only [observe, zeroB, stI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [ssz_get_generalized_index.stImm_step, live, accessOf_stImm, Regs.get_set_ne]

theorem zero_rsp : ∀ x ∈ observe s zeroB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, zeroB, stI]
  simp (config := {decide := true}) [ssz_get_generalized_index.stImm_step, live]

theorem zero_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10, 0x18] → TextApart link (s.regs.get .r14 + d)) :
    Straight link zeroB s := by
  have t0 : TextApart link (s.regs.get .r14 + 0#64) := ta 0 (by simp)
  have t1 : TextApart link (s.regs.get .r14 + 8#64) := ta 8 (by simp)
  have t2 : TextApart link (s.regs.get .r14 + 0x10#64) := ta 0x10 (by simp)
  have t3 : TextApart link (s.regs.get .r14 + 0x18#64) := ta 0x18 (by simp)
  have t0' : TextApart link (s.regs.get .r14) := by simpa using t0
  simp only [Straight, zeroB, stI]
  simp only [ssz_get_generalized_index.stImm_step, live]
  simp [text, textLoaded_store t0', textLoaded_store t0, textLoaded_store t1, textLoaded_store t2, textLoaded_store t3]

/-! ### The leaf count (0x45) -/

theorem cnt_facts :
    (runBlock cntB s).ms = none ∧ (runBlock cntB s).rip = s.rip + BitVec.ofNat 64 8 ∧
    (runBlock cntB s).mem = s.mem ∧
    (runBlock cntB s).flags = Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r12 + 8)) s.flags ∧
    (runBlock cntB s).regs.get .rsi = s.mem.readSize .q (s.regs.get .r12 + 8) ∧
    (∀ g, g ≠ .rsi → (runBlock cntB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, cntB, List.foldl, ld, bin]
  simp only [movLoad_step, cmpRR_step', live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g n1
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem cnt_access :
    accessList (observe s cntB) = [⟨false, s.regs.get .r12 + 8, 8⟩] := by
  simp only [observe, cntB, ld, bin, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, cmpRR_step', live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem cnt_rsp : ∀ x ∈ observe s cntB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, cntB, ld, bin]
  simp (config := {decide := true}) [movLoad_step, cmpRR_step', live, Regs.get_set_ne]

theorem cnt_straight (link : Link) (text : TextLoaded link s.mem) : Straight link cntB s := by
  simp only [Straight, cntB, ld, bin]
  simp only [movLoad_step, cmpRR_step', live]
  simp [text]

/-! ### The cmp with 64 (0x4f) as one instruction -/

/-! ### The level size and the leaves with data (0x55) -/

theorem lev_facts :
    (runBlock levB s).ms = none ∧ (runBlock levB s).rip = s.rip + BitVec.ofNat 64 17 ∧
    (runBlock levB s).mem = s.mem ∧ (runBlock levB s).flags.df = s.flags.df ∧
    (runBlock levB s).regs.get .rdx = 1#64 <<< ((s.regs.get .rcx).toNat % 64) ∧
    (runBlock levB s).regs.get .r8 = s.regs.get .rsi - s.regs.get .rax ∧
    (∃ f0, (runBlock levB s).flags = Flags.sub .q (s.regs.get .rsi - s.regs.get .rax)
      (1#64 <<< ((s.regs.get .rcx).toNat % 64)) f0) ∧
    (∀ g, g ≠ .rdx → g ≠ .r8 → (runBlock levB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, levB, List.foldl, movD, shlCl, movR, bin]
  simp only [ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step,
    movReg_step, ssz_get_generalized_index.subRR_step, cmpRR_step', live]
  have one : (1#64 &&& Size.d.mask &&& Size.d.mask : Val) = 1#64 := by decide
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [df_sub]
    split <;> simp [df_shift]
  · simp (config := {decide := true}) [Regs.get_set_ne, one, ssz_get_generalized_index.clCount_eq]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · exact ⟨_, by simp (config := {decide := true}) [Regs.get_set_ne, one, ssz_get_generalized_index.clCount_eq]; rfl⟩
  · intro g n1 n2
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem lev_access : accessList (observe s levB) = [] := by
  simp only [observe, levB, movD, shlCl, movR, bin, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, movReg_step,
    ssz_get_generalized_index.subRR_step, cmpRR_step', live, accessOf, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, extraAccesses]

theorem lev_rsp : ∀ x ∈ observe s levB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, levB, movD, shlCl, movR, bin]
  simp (config := {decide := true}) [ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step,
    movReg_step, ssz_get_generalized_index.subRR_step, cmpRR_step', live, Regs.get_set_ne]

theorem lev_straight (link : Link) (text : TextLoaded link s.mem) : Straight link levB s := by
  simp only [Straight, levB, movD, shlCl, movR, bin]
  simp only [ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step,
    movReg_step, ssz_get_generalized_index.subRR_step, cmpRR_step', live]
  simp [text]

/-! ### The step (0x68) -/

theorem step_facts :
    (runBlock stepB s).ms = none ∧ (runBlock stepB s).rip = s.rip + BitVec.ofNat 64 7 ∧
    (runBlock stepB s).mem = s.mem ∧ (runBlock stepB s).flags.df = s.flags.df ∧
    (runBlock stepB s).regs.get .rax = s.regs.get .rax + s.regs.get .rdx ∧
    (runBlock stepB s).regs.get .rcx = s.regs.get .rcx + 2 ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → (runBlock stepB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, stepB, List.foldl, bin, addRI]
  simp only [ssz_get_generalized_index.addRR_step, ssz_get_generalized_index.addRI_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_⟩
  · simp [df_add]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g n1 n2
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem step_access : accessList (observe s stepB) = [] := by
  simp only [observe, stepB, bin, addRI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [ssz_get_generalized_index.addRR_step, ssz_get_generalized_index.addRI_step, live, accessOf,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses]

theorem step_rsp : ∀ x ∈ observe s stepB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, stepB, bin, addRI]
  simp (config := {decide := true}) [ssz_get_generalized_index.addRR_step, ssz_get_generalized_index.addRI_step,
    live, Regs.get_set_ne]

theorem step_straight (link : Link) (text : TextLoaded link s.mem) : Straight link stepB s := by
  simp only [Straight, stepB, bin, addRI]
  simp only [ssz_get_generalized_index.addRR_step, ssz_get_generalized_index.addRI_step, live]
  simp [text]

/-! ### lo and depth to the frame (0x71) -/

def slotM (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.get .rsp + 0) (s.regs.get .rax)).writeSize .q (s.regs.get .rsp + 8) (s.regs.get .rcx)

theorem slot_facts :
    (runBlock slotB s).ms = none ∧ (runBlock slotB s).rip = s.rip + BitVec.ofNat 64 9 ∧
    (runBlock slotB s).mem = slotM s ∧ (runBlock slotB s).flags = s.flags ∧
    (∀ g, (runBlock slotB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, slotB, List.foldl, stR]
  simp only [movStore_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, trivial, fun g => trivial⟩
  simp [slotM]

theorem slot_access :
    accessList (observe s slotB) = [⟨true, s.regs.get .rsp + 0, 8⟩, ⟨true, s.regs.get .rsp + 8, 8⟩] := by
  simp only [observe, slotB, stR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movStore_step, live, accessOf_store, Regs.get_set_ne]

theorem slot_rsp : ∀ x ∈ observe s slotB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, slotB, stR]
  simp (config := {decide := true}) [movStore_step, live]

theorem slot_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8] → TextApart link (s.regs.get .rsp + d)) : Straight link slotB s := by
  have t0 : TextApart link (s.regs.get .rsp + 0#64) := ta 0 (by simp)
  have t1 : TextApart link (s.regs.get .rsp + 8#64) := ta 8 (by simp)
  have t0' : TextApart link (s.regs.get .rsp) := by simpa using t0
  simp only [Straight, slotB, stR]
  simp only [movStore_step, live]
  simp [text, textLoaded_store t0', textLoaded_store t0, textLoaded_store t1]

/-! ### The arguments of the calls (0x7a and 0x90) -/

theorem subArg_facts :
    (runBlock subArgB s).ms = none ∧ (runBlock subArgB s).rip = s.rip + BitVec.ofNat 64 17 ∧
    (runBlock subArgB s).mem = s.mem ∧ (runBlock subArgB s).flags = s.flags ∧
    (runBlock subArgB s).regs.get .rdi = s.regs.get .rbx ∧ (runBlock subArgB s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock subArgB s).regs.get .rdx = s.regs.get .rsp ∧ (runBlock subArgB s).regs.get .rcx = s.regs.get .r13 ∧
    (runBlock subArgB s).regs.get .r8 = s.regs.get .rsp + 0x20 ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → g ≠ .r8 →
      (runBlock subArgB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, subArgB, List.foldl, movR, leaI]
  simp only [movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1 n2 n3 n4 n5
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4),
    Regs.get_set_ne _ _ _ _ (Ne.symm n5)]

theorem subArg_access : accessList (observe s subArgB) = [] := by
  simp only [observe, subArgB, movR, leaI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [movReg_step, lea_step, live, accessOf, Crypto.X86_64.dataAccesses, extraAccesses,
    Crypto.X86_64.operandAccess]

theorem subArg_rsp : ∀ x ∈ observe s subArgB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, subArgB, movR, leaI]
  simp (config := {decide := true}) [movReg_step, lea_step, live, Regs.get_set_ne]

theorem subArg_straight (link : Link) (text : TextLoaded link s.mem) : Straight link subArgB s := by
  simp only [Straight, subArgB, movR, leaI]
  simp only [movReg_step, lea_step, live]
  simp [text]

theorem hashArg_facts :
    (runBlock hashArgB s).ms = none ∧ (runBlock hashArgB s).rip = s.rip + BitVec.ofNat 64 14 ∧
    (runBlock hashArgB s).mem = s.mem ∧ (runBlock hashArgB s).flags = s.flags ∧
    (runBlock hashArgB s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock hashArgB s).regs.get .rsi = s.regs.get .rsp + 0x20 ∧
    (runBlock hashArgB s).regs.get .rdx = s.regs.get .r14 ∧ (runBlock hashArgB s).regs.get .rcx = s.regs.get .r14 ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock hashArgB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, hashArgB, List.foldl, movR, leaI]
  simp only [movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1 n2 n3 n4
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)]

theorem hashArg_access : accessList (observe s hashArgB) = [] := by
  simp only [observe, hashArgB, movR, leaI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [movReg_step, lea_step, live, accessOf, Crypto.X86_64.dataAccesses, extraAccesses,
    Crypto.X86_64.operandAccess]

theorem hashArg_rsp : ∀ x ∈ observe s hashArgB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, hashArgB, movR, leaI]
  simp (config := {decide := true}) [movReg_step, lea_step, live, Regs.get_set_ne]

theorem hashArg_straight (link : Link) (text : TextLoaded link s.mem) : Straight link hashArgB s := by
  simp only [Straight, hashArgB, movR, leaI]
  simp only [movReg_step, lea_step, live]
  simp [text]

/-! ### The depth test (0xa3) -/

theorem d_facts :
    (runBlock dB s).ms = none ∧ (runBlock dB s).rip = s.rip + BitVec.ofNat 64 10 ∧
    (runBlock dB s).mem = s.mem ∧
    (runBlock dB s).flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .rsp + 8))
      (s.mem.readSize .q (s.regs.get .rsp + 0x10)) s.flags ∧
    (runBlock dB s).regs.get .rcx = s.mem.readSize .q (s.regs.get .rsp + 8) ∧
    (∀ g, g ≠ .rcx → (runBlock dB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, dB, List.foldl, ld, binM]
  simp only [movLoad_step, MerkleSteps.cmpRM_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g n1
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem d_access :
    accessList (observe s dB) = [⟨false, s.regs.get .rsp + 8, 8⟩, ⟨false, s.regs.get .rsp + 0x10, 8⟩] := by
  simp only [observe, dB, ld, binM, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, MerkleSteps.cmpRM_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem d_rsp : ∀ x ∈ observe s dB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, dB, ld, binM]
  simp (config := {decide := true}) [movLoad_step, MerkleSteps.cmpRM_step, live, Regs.get_set_ne]

theorem d_straight (link : Link) (text : TextLoaded link s.mem) : Straight link dB s := by
  simp only [Straight, dB, ld, binM]
  simp only [movLoad_step, MerkleSteps.cmpRM_step, live]
  simp [text]

/-! ### One spine level up (0xaf) -/

def upM (s : Cpu) : Mem :=
  let M1 := s.mem.writeSize .q (s.regs.get .rsp + 8) (s.regs.get .rcx - 2)
  M1.writeSize .q (s.regs.get .rsp) (M1.readSize .q (s.regs.get .rsp) -
    1#64 <<< ((s.regs.get .rcx - 2).toNat % 64))

theorem up_facts :
    (runBlock upB s).ms = none ∧ (runBlock upB s).rip = s.rip + BitVec.ofNat 64 21 ∧
    (runBlock upB s).mem = upM s ∧ (runBlock upB s).flags.df = s.flags.df ∧
    (runBlock upB s).regs.get .rcx = s.regs.get .rcx - 2 ∧
    (runBlock upB s).regs.get .rdx = 1#64 <<< ((s.regs.get .rcx - 2).toNat % 64) ∧
    (∀ g, g ≠ .rcx → g ≠ .rdx → (runBlock upB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, upB, List.foldl, subRI, stR, movD, shlCl, subMR]
  simp only [ssz_get_generalized_index.subRI_step, movStore_step, ssz_get_generalized_index.movImmD_step,
    ssz_get_generalized_index.shlCl_step, subMR_step, live]
  have one : (1#64 &&& Size.d.mask &&& Size.d.mask : Val) = 1#64 := by decide
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [upM, Regs.get_set_ne, one, ssz_get_generalized_index.clCount_eq]
  · simp (config := {decide := true}) [Regs.get_set_ne, df_sub, df_shift, one, ssz_get_generalized_index.clCount_eq]
    split
    · exact df_sub _ _ _ _
    · rw [df_shift, df_sub]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_ne, one, ssz_get_generalized_index.clCount_eq]
  · intro g n1 n2
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem up_access :
    accessList (observe s upB) = [⟨true, s.regs.get .rsp + 8, 8⟩, ⟨false, s.regs.get .rsp, 8⟩,
      ⟨true, s.regs.get .rsp, 8⟩] := by
  simp only [observe, upB, subRI, stR, movD, shlCl, subMR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [ssz_get_generalized_index.subRI_step, movStore_step,
    ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, subMR_step, live,
    accessOf_store, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses,
    Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem up_rsp : ∀ x ∈ observe s upB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, upB, subRI, stR, movD, shlCl, subMR]
  simp (config := {decide := true}) [ssz_get_generalized_index.subRI_step, movStore_step,
    ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, subMR_step, live,
    Regs.get_set_ne]

theorem up_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8] → TextApart link (s.regs.get .rsp + d)) : Straight link upB s := by
  have t0 : TextApart link (s.regs.get .rsp + 0#64) := ta 0 (by simp)
  have t1 : TextApart link (s.regs.get .rsp + 8#64) := ta 8 (by simp)
  simp only [Straight, upB, subRI, stR, movD, shlCl, subMR]
  simp only [ssz_get_generalized_index.subRI_step, movStore_step, ssz_get_generalized_index.movImmD_step,
    ssz_get_generalized_index.shlCl_step, subMR_step, live]
  simp [text, Regs.get_set_ne, textLoaded_store t0, textLoaded_store t1]

end

end Ssz.X86_64.ssz_progressive_root
