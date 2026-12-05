import SszProofs.X86_64.Straight
import SszProofs.X86_64.Access
import SszProofs.X86_64.Exec

/-! The ENTER and LEAVE frame macros as straight-line code: their final states,
their data accesses and the RSP before each instruction. -/
namespace Ssz.X86_64
open X86 Machine
open Crypto.ARM64.Imported (DataAccess)

/-- A `BlockOk` run has exactly the block's instructions. -/
theorem run_block_instrs (link : Link) (r : Routine) (member : r ∈ routines) :
    ∀ (instrs : List Instr) (j : Nat) (s : Cpu), BlockOk link r j instrs s →
      ∃ trace, Run link s trace (runBlock instrs s) ∧ trace.map Prod.snd = instrs
  | [], _, s, _ => ⟨[], .nil s, rfl⟩
  | i :: rest, j, s, ⟨live, text, pc, small, found, decoded, fits, ok⟩ => by
    obtain ⟨trace, run, eq⟩ := run_block_instrs link r member rest (j + i.len) (X86.step i s) ok
    exact ⟨_, Run.local live text r member j pc small found decoded fits run, by simp [eq]⟩

/-- LEAVE: `add $frame, %rsp`, then pops of R15, R14, R13, R12, RBP, RBX. -/
def leaveCode (frame : Val) (addLen : Nat) : List Instr := [
  ⟨.bin .add .q (.reg .rsp) (.imm frame), addLen⟩, ⟨.pop .q (.reg .r15), 2⟩, ⟨.pop .q (.reg .r14), 2⟩,
  ⟨.pop .q (.reg .r13), 2⟩, ⟨.pop .q (.reg .r12), 2⟩, ⟨.pop .q (.reg .rbp), 1⟩, ⟨.pop .q (.reg .rbx), 1⟩]

section
variable (s : Cpu) (live : s.ms = none) (frame : Val) (len : Nat)
include live

theorem enter_final :
    (runBlock (enterCode frame len) s).ms = none ∧
    (runBlock (enterCode frame len) s).rip = s.rip + BitVec.ofNat 64 (10 + len) ∧
    (runBlock (enterCode frame len) s).regs.get .rsp = s.regs.get .rsp - 48 - frame ∧
    (∀ g, g ≠ .rsp → (runBlock (enterCode frame len) s).regs.get g = s.regs.get g) ∧
    (runBlock (enterCode frame len) s).mem = pushMem s.mem (s.regs.get .rsp) s := by
  simp only [runBlock, enterCode, List.foldl]
  simp only [push_step, subRsp_step, live]
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩
  · simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl
  · simp (config := {decide := true}) [BitVec.sub_sub]
  · intro g hg
    simp (config := {decide := true}) [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  · simp (config := {decide := true}) [Regs.get_set_ne, pushMem, BitVec.sub_sub]

theorem enter_straight (link : Link) (text : TextLoaded link s.mem)
    (apart : ∀ d : Val, 8 ≤ d.toNat → d.toNat ≤ 48 → TextApart link (s.regs.get .rsp - d)) :
    Straight link (enterCode frame len) s := by
  simp only [Straight, enterCode]
  simp only [push_step, subRsp_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.sub_sub]
  repeat' apply And.intro
  all_goals
    repeat (first | with_reducible refine (textLoaded_store ?_).mpr ?_ | with_reducible exact text |
      exact apart _ (by decide) (by decide))

theorem enter_access :
    accessList (observe s (enterCode frame len)) =
      [⟨true, s.regs.get .rsp - 8, 8⟩, ⟨true, s.regs.get .rsp - 16, 8⟩, ⟨true, s.regs.get .rsp - 24, 8⟩,
       ⟨true, s.regs.get .rsp - 32, 8⟩, ⟨true, s.regs.get .rsp - 40, 8⟩, ⟨true, s.regs.get .rsp - 48, 8⟩] := by
  simp only [observe, enterCode, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [push_step, live, accessOf_push, accessOf_binRegImm]
  simp (config := {decide := true}) [BitVec.sub_sub]

theorem enter_rsp :
    (observe s (enterCode frame len)).map (fun x => x.1.regs.get .rsp) =
      [s.regs.get .rsp, s.regs.get .rsp - 8, s.regs.get .rsp - 16, s.regs.get .rsp - 24,
       s.regs.get .rsp - 32, s.regs.get .rsp - 40, s.regs.get .rsp - 48] := by
  simp only [observe, enterCode]
  simp only [push_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.sub_sub]

/-- The value LEAVE pops into the `k`-th saved register. -/
def slot (s : Cpu) (frame : Val) (k : Nat) : Val := s.mem.readSize .q (s.regs.get .rsp + frame + BitVec.ofNat 64 (8 * k))

theorem leave_final :
    (runBlock (leaveCode frame len) s).ms = none ∧
    (runBlock (leaveCode frame len) s).rip = s.rip + BitVec.ofNat 64 (len + 10) ∧
    (runBlock (leaveCode frame len) s).regs.get .rsp = s.regs.get .rsp + frame + 48 ∧
    (runBlock (leaveCode frame len) s).regs.get .r15 = slot s frame 0 ∧
    (runBlock (leaveCode frame len) s).regs.get .r14 = slot s frame 1 ∧
    (runBlock (leaveCode frame len) s).regs.get .r13 = slot s frame 2 ∧
    (runBlock (leaveCode frame len) s).regs.get .r12 = slot s frame 3 ∧
    (runBlock (leaveCode frame len) s).regs.get .rbp = slot s frame 4 ∧
    (runBlock (leaveCode frame len) s).regs.get .rbx = slot s frame 5 ∧
    (∀ g ∈ [GPR.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11],
      (runBlock (leaveCode frame len) s).regs.get g = s.regs.get g) ∧
    (runBlock (leaveCode frame len) s).mem = s.mem := by
  simp only [runBlock, leaveCode, List.foldl]
  simp only [pop_step, addRsp_step, live]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl
  · simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]
  · simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, slot]

theorem leave_straight (link : Link) (text : TextLoaded link s.mem) : Straight link (leaveCode frame len) s := by
  simp only [Straight, leaveCode]
  simp only [pop_step, addRsp_step, live]
  simp [text]

theorem leave_access :
    accessList (observe s (leaveCode frame len)) =
      [⟨false, s.regs.get .rsp + frame, 8⟩, ⟨false, s.regs.get .rsp + frame + 8, 8⟩,
       ⟨false, s.regs.get .rsp + frame + 16, 8⟩, ⟨false, s.regs.get .rsp + frame + 24, 8⟩,
       ⟨false, s.regs.get .rsp + frame + 32, 8⟩, ⟨false, s.regs.get .rsp + frame + 40, 8⟩] := by
  simp only [observe, leaveCode, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [pop_step, addRsp_step, live, accessOf_pop, accessOf_binRegImm]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]

theorem leave_rsp :
    (observe s (leaveCode frame len)).map (fun x => x.1.regs.get .rsp) =
      [s.regs.get .rsp, s.regs.get .rsp + frame, s.regs.get .rsp + frame + 8, s.regs.get .rsp + frame + 16,
       s.regs.get .rsp + frame + 24, s.regs.get .rsp + frame + 32, s.regs.get .rsp + frame + 40] := by
  simp only [observe, leaveCode]
  simp only [pop_step, addRsp_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]

end

theorem enter_plain (frame : Val) (len : Nat) :
    ∀ i ∈ enterCode frame len, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [enterCode, Crypto.X86_64.isReturn, isCall]

theorem leave_plain (frame : Val) (len : Nat) :
    ∀ i ∈ leaveCode frame len, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [leaveCode, Crypto.X86_64.isReturn, isCall]

end Ssz.X86_64
