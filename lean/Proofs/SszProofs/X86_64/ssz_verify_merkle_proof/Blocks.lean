import SszProofs.X86_64.ssz_verify_merkle_proof.Copy

/-! The straight segments of `ssz_verify_merkle_proof` other than COPY32: their
final states, data accesses, RSP and per-state facts, over any live state. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

def initA : List Instr :=
  [ld .rbx .rsi 8 4, ⟨.bin .add .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .r14) (.reg .r8), 3⟩, leaR .rax 0x58]
def initB : List Instr :=
  [sti .rsp 0 0x58 8, sti .rsp 8 0x18 9, sti .rsp 0x10 0x40 9, ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩]

theorem init_split : init = initA ++ copy .rax .rdi ++ initB := rfl

theorem rip_add (x : Val) (a b : Nat) : x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem chk1_facts :
    (runBlock chk1 s).ms = none ∧ (runBlock chk1 s).rip = s.rip + BitVec.ofNat 64 6 ∧
    (runBlock chk1 s).regs.get .r12 = s.mem.readSize .q (s.regs.get .rdx) ∧
    (∀ g, g ≠ .r12 → (runBlock chk1 s).regs.get g = s.regs.get g) ∧ (runBlock chk1 s).mem = s.mem ∧
    (runBlock chk1 s).flags.zf = decide (s.mem.readSize .q (s.regs.get .rdx) = 0) := by
  simp only [runBlock, chk1, List.foldl, ld]
  simp only [movLoad_step, testRR_step, live]
  refine ⟨trivial, by simp [rip_add], by simp, fun g hg => by simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], by simp, ?_⟩
  simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, and_mask_q]
  rw [Bool.eq_iff_iff]; simp

theorem chk1_access : accessList (observe s chk1) = [⟨false, s.regs.get .rdx, 8⟩] := by
  simp only [observe, chk1, ld, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [movLoad_step, live, accessOf_load, accessOf_binRegReg]

theorem chk2_facts (nz : s.regs.get .r12 ≠ 0) :
    (runBlock chk2 s).ms = none ∧ (runBlock chk2 s).rip = s.rip + BitVec.ofNat 64 7 ∧
    (runBlock chk2 s).regs.get .rax = BitVec.ofNat 64 (Nat.log2 (s.regs.get .r12).toNat) ∧
    (∀ g, g ≠ .rax → (runBlock chk2 s).regs.get g = s.regs.get g) ∧ (runBlock chk2 s).mem = s.mem ∧
    (runBlock chk2 s).flags.zf = decide (BitVec.ofNat 64 (Nat.log2 (s.regs.get .r12).toNat) = 0) := by
  simp only [runBlock, chk2, List.foldl]
  rw [bsr_step s live _ _ _ nz, bsr_index _ nz]
  simp only [testRR_step, live]
  refine ⟨trivial, by simp [rip_add], by simp, fun g hg => by simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], by simp, ?_⟩
  simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, and_mask_q]
  rw [Bool.eq_iff_iff]; simp

theorem chk2_access (nz : s.regs.get .r12 ≠ 0) : accessList (observe s chk2) = [] := by
  simp only [observe, chk2, accessList, List.flatMap_cons, List.flatMap_nil]
  rw [bsr_step s live _ _ _ nz]
  simp [accessOf_bsr, accessOf_binRegReg]

theorem chk3_facts :
    (runBlock chk3 s).ms = none ∧ (runBlock chk3 s).rip = s.rip + BitVec.ofNat 64 7 ∧
    (runBlock chk3 s).regs.get .rbp = s.mem.readSize .q (s.regs.get .rsi + 0x10) ∧
    (∀ g, g ≠ .rbp → (runBlock chk3 s).regs.get g = s.regs.get g) ∧ (runBlock chk3 s).mem = s.mem ∧
    (runBlock chk3 s).flags.zf = decide (s.mem.readSize .q (s.regs.get .rsi + 0x10) = s.regs.get .rax) := by
  simp only [runBlock, chk3, List.foldl, ld]
  simp only [movLoad_step, cmpRegReg_step, live]
  refine ⟨trivial, by simp [rip_add], by simp, fun g hg => by simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], by simp, ?_⟩
  simp (config := {decide := true}) [Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc,
    and_mask_q, Regs.get_set_ne]
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  constructor <;> intro h <;> bv_omega

theorem chk3_access : accessList (observe s chk3) = [⟨false, s.regs.get .rsi + 0x10, 8⟩] := by
  simp only [observe, chk3, ld, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [movLoad_step, live, accessOf_load, accessOf_binRegReg]

theorem initA_facts :
    (runBlock initA s).ms = none ∧ (runBlock initA s).rip = s.rip + BitVec.ofNat 64 18 ∧
    (runBlock initA s).regs.get .rbx = s.mem.readSize .q (s.regs.get .rsi + 8) + s.regs.get .rsi ∧
    (runBlock initA s).regs.get .r13 = s.regs.get .rcx ∧ (runBlock initA s).regs.get .r14 = s.regs.get .r8 ∧
    (runBlock initA s).regs.get .rax = s.regs.get .rsp + 0x58 ∧
    (∀ g, g ∉ [GPR.rbx, .r13, .r14, .rax] → (runBlock initA s).regs.get g = s.regs.get g) ∧
    (runBlock initA s).mem = s.mem := by
  simp only [runBlock, initA, List.foldl, ld, leaR]
  simp only [movLoad_step, addRR_step, movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], by simp (config := {decide := true}) [Regs.get_set_ne],
    by simp (config := {decide := true}) [Regs.get_set_ne], by simp (config := {decide := true}) [Regs.get_set_ne],
    by simp (config := {decide := true}) [Regs.get_set_ne], ?_, by simp⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  obtain ⟨h1, h2, h3, h4⟩ := hg
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm h1), Regs.get_set_ne _ _ _ _ (Ne.symm h2),
    Regs.get_set_ne _ _ _ _ (Ne.symm h3), Regs.get_set_ne _ _ _ _ (Ne.symm h4)]

theorem initA_access : accessList (observe s initA) = [⟨false, s.regs.get .rsi + 8, 8⟩] := by
  simp only [observe, initA, ld, leaR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [movLoad_step, addRR_step, movReg_step, live, accessOf_load, accessOf_binRegReg, accessOf_movReg,
    accessOf_lea]

theorem initA_rsp : ∀ x ∈ observe s initA, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, initA, ld, leaR]
  simp only [movLoad_step, addRR_step, movReg_step, lea_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem initA_straight (link : Link) (text : TextLoaded link s.mem) : Straight link initA s := by
  simp only [Straight, initA, ld, leaR]
  simp only [movLoad_step, addRR_step, movReg_step, lea_step, live]
  simp [text]

/-- Memory after the three header stores. -/
def headerMem (M : Mem) (sp : Val) : Mem :=
  ((M.writeSize .q sp 0x58).writeSize .q (sp + 8) 0x18).writeSize .q (sp + 0x10) 0x40

theorem initB_facts :
    (runBlock initB s).ms = none ∧ (runBlock initB s).rip = s.rip + BitVec.ofNat 64 29 ∧
    (runBlock initB s).regs.get .r15 = 0 ∧
    (∀ g, g ≠ .r15 → (runBlock initB s).regs.get g = s.regs.get g) ∧
    (runBlock initB s).mem = headerMem s.mem (s.regs.get .rsp) := by
  simp only [runBlock, initB, List.foldl, sti]
  simp only [stImm_step, zeroD_step, live]
  refine ⟨trivial, by simp [rip_add], by simp, fun g hg => by simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], ?_⟩
  simp [headerMem]

theorem initB_access : accessList (observe s initB) =
    [⟨true, s.regs.get .rsp, 8⟩, ⟨true, s.regs.get .rsp + 8, 8⟩, ⟨true, s.regs.get .rsp + 0x10, 8⟩] := by
  simp only [observe, initB, sti, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [stImm_step, live, accessOf_stImm, accessOf_binRegReg]

theorem initB_rsp : ∀ x ∈ observe s initB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, initB, sti]
  simp only [stImm_step, zeroD_step, live]
  simp

theorem initB_straight (link : Link) (text : TextLoaded link s.mem)
    (apart : ∀ k : Nat, k ≤ 16 → TextApart link (s.regs.get .rsp + BitVec.ofNat 64 k)) :
    Straight link initB s := by
  have a0 := apart 0 (by omega)
  have a8 := apart 8 (by omega)
  have a16 := apart 16 (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at a0
  simp only [Straight, initB, sti]
  simp only [stImm_step, zeroD_step, live]
  simp [text, textLoaded_store a0, textLoaded_store a8, textLoaded_store a16]

/-! ## The loop -/

theorem sel_facts :
    (runBlock sel s).ms = none ∧ (runBlock sel s).rip = s.rip + BitVec.ofNat 64 19 ∧
    (runBlock sel s).regs.get .rax = s.regs.get .rsp + 0x18 ∧
    (runBlock sel s).regs.get .rdx = s.regs.get .rsp + 0x38 ∧
    (runBlock sel s).regs.get .rsi = s.regs.get .rsp + 0x58 ∧
    (∀ g, g ∉ [GPR.rax, .rdx, .rsi] → (runBlock sel s).regs.get g = s.regs.get g) ∧
    (runBlock sel s).mem = s.mem ∧
    (runBlock sel s).flags.cf = (s.regs.get .r12).getLsbD ((s.regs.get .r15).toNat % 64) := by
  simp only [runBlock, sel, List.foldl, leaR]
  simp only [lea_step, bt_step, live]
  refine ⟨trivial, by simp [rip_add], by simp (config := {decide := true}) [Regs.get_set_ne],
    by simp (config := {decide := true}) [Regs.get_set_ne], by simp (config := {decide := true}) [Regs.get_set_ne],
    ?_, by simp, by simp (config := {decide := true}) [Regs.get_set_ne, btFlags]⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  obtain ⟨h1, h2, h3⟩ := hg
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm h1), Regs.get_set_ne _ _ _ _ (Ne.symm h2),
    Regs.get_set_ne _ _ _ _ (Ne.symm h3)]

theorem sel_access : accessList (observe s sel) = [] := by
  simp only [observe, sel, leaR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [lea_step, live, accessOf_lea, accessOf_bt]

theorem sel_rsp : ∀ x ∈ observe s sel, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, sel, leaR]
  simp only [lea_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem sel_straight (link : Link) (text : TextLoaded link s.mem) : Straight link sel s := by
  simp only [Straight, sel, leaR]
  simp only [lea_step, bt_step, live]
  simp [text]

theorem prep_facts :
    (runBlock prep s).ms = none ∧ (runBlock prep s).rip = s.rip + BitVec.ofNat 64 8 ∧
    (runBlock prep s).regs.get .rdi = s.regs.get .rsp ∧
    (runBlock prep s).regs.get .rsi = s.regs.get .rsp + 0x58 ∧
    (∀ g, g ∉ [GPR.rdi, .rsi] → (runBlock prep s).regs.get g = s.regs.get g) ∧
    (runBlock prep s).mem = s.mem := by
  simp only [runBlock, prep, List.foldl, leaR]
  simp only [lea_step, movReg_step, live]
  refine ⟨trivial, by simp [rip_add], by simp (config := {decide := true}) [Regs.get_set_ne],
    by simp (config := {decide := true}) [Regs.get_set_ne], ?_, by simp⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  obtain ⟨h1, h2⟩ := hg
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm h1), Regs.get_set_ne _ _ _ _ (Ne.symm h2)]

theorem prep_access : accessList (observe s prep) = [] := by
  simp only [observe, prep, leaR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [movReg_step, live, accessOf_lea, accessOf_movReg]

theorem prep_rsp : ∀ x ∈ observe s prep, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, prep, leaR]
  simp only [movReg_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem prep_straight (link : Link) (text : TextLoaded link s.mem) : Straight link prep s := by
  simp only [Straight, prep, leaR]
  simp only [lea_step, movReg_step, live]
  simp [text]

theorem next_facts :
    (runBlock next s).ms = none ∧ (runBlock next s).rip = s.rip + BitVec.ofNat 64 7 ∧
    (runBlock next s).regs.get .rbx = s.regs.get .rbx + 0x20 ∧
    (runBlock next s).regs.get .r15 = s.regs.get .r15 + 1 ∧
    (∀ g, g ∉ [GPR.rbx, .r15] → (runBlock next s).regs.get g = s.regs.get g) ∧
    (runBlock next s).mem = s.mem := by
  simp only [runBlock, next, List.foldl]
  simp only [addRI_step, inc_step, live]
  refine ⟨trivial, by simp [rip_add], by simp (config := {decide := true}) [Regs.get_set_ne],
    by simp (config := {decide := true}) [Regs.get_set_ne], ?_, by simp⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  obtain ⟨h1, h2⟩ := hg
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm h1), Regs.get_set_ne _ _ _ _ (Ne.symm h2)]

theorem next_access : accessList (observe s next) = [] := by
  simp only [observe, next, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [addRI_step, live, accessOf_binRegImm, accessOf_inc]

theorem next_rsp : ∀ x ∈ observe s next, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, next]
  simp only [addRI_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem next_straight (link : Link) (text : TextLoaded link s.mem) : Straight link next s := by
  simp only [Straight, next]
  simp only [addRI_step, inc_step, live]
  simp [text]

end

end Ssz.X86_64.ssz_verify_merkle_proof
