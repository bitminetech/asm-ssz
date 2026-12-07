import SszProofs.X86_64.ssz_deserialize_size.Top4

/-! The straight blocks before the call of DE_TOP: `fixB` (form 0, `next = mem_size + r15`,
the arguments; offsets 0xe9 to 0x10d) and `varB` (form 2 and the arguments; 0x123 to 0x13a). -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI rip_add plain_of)
open Ssz.X86_64.ssz_hash_tree_root (imulI addRM addRR cmpRM rootR)

theorem fixB_plain : ∀ i ∈ fixB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [fixB, argD, Crypto.X86_64.isReturn, isCall, ld, stR, stI, addRR, movR, leaI]
theorem varB_plain : ∀ i ∈ varB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [varB, argD, Crypto.X86_64.isReturn, isCall, stI, movR, leaI]

/-- The memory after `fixB`. -/
def fixM1 (s : Cpu) : Mem := s.mem.writeSize .q (s.regs.get .rsp + 0x10) 0
def fixM (s : Cpu) : Mem :=
  (fixM1 s).writeSize .q (s.regs.get .rsp + 0x28) ((fixM1 s).readSize .q (s.regs.get .r12 + 0x20) + s.regs.get .r15)
def varM (s : Cpu) : Mem := s.mem.writeSize .q (s.regs.get .rsp + 0x10) 2

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem fixB_facts :
    (runBlock fixB s).ms = none ∧ (runBlock fixB s).rip = s.rip + BitVec.ofNat 64 36 ∧
    (runBlock fixB s).mem = fixM s ∧ (runBlock fixB s).flags.df = s.flags.df ∧
    (runBlock fixB s).regs.get .rdi = s.regs.get .rbx ∧ (runBlock fixB s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock fixB s).regs.get .rdx = s.regs.get .rsp ∧ (runBlock fixB s).regs.get .rcx = s.regs.get .rsp + 0x20 ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → g ≠ .rax → (runBlock fixB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, fixB, argD, List.foldl, List.cons_append, List.nil_append, ld, stR, stI, addRR, movR, leaI]
  simp only [movLoad_step, movStore_step, movReg_step, lea_step, stImm_step, ssz_get_generalized_index.addRR_step, live]
  refine ⟨trivial, by simp [rip_add], by simp [fixM, fixM1], by simp [Ssz.X86_64.df_add], ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro g n1 n2 n3 n4 n5
       simp (config := {decide := true}) [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
         Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)])
    | simp (config := {decide := true}) [Regs.get_set_ne]

theorem varB_facts :
    (runBlock varB s).ms = none ∧ (runBlock varB s).rip = s.rip + BitVec.ofNat 64 23 ∧
    (runBlock varB s).mem = varM s ∧ (runBlock varB s).flags.df = s.flags.df ∧
    (runBlock varB s).regs.get .rdi = s.regs.get .rbx ∧ (runBlock varB s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock varB s).regs.get .rdx = s.regs.get .rsp ∧ (runBlock varB s).regs.get .rcx = s.regs.get .rsp + 0x20 ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock varB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, varB, argD, List.foldl, List.cons_append, List.nil_append, stI, movR, leaI]
  simp only [movReg_step, lea_step, stImm_step, live]
  refine ⟨trivial, by simp [rip_add], by simp [varM], trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro g n1 n2 n3 n4
       simp (config := {decide := true}) [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
         Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)])
    | simp (config := {decide := true}) [Regs.get_set_ne]

theorem fixB_access :
    accessList (observe s fixB) = [⟨true, s.regs.get .rsp + 0x10, 8⟩, ⟨false, s.regs.get .r12 + 0x20, 8⟩,
      ⟨true, s.regs.get .rsp + 0x28, 8⟩] := by
  simp only [observe, fixB, argD, List.cons_append, List.nil_append, ld, stR, stI, addRR, movR, leaI, accessList,
    List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, movStore_step, movReg_step, lea_step, stImm_step, ssz_get_generalized_index.addRR_step, live]
  simp (config := {decide := true}) [accessOf_load, accessOf_store, accessOf_stImm, accessOf_lea, accessOf_movReg,
    accessOf_binRegReg, Regs.get_set_ne]

theorem varB_access :
    accessList (observe s varB) = [⟨true, s.regs.get .rsp + 0x10, 8⟩] := by
  simp only [observe, varB, argD, List.cons_append, List.nil_append, stI, movR, leaI, accessList,
    List.flatMap_cons, List.flatMap_nil]
  simp only [movReg_step, lea_step, stImm_step, live]
  simp (config := {decide := true}) [accessOf_stImm, accessOf_lea, accessOf_movReg, Regs.get_set_ne]

theorem fixB_rsp : ∀ x ∈ observe s fixB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, fixB, argD, List.cons_append, List.nil_append, ld, stR, stI, addRR, movR, leaI]
  simp only [movLoad_step, movStore_step, movReg_step, lea_step, stImm_step, ssz_get_generalized_index.addRR_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem varB_rsp : ∀ x ∈ observe s varB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, varB, argD, List.cons_append, List.nil_append, stI, movR, leaI]
  simp only [movReg_step, lea_step, stImm_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem fixB_straight (link : Link) (text : TextLoaded link s.mem)
    (tb : ∀ k : Nat, k ∈ [0x10, 0x28] → TextApart link (s.regs.get .rsp + BitVec.ofNat 64 k)) :
    Straight link fixB s := by
  have t1 := tb 0x10 (by simp); have t2 := tb 0x28 (by simp)
  simp only [Straight, fixB, argD, List.cons_append, List.nil_append, ld, stR, stI, addRR, movR, leaI]
  simp only [movLoad_step, movStore_step, movReg_step, lea_step, stImm_step, ssz_get_generalized_index.addRR_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1, textLoaded_store t2]

theorem varB_straight (link : Link) (text : TextLoaded link s.mem)
    (tb : ∀ k : Nat, k ∈ [0x10] → TextApart link (s.regs.get .rsp + BitVec.ofNat 64 k)) : Straight link varB s := by
  have t1 := tb 0x10 (by simp)
  simp only [Straight, varB, argD, List.cons_append, List.nil_append, stI, movR, leaI]
  simp only [movReg_step, lea_step, stImm_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1]

end

end Ssz.X86_64.DeSer
