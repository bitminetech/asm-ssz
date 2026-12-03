import SszProofs.X86_64.ssz_subtree_root.Blocks1

/-! The blocks of `ssz_subtree_root` from the leaf count to the leaf loop: `cntB`, `capB`,
`workB`, `sizeB`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (rip_add plain_of ld stR stI movR leaI cmpMI nv)
open Ssz.X86_64.ssz_get_generalized_index (clCount)
open Crypto.ARM64.Imported (DataAccess)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem cnt_facts :
    (runBlock cntB s).ms = none ∧ (runBlock cntB s).rip = s.rip + BitVec.ofNat 64 12 ∧
    (runBlock cntB s).mem = s.mem ∧ (runBlock cntB s).flags.df = s.flags.df ∧
    (runBlock cntB s).flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .rsp + 8)) 0x40
      (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags) ∧
    (runBlock cntB s).regs.get .rax = s.regs.get .rax - s.regs.get .rcx ∧
    (runBlock cntB s).regs.get .rcx = s.mem.readSize .q (s.regs.get .rsp + 8) ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → (runBlock cntB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, cntB, List.foldl, ld, bin, cmpRI]
  simp only [ssz_level_leaf.subRR_step, movLoad_step, cmpRegImm_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_, ?_⟩
  · simp [df_sub]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1 n2
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem cnt_access : accessList (observe s cntB) = [⟨false, s.regs.get .rsp + 8, 8⟩] := by
  simp only [observe, cntB, ld, bin, cmpRI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [ssz_level_leaf.subRR_step, movLoad_step, cmpRegImm_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem cnt_rsp : ∀ x ∈ observe s cntB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, cntB, ld, bin, cmpRI]
  simp (config := {decide := true}) [ssz_level_leaf.subRR_step, movLoad_step, cmpRegImm_step, live, Regs.get_set_ne]

theorem cnt_straight (link : Link) (text : TextLoaded link s.mem) : Straight link cntB s := by
  simp only [Straight, cntB, ld, bin, cmpRI]
  simp only [ssz_level_leaf.subRR_step, movLoad_step, cmpRegImm_step, live]
  simp [text]

theorem cap_facts :
    (runBlock capB s).ms = none ∧ (runBlock capB s).rip = s.rip + BitVec.ofNat 64 15 ∧
    (runBlock capB s).mem = s.mem ∧ (runBlock capB s).flags.df = s.flags.df ∧
    (runBlock capB s).regs.get .rax =
      (if (1#64 <<< ((s.regs.get .rcx).toNat % 64)).toNat < (s.regs.get .rax).toNat
        then 1#64 <<< ((s.regs.get .rcx).toNat % 64) else s.regs.get .rax) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → (runBlock capB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, capB, List.foldl, movD, shlCl, bin, cmova]
  simp only [ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, ssz_level_leaf.cmpRR_step,
    cmova_step, live]
  have one : ((1 : Val) &&& Size.d.mask &&& Size.d.mask : Val) = 1#64 := by decide
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_⟩
  · simp only [df_sub]
    split <;> simp [df_shift]
  · simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
    rw [ssz_value_level.a_sub, one, ssz_get_generalized_index.clCount_eq]
    simp (config := {decide := true}) only [Regs.get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      decide_eq_true_eq]
  · intro g n1 n2
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

/-- The leaf work address the work block computes from the depth word `d`. -/
def workLw (s : Cpu) (d : Val) : Val := s.regs.get .r13 + 8 + ((d + 1#64) <<< 5) * 1 + 0 + 0x20

theorem work_facts :
    let M1 := s.mem.writeSize .q (s.regs.get .rsp + 0x18) (s.regs.get .rax)
    let d := M1.readSize .q (s.regs.get .rsp + 8)
    let M2 := M1.writeSize .q (s.regs.get .rsp + 0x30) (workLw s d)
    (runBlock workB s).ms = none ∧ (runBlock workB s).rip = s.rip + BitVec.ofNat 64 39 ∧
    (runBlock workB s).mem = M2 ∧ (runBlock workB s).flags.df = s.flags.df ∧
    (runBlock workB s).flags = Flags.sub .q (M2.readSize .q (s.regs.get .r12 + 0)) 0
      (Flags.shiftFlags .shl .q (d + 1#64) ((d + 1#64) <<< 5) 5 (s.oracle.bits s.oracle.cursor)
        (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 1 + 1))
        (Flags.inc .q d s.flags)) ∧
    (runBlock workB s).regs.get .r14 = s.regs.get .r13 + 8 ∧
    (runBlock workB s).regs.get .r15 = s.regs.get .r13 + 8 + ((d + 1#64) <<< 5) * 1 + 0 ∧
    (runBlock workB s).regs.get .rax = workLw s d ∧
    (∀ g, g ≠ .rax → g ≠ .r14 → g ≠ .r15 → (runBlock workB s).regs.get g = s.regs.get g) := by
  intro M1 d M2
  simp only [runBlock, workB, List.foldl, ld, stR, leaI, incR, shlI, leaX, cmpMI]
  simp (config := {decide := true}) only [movStore_step, lea_step, movLoad_step, inc_step,
    ssz_get_generalized_index.shlI_step, ssz_get_generalized_index.leaIdx_step, cmpMI_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, M1, M2, d, workLw, df_sub, df_shift, df_inc]
  intro g n1 n2 n3
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3)]

theorem work_access :
    accessList (observe s workB) = [⟨true, s.regs.get .rsp + 0x18, 8⟩, ⟨false, s.regs.get .rsp + 8, 8⟩,
      ⟨true, s.regs.get .rsp + 0x30, 8⟩, ⟨false, s.regs.get .r12 + 0, 8⟩] := by
  simp only [observe, workB, ld, stR, leaI, incR, shlI, leaX, cmpMI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movStore_step, lea_step, movLoad_step, inc_step,
    ssz_get_generalized_index.shlI_step, ssz_get_generalized_index.leaIdx_step, cmpMI_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem work_rsp : ∀ x ∈ observe s workB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, workB, ld, stR, leaI, incR, shlI, leaX, cmpMI]
  simp (config := {decide := true}) [movStore_step, lea_step, movLoad_step, inc_step,
    ssz_get_generalized_index.shlI_step, ssz_get_generalized_index.leaIdx_step, cmpMI_step, live, Regs.get_set_ne]

theorem work_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x18))
    (t2 : TextApart link (s.regs.get .rsp + 0x30)) : Straight link workB s := by
  have t1' : TextApart link (s.regs.get .rsp + 24#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 48#64) := t2
  simp only [Straight, workB, ld, stR, leaI, incR, shlI, leaX, cmpMI]
  simp (config := {decide := true}) only [movStore_step, lea_step, movLoad_step, inc_step,
    ssz_get_generalized_index.shlI_step, ssz_get_generalized_index.leaIdx_step, cmpMI_step, live]
  simp [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2']

theorem size_facts :
    (runBlock sizeB s).ms = none ∧ (runBlock sizeB s).rip = s.rip + BitVec.ofNat 64 16 ∧
    (runBlock sizeB s).mem = s.mem.writeSize .q (s.regs.get .rax + 0)
      (s.mem.readSize .q (s.regs.get .r13 + 0) - (s.regs.get .rax - s.regs.get .r13)) ∧
    (runBlock sizeB s).flags.df = s.flags.df ∧
    (∀ g, g ≠ .rdx → g ≠ .rcx → (runBlock sizeB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, sizeB, List.foldl, ld, stR, movR, bin]
  simp only [movReg_step, ssz_level_leaf.subRR_step, movLoad_step, movStore_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, df_sub]
  intro g n1 n2
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem size_access :
    accessList (observe s sizeB) = [⟨false, s.regs.get .r13 + 0, 8⟩, ⟨true, s.regs.get .rax + 0, 8⟩] := by
  simp only [observe, sizeB, ld, stR, movR, bin, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step, movLoad_step, movStore_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem size_rsp : ∀ x ∈ observe s sizeB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, sizeB, ld, stR, movR, bin]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step, movLoad_step, movStore_step, live,
    Regs.get_set_ne]

theorem size_straight (link : Link) (text : TextLoaded link s.mem) (t : TextApart link (s.regs.get .rax)) :
    Straight link sizeB s := by
  simp only [Straight, sizeB, ld, stR, movR, bin]
  simp only [movReg_step, ssz_level_leaf.subRR_step, movLoad_step, movStore_step, live]
  simp [text, Regs.get_set_ne, textLoaded_store t]

end

end Ssz.X86_64.ssz_subtree_root
