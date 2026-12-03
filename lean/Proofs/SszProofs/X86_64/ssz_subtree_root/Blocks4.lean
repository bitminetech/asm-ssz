import SszProofs.X86_64.ssz_subtree_root.Blocks3

/-! The register blocks of the loops of `ssz_subtree_root`: `mergeB`, `storeH`, `c41B`, `c1B`,
`zjB`, `c2B`, `outH`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (rip_add plain_of ld stR stI movR leaI cmpMI nv)
open Ssz.X86_64.ssz_get_generalized_index (clCount clCount_eq)
open Crypto.ARM64.Imported (DataAccess)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem merge_facts :
    (runBlock mergeB s).ms = none ∧ (runBlock mergeB s).rip = s.rip + BitVec.ofNat 64 17 ∧
    (runBlock mergeB s).mem = s.mem ∧ (runBlock mergeB s).flags.df = s.flags.df ∧
    (runBlock mergeB s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock mergeB s).regs.get .rsi = s.regs.get .r14 + (s.regs.get .rcx <<< 5) * 1 + 0 ∧
    (runBlock mergeB s).regs.get .rdx = s.regs.get .r15 ∧ (runBlock mergeB s).regs.get .rcx = s.regs.get .r15 ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock mergeB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, mergeB, List.foldl, movR, shlI, leaX]
  simp (config := {decide := true}) only [movReg_step, ssz_get_generalized_index.shlI_step,
    ssz_get_generalized_index.leaIdx_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, df_shift]
  intro g n1 n2 n3 n4
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3),
    Regs.get_set_ne _ _ _ _ (Ne.symm n4)]

theorem merge_access : accessList (observe s mergeB) = [] := by
  simp only [observe, mergeB, movR, shlI, leaX, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, ssz_get_generalized_index.shlI_step,
    ssz_get_generalized_index.leaIdx_step, live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    extraAccesses]

theorem merge_rsp : ∀ x ∈ observe s mergeB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, mergeB, movR, shlI, leaX]
  simp (config := {decide := true}) [movReg_step, ssz_get_generalized_index.shlI_step,
    ssz_get_generalized_index.leaIdx_step, live, Regs.get_set_ne]

theorem merge_straight (link : Link) (text : TextLoaded link s.mem) : Straight link mergeB s := by
  simp only [Straight, mergeB, movR, shlI, leaX]
  simp (config := {decide := true}) only [movReg_step, ssz_get_generalized_index.shlI_step,
    ssz_get_generalized_index.leaIdx_step, live]
  simp [text]

theorem storeH_facts :
    (runBlock storeH s).ms = none ∧ (runBlock storeH s).rip = s.rip + BitVec.ofNat 64 13 ∧
    (runBlock storeH s).mem = s.mem ∧ (runBlock storeH s).flags.df = s.flags.df ∧
    (runBlock storeH s).regs.get .rdx = s.regs.get .r14 + (s.mem.readSize .q (s.regs.get .rsp + 0x38) <<< 5) * 1 + 0 ∧
    (∀ g, g ≠ .rcx → g ≠ .rdx → (runBlock storeH s).regs.get g = s.regs.get g) := by
  simp only [runBlock, storeH, List.foldl, ld, shlI, leaX]
  simp (config := {decide := true}) only [movLoad_step, ssz_get_generalized_index.shlI_step,
    ssz_get_generalized_index.leaIdx_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, df_shift]
  intro g n1 n2
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem storeH_access : accessList (observe s storeH) = [⟨false, s.regs.get .rsp + 0x38, 8⟩] := by
  simp only [observe, storeH, ld, shlI, leaX, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.shlI_step,
    ssz_get_generalized_index.leaIdx_step, live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem storeH_rsp : ∀ x ∈ observe s storeH, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, storeH, ld, shlI, leaX]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.shlI_step,
    ssz_get_generalized_index.leaIdx_step, live, Regs.get_set_ne]

theorem storeH_straight (link : Link) (text : TextLoaded link s.mem) : Straight link storeH s := by
  simp only [Straight, storeH, ld, shlI, leaX]
  simp (config := {decide := true}) only [movLoad_step, ssz_get_generalized_index.shlI_step,
    ssz_get_generalized_index.leaIdx_step, live]
  simp [text]

theorem c41_facts :
    (runBlock c41B s).ms = none ∧ (runBlock c41B s).rip = s.rip + BitVec.ofNat 64 12 ∧
    (runBlock c41B s).mem = s.mem ∧ (runBlock c41B s).flags.df = s.flags.df ∧
    Cc.e.eval (runBlock c41B s).flags =
      decide (((s.mem.readSize .q (s.regs.get .rsp + 0x18) >>> ((s.regs.get .rbp &&& Size.d.mask &&& Size.d.mask).toNat % 64))).toNat % 2 = 0) ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → (runBlock c41B s).regs.get g = s.regs.get g) := by
  simp only [runBlock, c41B, List.foldl, ld, movRd, shrCl, testAl]
  simp only [movLoad_step, ssz_get_generalized_index.movRRd_step, ssz_get_generalized_index.shrCl_step, testAl_step,
    live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_⟩
  · rw [df_testAl]; split <;> simp [df_shift]
  · rw [testAl_e, clCount_eq]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g n1 n2
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem c41_access : accessList (observe s c41B) = [⟨false, s.regs.get .rsp + 0x18, 8⟩] := by
  simp only [observe, c41B, ld, movRd, shrCl, testAl, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.movRRd_step,
    ssz_get_generalized_index.shrCl_step, testAl_step, live, accessOf, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem c41_rsp : ∀ x ∈ observe s c41B, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, c41B, ld, movRd, shrCl, testAl]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.movRRd_step,
    ssz_get_generalized_index.shrCl_step, testAl_step, live, Regs.get_set_ne]

theorem c41_straight (link : Link) (text : TextLoaded link s.mem) : Straight link c41B s := by
  simp only [Straight, c41B, ld, movRd, shrCl, testAl]
  simp only [movLoad_step, ssz_get_generalized_index.movRRd_step, ssz_get_generalized_index.shrCl_step, testAl_step,
    live]
  simp [text]

theorem c1_facts :
    (runBlock c1B s).ms = none ∧ (runBlock c1B s).rip = s.rip + BitVec.ofNat 64 16 ∧
    (runBlock c1B s).mem = s.mem ∧ (runBlock c1B s).flags.df = s.flags.df ∧
    Cc.ne.eval (runBlock c1B s).flags = !decide (s.mem.readSize .q (s.regs.get .rsp + 0x28) = 0) ∧
    (runBlock c1B s).regs.get .rsi = (s.regs.get .rbp <<< 5) + s.regs.get .r14 ∧
    (∀ g, g ≠ .rsi → (runBlock c1B s).regs.get g = s.regs.get g) := by
  simp only [runBlock, c1B, List.foldl, movR, shlI, bin, cmpMI]
  simp (config := {decide := true}) only [movReg_step, ssz_get_generalized_index.shlI_step,
    addRR_step, ssz_get_generalized_index.cmpMI_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_⟩
  · simp [df_sub, df_add, df_shift]
  · rw [ssz_value_level.ne_sub]; simp (config := {decide := true}) [Regs.get_set_ne]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

end

end Ssz.X86_64.ssz_subtree_root
