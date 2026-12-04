import SszProofs.X86_64.ssz_subtree_root.Loop5

/-! The register blocks of the closing loop and the final copy of `ssz_subtree_root`: the
accesses of `c1B`, and `zjB`, the argument pair at 0x1a9, `c2B`, `outH`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (rip_add plain_of ld stR stI movR leaI cmpMI nv)
open Crypto.ARM64.Imported (DataAccess)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem c1_access : accessList (observe s c1B) = [⟨false, s.regs.get .rsp + 0x28, 8⟩] := by
  simp only [observe, c1B, movR, shlI, bin, cmpMI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, ssz_get_generalized_index.shlI_step, addRR_step,
    ssz_get_generalized_index.cmpMI_step, live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    extraAccesses, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem c1_rsp : ∀ x ∈ observe s c1B, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, c1B, movR, shlI, bin, cmpMI]
  simp (config := {decide := true}) [movReg_step, ssz_get_generalized_index.shlI_step, addRR_step,
    ssz_get_generalized_index.cmpMI_step, live, Regs.get_set_ne]

theorem c1_straight (link : Link) (text : TextLoaded link s.mem) : Straight link c1B s := by
  simp only [Straight, c1B, movR, shlI, bin, cmpMI]
  simp (config := {decide := true}) only [movReg_step, ssz_get_generalized_index.shlI_step, addRR_step,
    ssz_get_generalized_index.cmpMI_step, live]
  simp [text]

theorem zj_facts :
    (runBlock zjB s).ms = none ∧ (runBlock zjB s).rip = s.rip + BitVec.ofNat 64 20 ∧
    (runBlock zjB s).mem = s.mem.writeSize .q (s.regs.get .rsp + 0x28) 1 ∧
    (runBlock zjB s).flags.df = s.flags.df ∧
    (runBlock zjB s).regs.get .rdx = (s.regs.get .rbp <<< 5) + s.mem.readSize .q (s.regs.get .rbx + 0x28) ∧
    (∀ g, g ≠ .rdx → (runBlock zjB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, zjB, List.foldl, movR, shlI, binM, stI]
  simp (config := {decide := true}) only [movReg_step, ssz_get_generalized_index.shlI_step, addRMd_step,
    stImm_step, live]
  refine ⟨trivial, by simp [rip_add], by simp (config := {decide := true}) [Regs.get_set_ne], ?_, ?_, ?_⟩
  · simp [df_add, df_shift]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g n1
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem zj_access :
    accessList (observe s zjB) = [⟨false, s.regs.get .rbx + 0x28, 8⟩, ⟨true, s.regs.get .rsp + 0x28, 8⟩] := by
  simp only [observe, zjB, movR, shlI, binM, stI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, ssz_get_generalized_index.shlI_step, addRMd_step, stImm_step,
    live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem zj_rsp : ∀ x ∈ observe s zjB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, zjB, movR, shlI, binM, stI]
  simp (config := {decide := true}) [movReg_step, ssz_get_generalized_index.shlI_step, addRMd_step, stImm_step,
    live, Regs.get_set_ne]

theorem zj_straight (link : Link) (text : TextLoaded link s.mem) (t : TextApart link (s.regs.get .rsp + 0x28)) :
    Straight link zjB s := by
  have t' : TextApart link (s.regs.get .rsp + 40#64) := t
  simp only [Straight, zjB, movR, shlI, binM, stI]
  simp (config := {decide := true}) only [movReg_step, ssz_get_generalized_index.shlI_step, addRMd_step,
    stImm_step, live]
  simp [text, Regs.get_set_ne, textLoaded_store t']

theorem argP_facts :
    (runBlock [movR .rdi .rbx, movR .rcx .r15] s).ms = none ∧
    (runBlock [movR .rdi .rbx, movR .rcx .r15] s).rip = s.rip + BitVec.ofNat 64 6 ∧
    (runBlock [movR .rdi .rbx, movR .rcx .r15] s).mem = s.mem ∧
    (runBlock [movR .rdi .rbx, movR .rcx .r15] s).flags = s.flags ∧
    (runBlock [movR .rdi .rbx, movR .rcx .r15] s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock [movR .rdi .rbx, movR .rcx .r15] s).regs.get .rcx = s.regs.get .r15 ∧
    (∀ g, g ≠ .rdi → g ≠ .rcx → (runBlock [movR .rdi .rbx, movR .rcx .r15] s).regs.get g = s.regs.get g) := by
  simp only [runBlock, List.foldl, movR]
  simp only [movReg_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, trivial, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g n1 n2
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem argP_access : accessList (observe s [movR .rdi .rbx, movR .rcx .r15]) = [] := by
  simp only [observe, movR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [movReg_step, live, accessOf_movReg]

theorem argP_rsp : ∀ x ∈ observe s [movR .rdi .rbx, movR .rcx .r15], x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, movR]
  simp (config := {decide := true}) [movReg_step, live, Regs.get_set_ne]

theorem argP_straight (link : Link) (text : TextLoaded link s.mem) :
    Straight link [movR .rdi .rbx, movR .rcx .r15] s := by
  simp only [Straight, movR]
  simp only [movReg_step, live]
  simp [text]

theorem c2_facts :
    (runBlock c2B s).ms = none ∧ (runBlock c2B s).rip = s.rip + BitVec.ofNat 64 20 ∧
    (runBlock c2B s).mem = s.mem ∧ (runBlock c2B s).flags.df = s.flags.df ∧
    (runBlock c2B s).regs.get .rdi = s.regs.get .rbx ∧ (runBlock c2B s).regs.get .rsi = s.regs.get .r15 ∧
    (runBlock c2B s).regs.get .rdx = (s.regs.get .rbp <<< 5) + s.mem.readSize .q (s.regs.get .rbx + 0x28) ∧
    (runBlock c2B s).regs.get .rcx = s.regs.get .r15 ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock c2B s).regs.get g = s.regs.get g) := by
  simp only [runBlock, c2B, List.foldl, movR, shlI, binM]
  simp (config := {decide := true}) only [movReg_step, ssz_get_generalized_index.shlI_step, addRMd_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [df_add, df_shift]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1 n2 n3 n4
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3),
    Regs.get_set_ne _ _ _ _ (Ne.symm n4)]

theorem c2_access : accessList (observe s c2B) = [⟨false, s.regs.get .rbx + 0x28, 8⟩] := by
  simp only [observe, c2B, movR, shlI, binM, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, ssz_get_generalized_index.shlI_step, addRMd_step,
    live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem c2_rsp : ∀ x ∈ observe s c2B, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, c2B, movR, shlI, binM]
  simp (config := {decide := true}) [movReg_step, ssz_get_generalized_index.shlI_step, addRMd_step,
    live, Regs.get_set_ne]

theorem c2_straight (link : Link) (text : TextLoaded link s.mem) : Straight link c2B s := by
  simp only [Straight, c2B, movR, shlI, binM]
  simp (config := {decide := true}) only [movReg_step, ssz_get_generalized_index.shlI_step, addRMd_step, live]
  simp [text]

theorem outH_facts :
    (runBlock outH s).ms = none ∧ (runBlock outH s).rip = s.rip + BitVec.ofNat 64 12 ∧
    (runBlock outH s).mem = s.mem ∧ (runBlock outH s).flags.df = s.flags.df ∧
    (runBlock outH s).regs.get .rcx = (s.mem.readSize .q (s.regs.get .rsp + 8) <<< 5) + s.regs.get .r14 ∧
    (∀ g, g ≠ .rcx → (runBlock outH s).regs.get g = s.regs.get g) := by
  simp only [runBlock, outH, List.foldl, ld, shlI, bin]
  simp (config := {decide := true}) only [movLoad_step, ssz_get_generalized_index.shlI_step, addRR_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_⟩
  · simp [df_add, df_shift]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g n1
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem outH_access : accessList (observe s outH) = [⟨false, s.regs.get .rsp + 8, 8⟩] := by
  simp only [observe, outH, ld, shlI, bin, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.shlI_step, addRR_step,
    live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem outH_rsp : ∀ x ∈ observe s outH, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, outH, ld, shlI, bin]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.shlI_step, addRR_step,
    live, Regs.get_set_ne]

theorem outH_straight (link : Link) (text : TextLoaded link s.mem) : Straight link outH s := by
  simp only [Straight, outH, ld, shlI, bin]
  simp (config := {decide := true}) only [movLoad_step, ssz_get_generalized_index.shlI_step, addRR_step, live]
  simp [text]

end

end Ssz.X86_64.ssz_subtree_root
