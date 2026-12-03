import SszProofs.X86_64.ssz_subtree_root.Blocks2

/-! The blocks of the three loops of `ssz_subtree_root`: `leafB`, `m21B`, `mergeB`, `storeH`,
`c41B`, `c1B`, `zjB`, `c2B`, `outH`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (rip_add plain_of ld stR stI movR leaI cmpMI nv)
open Ssz.X86_64.ssz_get_generalized_index (clCount clCount_eq)
open Crypto.ARM64.Imported (DataAccess)

theorem leaf_plain : ∀ i ∈ leafB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem m21_plain : ∀ i ∈ m21B, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem merge_plain : ∀ i ∈ mergeB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem storeH_plain : ∀ i ∈ storeH, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem c41_plain : ∀ i ∈ c41B, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem c1_plain : ∀ i ∈ c1B, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem zj_plain : ∀ i ∈ zjB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem c2_plain : ∀ i ∈ c2B, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem outH_plain : ∀ i ∈ outH, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem argP_plain : ∀ i ∈ [movR .rdi .rbx, movR .rcx .r15], Crypto.X86_64.isReturn i = false ∧ isCall i = false :=
  plain_of _ (by decide)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem leaf_facts :
    (runBlock leafB s).ms = none ∧ (runBlock leafB s).rip = s.rip + BitVec.ofNat 64 31 ∧
    (runBlock leafB s).mem = s.mem.writeSize .q (s.regs.get .rsp + 0x20)
      (s.mem.readSize .q (s.regs.get .rsp + 0) + s.regs.get .rbp) ∧
    (runBlock leafB s).flags.df = s.flags.df ∧
    (runBlock leafB s).regs.get .rdi = s.regs.get .rbx ∧ (runBlock leafB s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock leafB s).regs.get .rdx = s.regs.get .rsp + 0x20 ∧
    (runBlock leafB s).regs.get .rcx = (s.mem.writeSize .q (s.regs.get .rsp + 0x20)
      (s.mem.readSize .q (s.regs.get .rsp + 0) + s.regs.get .rbp)).readSize .q (s.regs.get .rsp + 0x30) ∧
    (runBlock leafB s).regs.get .r8 = s.regs.get .r15 ∧
    (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → g ≠ .r8 →
      (runBlock leafB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, leafB, List.foldl, ld, stR, movR, leaI, bin]
  simp only [movLoad_step, addRR_step, movStore_step, movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, df_add]
  intro g n1 n2 n3 n4 n5 n6
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3),
    Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5), Regs.get_set_ne _ _ _ _ (Ne.symm n6)]

theorem leaf_access :
    accessList (observe s leafB) = [⟨false, s.regs.get .rsp + 0, 8⟩, ⟨true, s.regs.get .rsp + 0x20, 8⟩,
      ⟨false, s.regs.get .rsp + 0x30, 8⟩] := by
  simp only [observe, leafB, ld, stR, movR, leaI, bin, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, addRR_step, movStore_step, movReg_step, lea_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem leaf_rsp : ∀ x ∈ observe s leafB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, leafB, ld, stR, movR, leaI, bin]
  simp (config := {decide := true}) [movLoad_step, addRR_step, movStore_step, movReg_step, lea_step, live,
    Regs.get_set_ne]

theorem leaf_straight (link : Link) (text : TextLoaded link s.mem) (t : TextApart link (s.regs.get .rsp + 0x20)) :
    Straight link leafB s := by
  have t' : TextApart link (s.regs.get .rsp + 32#64) := t
  simp only [Straight, leafB, ld, stR, movR, leaI, bin]
  simp only [movLoad_step, addRR_step, movStore_step, movReg_step, lea_step, live]
  simp [text, Regs.get_set_ne, textLoaded_store t']

theorem m21_facts :
    (runBlock m21B s).ms = none ∧ (runBlock m21B s).rip = s.rip + BitVec.ofNat 64 13 ∧
    (runBlock m21B s).mem = s.mem ∧ (runBlock m21B s).flags.df = s.flags.df ∧
    Cc.e.eval (runBlock m21B s).flags =
      decide (((s.regs.get .rbp >>> ((s.mem.readSize .q (s.regs.get .rsp + 0x38)).toNat % 64))).toNat % 2 = 0) ∧
    (runBlock m21B s).regs.get .rcx = s.mem.readSize .q (s.regs.get .rsp + 0x38) ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → (runBlock m21B s).regs.get g = s.regs.get g) := by
  simp only [runBlock, m21B, List.foldl, ld, movR, shrCl, testAl]
  simp only [movLoad_step, movReg_step, ssz_get_generalized_index.shrCl_step, testAl_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_⟩
  · rw [df_testAl]; split <;> simp [df_shift]
  · rw [testAl_e, clCount_eq]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g n1 n2
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem m21_access : accessList (observe s m21B) = [⟨false, s.regs.get .rsp + 0x38, 8⟩] := by
  simp only [observe, m21B, ld, movR, shrCl, testAl, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movReg_step, ssz_get_generalized_index.shrCl_step, testAl_step,
    live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem m21_rsp : ∀ x ∈ observe s m21B, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, m21B, ld, movR, shrCl, testAl]
  simp (config := {decide := true}) [movLoad_step, movReg_step, ssz_get_generalized_index.shrCl_step, testAl_step,
    live, Regs.get_set_ne]

theorem m21_straight (link : Link) (text : TextLoaded link s.mem) : Straight link m21B s := by
  simp only [Straight, m21B, ld, movR, shrCl, testAl]
  simp only [movLoad_step, movReg_step, ssz_get_generalized_index.shrCl_step, testAl_step, live]
  simp [text]

end

end Ssz.X86_64.ssz_subtree_root
