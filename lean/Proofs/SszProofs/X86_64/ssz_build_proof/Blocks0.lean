import SszProofs.X86_64.ssz_build_proof.Entry
import SszProofs.X86_64.ssz_hash_tree_root.Blocks
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps

/-! The head blocks of `ssz_build_proof` over any live state: `b17` (offsets 17 to 58: the
argument stores, the gindex word, ROOT_NODE, `test`) and `b74` (74 to 82). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)

theorem argB_plain : ∀ i ∈ b17, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem sizeB_plain : ∀ i ∈ b74, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

/-- The memory after the three argument stores. -/
def argM0 (s : Cpu) : Mem :=
  ((s.mem.writeSize .q (s.regs.get .rsp + 0x60) (s.regs.get .rsi)).writeSize .q (s.regs.get .rsp + 0x68)
    (s.regs.get .r8)).writeSize .q (s.regs.get .rsp + 0x70) (s.regs.get .rcx)

/-- The gindex word. -/
def gidxW (s : Cpu) : Val := (argM0 s).readSize .q (s.regs.get .rdx + 0)

/-- ROOT_NODE. -/
def rootW (s : Cpu) : Val :=
  (argM0 s).readSize .q (s.regs.get .rdi + 0x28) * 0x48 + (argM0 s).readSize .q (s.regs.get .rdi + 8) +
    s.regs.get .rdi

def argM (s : Cpu) : Mem := (argM0 s).writeSize .q (s.regs.get .rsp + 0x78) (rootW s)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem argB_facts :
    (runBlock b17 s).ms = none ∧ (runBlock b17 s).rip = s.rip + BitVec.ofNat 64 41 ∧
    (runBlock b17 s).mem = argM s ∧ (runBlock b17 s).flags.df = s.flags.df ∧
    Cc.e.eval (runBlock b17 s).flags = decide (gidxW s = 0) ∧
    (runBlock b17 s).regs.get .r15 = gidxW s ∧ (runBlock b17 s).regs.get .r12 = rootW s ∧
    (runBlock b17 s).regs.get .rsp = s.regs.get .rsp ∧ (runBlock b17 s).regs.get .rdi = s.regs.get .rdi ∧
    (runBlock b17 s).regs.get .rcx = s.regs.get .rcx ∧ (runBlock b17 s).regs.get .rbx = s.regs.get .rbx ∧
    (runBlock b17 s).regs.get .rbp = s.regs.get .rbp ∧ (runBlock b17 s).regs.get .r13 = s.regs.get .r13 ∧
    (runBlock b17 s).regs.get .r14 = s.regs.get .r14 := by
  simp only [runBlock, b17, List.foldl]
  simp only [movLoad_step, movStore_step, imul3_step, addRMd_step, ssz_get_generalized_index.addRR_step,
    testRR_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, argM, argM0, gidxW, rootW,
    df_add, df_mul, df_logic, ssz_value_level.e_logic]

theorem argB_access :
    accessList (observe s b17) = [⟨true, s.regs.get .rsp + 0x60, 8⟩, ⟨true, s.regs.get .rsp + 0x68, 8⟩,
      ⟨true, s.regs.get .rsp + 0x70, 8⟩, ⟨false, s.regs.get .rdx + 0, 8⟩, ⟨false, s.regs.get .rdi + 0x28, 8⟩,
      ⟨false, s.regs.get .rdi + 8, 8⟩, ⟨true, s.regs.get .rsp + 0x78, 8⟩] := by
  simp only [observe, b17, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movStore_step, imul3_step, addRMd_step,
    ssz_get_generalized_index.addRR_step, live, accessOf_load, accessOf_store,
    accessOf_imulr, accessOf_addRMd, accessOf_binRegReg, Regs.get_set_ne, rootW,
    argM0]

theorem argB_rsp : ∀ x ∈ observe s b17, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b17]
  simp (config := {decide := true}) [movLoad_step, movStore_step, imul3_step, addRMd_step,
    ssz_get_generalized_index.addRR_step, live, Regs.get_set_ne]

theorem argB_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ k : Nat, k ∈ [0x60, 0x68, 0x70, 0x78] → TextApart link (s.regs.get .rsp + BitVec.ofNat 64 k)) :
    Straight link b17 s := by
  have c0 := ta 0x60 (by simp); have c1 := ta 0x68 (by simp); have c2 := ta 0x70 (by simp)
  have c3 := ta 0x78 (by simp)
  simp only [Straight, b17]
  simp only [movLoad_step, movStore_step, imul3_step, addRMd_step, ssz_get_generalized_index.addRR_step,
    testRR_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, BitVec.add_assoc, textLoaded_store c0,
    textLoaded_store c1, textLoaded_store c2, textLoaded_store c3]

theorem sizeB_facts :
    (runBlock b74 s).ms = none ∧ (runBlock b74 s).rip = s.rip + BitVec.ofNat 64 8 ∧
    (runBlock b74 s).mem = s.mem ∧ (runBlock b74 s).flags.df = s.flags.df ∧
    (runBlock b74 s).flags.cf = decide ((s.mem.readSize .q (s.regs.get .rcx + 0)).toNat <
      (s.mem.readSize .q (s.regs.get .r12 + 0x40)).toNat) ∧
    (∀ g, g ≠ .rax → (runBlock b74 s).regs.get g = s.regs.get g) := by
  simp only [runBlock, b74, List.foldl]
  simp only [movLoad_step, ssz_subtree_root.cmpRM_step', live]
  refine ⟨trivial, by simp [rip_add], by simp, ?_, ?_, ?_⟩
  · simp [df_sub]
  · simp (config := {decide := true}) [Regs.get_set_ne, ssz_value_level.sub_cf]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]

theorem sizeB_access :
    accessList (observe s b74) = [⟨false, s.regs.get .rcx + 0, 8⟩, ⟨false, s.regs.get .r12 + 0x40, 8⟩] := by
  simp only [observe, b74, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, live, accessOf_load, ssz_subtree_root.accessOf_cmpRM,
    Regs.get_set_ne]

theorem sizeB_rsp : ∀ x ∈ observe s b74, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b74]
  simp (config := {decide := true}) [movLoad_step, live, Regs.get_set_ne]

theorem sizeB_straight (link : Link) (text : TextLoaded link s.mem) : Straight link b74 s := by
  simp only [Straight, b74]
  simp [movLoad_step, ssz_subtree_root.cmpRM_step', live, text]

end

end Ssz.X86_64.ssz_build_proof
