import SszProofs.X86_64.ssz_build_proof.Next
import SszProofs.X86_64.ssz_level_root.MixBytes

/-! The blocks of the mixin turn of `ssz_build_proof` (offsets 299 to 497): `mixB` (bit
`t − 1` of the index, `used + 1`, the node address), `b354` (the length word into the node)
and `rightB` (the range and the arguments of `ssz_subtree_root`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add rip_add plain_of)
open Ssz.X86_64.ssz_get_generalized_index (clCount)

theorem df_dec' (sz : Size) (x : Val) (f : Flags) : (Flags.dec sz x f).df = f.df := by
  simp only [Flags.dec, Flags.fromResult]

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem mixB_facts :
    (runBlock mixB s).ms = none ∧ (runBlock mixB s).rip = s.rip + BitVec.ofNat 64 31 ∧
    (runBlock mixB s).mem = s.mem ∧ (runBlock mixB s).flags.df = s.flags.df ∧
    (runBlock mixB s).regs.get .rcx = s.regs.get .rcx - 1#64 ∧
    (runBlock mixB s).regs.get .rax = s.regs.get .r15 >>> ((s.regs.get .rcx - 1#64).toNat % 64) ∧
    (runBlock mixB s).regs.get .r14 = s.regs.get .r14 + 1#64 ∧
    (runBlock mixB s).regs.get .rdx = ((s.regs.get .rbp - (s.regs.get .r14 + 1#64)) <<< (5 : Nat)) +
      s.mem.readSize .q (s.regs.get .rsp + 0x68) + 0x18 ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r14 → (runBlock mixB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, mixB, List.foldl]
  simp (config := {decide := true}) only [decR_step, movReg_step, ssz_get_generalized_index.shrCl_step, inc_step,
    ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [df_add, df_shift, df_sub, df_inc]
    split <;> simp [df_dec', df_shift]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, ssz_get_generalized_index.clCount_eq]
  intro g n1 n2 n3 n4
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)]

theorem mixB_access :
    accessList (observe s mixB) = [⟨false, s.regs.get .rsp + 0x68, 8⟩] := by
  simp only [observe, mixB, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [decR_step, movReg_step, ssz_get_generalized_index.shrCl_step, inc_step,
    ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem mixB_rsp : ∀ x ∈ observe s mixB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, mixB]
  simp (config := {decide := true}) [decR_step, movReg_step, ssz_get_generalized_index.shrCl_step, inc_step,
    ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, live, Regs.get_set_ne]

theorem mixB_straight (link : Link) (text : TextLoaded link s.mem) : Straight link mixB s := by
  simp only [Straight, mixB]
  simp (config := {decide := true}) only [decR_step, movReg_step, ssz_get_generalized_index.shrCl_step, inc_step,
    ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, live]
  simp [text]

theorem lenB_facts :
    (runBlock b354 s).ms = none ∧ (runBlock b354 s).rip = s.rip + BitVec.ofNat 64 32 ∧
    (runBlock b354 s).mem = (((s.mem.writeSize .q (s.regs.get .rdx + 0) (s.mem.readSize .q (s.regs.get .r12 + 0x38))).writeSize
      .q (s.regs.get .rdx + 8) 0).writeSize .q (s.regs.get .rdx + 0x10) 0).writeSize .q (s.regs.get .rdx + 0x18) 0 ∧
    (runBlock b354 s).flags = s.flags ∧
    (∀ g, g ≠ .rax → (runBlock b354 s).regs.get g = s.regs.get g) := by
  simp only [runBlock, b354, List.foldl]
  simp only [movLoad_step, movStore_step, stImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem lenB_access :
    accessList (observe s b354) = [⟨false, s.regs.get .r12 + 0x38, 8⟩, ⟨true, s.regs.get .rdx + 0, 8⟩,
      ⟨true, s.regs.get .rdx + 8, 8⟩, ⟨true, s.regs.get .rdx + 0x10, 8⟩, ⟨true, s.regs.get .rdx + 0x18, 8⟩] := by
  simp only [observe, b354, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movStore_step, stImm_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem lenB_rsp : ∀ x ∈ observe s b354, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b354]
  simp (config := {decide := true}) [movLoad_step, movStore_step, stImm_step, live, Regs.get_set_ne]

theorem lenB_straight (link : Link) (text : TextLoaded link s.mem) (t0 : TextApart link (s.regs.get .rdx + 0))
    (t1 : TextApart link (s.regs.get .rdx + 8)) (t2 : TextApart link (s.regs.get .rdx + 0x10))
    (t3 : TextApart link (s.regs.get .rdx + 0x18)) : Straight link b354 s := by
  have t0' : TextApart link (s.regs.get .rdx) := by simpa using t0
  have t1' : TextApart link (s.regs.get .rdx + 8#64) := t1
  have t2' : TextApart link (s.regs.get .rdx + 16#64) := t2
  have t3' : TextApart link (s.regs.get .rdx + 24#64) := t3
  simp only [Straight, b354]
  simp only [movLoad_step, movStore_step, stImm_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t0', textLoaded_store t1',
    textLoaded_store t2', textLoaded_store t3']

theorem afB_facts :
    (runBlock b388 s).ms = none ∧ (runBlock b388 s).rip = s.rip + BitVec.ofNat 64 8 ∧
    (runBlock b388 s).mem = s.mem ∧ (runBlock b388 s).flags = s.flags ∧
    (runBlock b388 s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock b388 s).regs.get .rsi = s.mem.readSize .q (s.regs.get .r12 + 0x10) ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → (runBlock b388 s).regs.get g = s.regs.get g) := by
  simp only [runBlock, b388, List.foldl]
  simp only [movReg_step, movLoad_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1 n2
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem afB_access :
    accessList (observe s b388) = [⟨false, s.regs.get .r12 + 0x10, 8⟩] := by
  simp only [observe, b388, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, movLoad_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem afB_rsp : ∀ x ∈ observe s b388, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b388]
  simp (config := {decide := true}) [movReg_step, movLoad_step, live, Regs.get_set_ne]

theorem afB_straight (link : Link) (text : TextLoaded link s.mem) : Straight link b388 s := by
  simp only [Straight, b388]
  simp only [movReg_step, movLoad_step, live]
  simp [text]

end

end Ssz.X86_64.ssz_build_proof
