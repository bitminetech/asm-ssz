import SszProofs.X86_64.ssz_subtree_root.Code2
import SszProofs.X86_64.ssz_level_root.Blocks

/-! The straight blocks of `ssz_subtree_root` before the leaf loop, over any live state:
final registers, memory, RIP and the direction flag, the exact data accesses, the RSP of
every state, `Straight`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (rip_add plain_of ld stR stI movR leaI cmpMI nv)
open Crypto.ARM64.Imported (DataAccess)

theorem pre_plain : ∀ i ∈ preB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem zeroH_plain : ∀ i ∈ zeroH, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem copy_plain (a b : GPR) (l : Nat) : ∀ i ∈ copy32 a b l, Crypto.X86_64.isReturn i = false ∧ isCall i = false :=
  plain_of _ (by simp [copy32, ld, stR, Crypto.X86_64.isReturn, isCall])
theorem cnt_plain : ∀ i ∈ cntB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem cap_plain : ∀ i ∈ capB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem work_plain : ∀ i ∈ workB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem size_plain : ∀ i ∈ sizeB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

/-- The memory after the pre block: lo, depth and `out` at RSP, RSP + 8, RSP + 0x10. -/
def preM (s : Cpu) : Mem :=
  ((s.mem.writeSize .q (s.regs.get .rsp + 0) (s.mem.readSize .q (s.regs.get .rdx + 0))).writeSize .q
    (s.regs.get .rsp + 8) ((s.mem.writeSize .q (s.regs.get .rsp + 0) (s.mem.readSize .q (s.regs.get .rdx + 0))).readSize .q
      (s.regs.get .rdx + 8))).writeSize .q (s.regs.get .rsp + 0x10) (s.regs.get .r8)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem pre_facts :
    (runBlock preB s).ms = none ∧ (runBlock preB s).rip = s.rip + BitVec.ofNat 64 42 ∧
    (runBlock preB s).mem = preM s ∧
    (runBlock preB s).flags = Flags.sub .q ((preM s).readSize .q (s.regs.get .rsp + 0))
      ((preM s).readSize .q (s.regs.get .rsi + 8)) s.flags ∧
    (runBlock preB s).regs.get .rbx = s.regs.get .rdi ∧ (runBlock preB s).regs.get .r12 = s.regs.get .rsi ∧
    (runBlock preB s).regs.get .r13 = s.regs.get .rcx ∧
    (runBlock preB s).regs.get .rax = (preM s).readSize .q (s.regs.get .rsi + 8) ∧
    (runBlock preB s).regs.get .rcx = (preM s).readSize .q (s.regs.get .rsp + 0) ∧
    (∀ g, g ≠ .rbx → g ≠ .r12 → g ≠ .r13 → g ≠ .rax → g ≠ .rcx → (runBlock preB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, preB, List.foldl, ld, movR, stR, bin]
  simp only [movLoad_step, movReg_step, movStore_step, ssz_level_leaf.cmpRR_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, preM]
  intro g n1 n2 n3 n4 n5
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)]

theorem pre_access :
    accessList (observe s preB) = [⟨false, s.regs.get .rdx + 0, 8⟩, ⟨true, s.regs.get .rsp + 0, 8⟩,
      ⟨false, s.regs.get .rdx + 8, 8⟩, ⟨true, s.regs.get .rsp + 8, 8⟩, ⟨true, s.regs.get .rsp + 0x10, 8⟩,
      ⟨false, s.regs.get .rsi + 8, 8⟩, ⟨false, s.regs.get .rsp + 0, 8⟩] := by
  simp only [observe, preB, ld, movR, stR, bin, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, ssz_level_leaf.cmpRR_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem pre_rsp : ∀ x ∈ observe s preB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, preB, ld, movR, stR, bin]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, ssz_level_leaf.cmpRR_step, live,
    Regs.get_set_ne]

theorem pre_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10] → TextApart link (s.regs.get .rsp + d)) : Straight link preB s := by
  have t0 : TextApart link (s.regs.get .rsp + 0#64) := ta 0 (by simp)
  have t1 : TextApart link (s.regs.get .rsp + 8#64) := ta 8 (by simp)
  have t2 : TextApart link (s.regs.get .rsp + 16#64) := ta 0x10 (by simp)
  have t0' : TextApart link (s.regs.get .rsp) := by simpa using t0
  simp only [Straight, preB, ld, movR, stR, bin]
  simp only [movLoad_step, movReg_step, movStore_step, ssz_level_leaf.cmpRR_step, live]
  simp [text, Regs.get_set_ne, textLoaded_store t0', textLoaded_store t1, textLoaded_store t2]

theorem zeroH_facts :
    (runBlock zeroH s).ms = none ∧ (runBlock zeroH s).rip = s.rip + BitVec.ofNat 64 18 ∧
    (runBlock zeroH s).mem = s.mem ∧ (runBlock zeroH s).flags.df = s.flags.df ∧
    (runBlock zeroH s).regs.get .rcx = (s.mem.readSize .q (s.regs.get .rsp + 8) <<< 5) +
      s.mem.readSize .q (s.regs.get .rbx + 0x28) ∧
    (runBlock zeroH s).regs.get .rdx = s.mem.readSize .q (s.regs.get .rsp + 0x10) ∧
    (∀ g, g ≠ .rcx → g ≠ .rdx → (runBlock zeroH s).regs.get g = s.regs.get g) := by
  simp only [runBlock, zeroH, List.foldl, ld, shlI, binM]
  simp (config := {decide := true}) only [movLoad_step, ssz_get_generalized_index.shlI_step,
    addRMd_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_⟩
  · simp [df_add, df_shift]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g n1 n2
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem zeroH_access :
    accessList (observe s zeroH) = [⟨false, s.regs.get .rsp + 8, 8⟩, ⟨false, s.regs.get .rbx + 0x28, 8⟩,
      ⟨false, s.regs.get .rsp + 0x10, 8⟩] := by
  simp only [observe, zeroH, ld, shlI, binM, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.shlI_step,
    addRMd_step, live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    extraAccesses, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem zeroH_rsp : ∀ x ∈ observe s zeroH, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, zeroH, ld, shlI, binM]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.shlI_step,
    addRMd_step, live, Regs.get_set_ne]

theorem zeroH_straight (link : Link) (text : TextLoaded link s.mem) : Straight link zeroH s := by
  simp only [Straight, zeroH, ld, shlI, binM]
  simp (config := {decide := true}) only [movLoad_step, ssz_get_generalized_index.shlI_step,
    addRMd_step, live]
  simp [text]

/-- `copy32`: the 32 bytes at `B` copied to `A`. -/
theorem copy_facts (src dst : GPR) (l0 : Nat) (A B : Nat) (hs : s.regs.get src = nv B) (hd : s.regs.get dst = nv A)
    (ns : src ≠ .r8 ∧ src ≠ .r9 ∧ src ≠ .r10 ∧ src ≠ .r11) (nd : dst ≠ .r8 ∧ dst ≠ .r9 ∧ dst ≠ .r10 ∧ dst ≠ .r11) :
    (runBlock (copy32 src dst l0) s).ms = none ∧
    (runBlock (copy32 src dst l0) s).rip = s.rip + BitVec.ofNat 64 (l0 + 27) ∧
    (runBlock (copy32 src dst l0) s).mem = copy4 s.mem s.mem A B ∧
    (runBlock (copy32 src dst l0) s).flags = s.flags ∧
    (∀ g, g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → (runBlock (copy32 src dst l0) s).regs.get g = s.regs.get g) := by
  obtain ⟨s1, s2, s3, s4⟩ := ns
  obtain ⟨d1, d2, d3, d4⟩ := nd
  simp only [runBlock, copy32, List.foldl, ld, stR]
  simp only [movLoad_step, movStore_step, live]
  refine ⟨trivial, ?_, ?_, trivial, ?_⟩
  · simp [rip_add]
  · simp [Regs.get_set_ne _ _ _ _ (Ne.symm s1), Regs.get_set_ne _ _ _ _ (Ne.symm s2),
      Regs.get_set_ne _ _ _ _ (Ne.symm s3), Regs.get_set_ne _ _ _ _ (Ne.symm s4),
      Regs.get_set_ne _ _ _ _ (Ne.symm d1), Regs.get_set_ne _ _ _ _ (Ne.symm d2),
      Regs.get_set_ne _ _ _ _ (Ne.symm d3), Regs.get_set_ne _ _ _ _ (Ne.symm d4), hs, hd, copy4, BitVec.ofNat_add]
  · intro g n1 n2 n3 n4
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
      Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)]

theorem copy_access (src dst : GPR) (l0 : Nat) (A B : Nat) (hs : s.regs.get src = nv B) (hd : s.regs.get dst = nv A)
    (ns : src ≠ .r8 ∧ src ≠ .r9 ∧ src ≠ .r10 ∧ src ≠ .r11) (nd : dst ≠ .r8 ∧ dst ≠ .r9 ∧ dst ≠ .r10 ∧ dst ≠ .r11) :
    accessList (observe s (copy32 src dst l0)) = [⟨false, nv B + 0, 8⟩, ⟨false, nv B + 8, 8⟩,
      ⟨false, nv B + 0x10, 8⟩, ⟨false, nv B + 0x18, 8⟩, ⟨true, nv A + 0, 8⟩, ⟨true, nv A + 8, 8⟩,
      ⟨true, nv A + 0x10, 8⟩, ⟨true, nv A + 0x18, 8⟩] := by
  obtain ⟨s1, s2, s3, s4⟩ := ns
  obtain ⟨d1, d2, d3, d4⟩ := nd
  simp only [observe, copy32, ld, stR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, movStore_step, live, accessOf_load, accessOf_store]
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm s1), Regs.get_set_ne _ _ _ _ (Ne.symm s2),
      Regs.get_set_ne _ _ _ _ (Ne.symm s3), Regs.get_set_ne _ _ _ _ (Ne.symm s4),
      Regs.get_set_ne _ _ _ _ (Ne.symm d1), Regs.get_set_ne _ _ _ _ (Ne.symm d2),
      Regs.get_set_ne _ _ _ _ (Ne.symm d3), Regs.get_set_ne _ _ _ _ (Ne.symm d4), hs, hd]

theorem copy_rsp (src dst : GPR) (l0 : Nat) : ∀ x ∈ observe s (copy32 src dst l0), x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, copy32, ld, stR]
  simp (config := {decide := true}) [movLoad_step, movStore_step, live, Regs.get_set_ne]

theorem copy_straight (src dst : GPR) (l0 : Nat) (A : Nat) (hd : s.regs.get dst = nv A)
    (ns : src ≠ .r8 ∧ src ≠ .r9 ∧ src ≠ .r10 ∧ src ≠ .r11)
    (nd : dst ≠ .r8 ∧ dst ≠ .r9 ∧ dst ≠ .r10 ∧ dst ≠ .r11) (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ k, k < 4 → TextApart link (nv (A + 8 * k))) : Straight link (copy32 src dst l0) s := by
  obtain ⟨s1, s2, s3, s4⟩ := ns
  obtain ⟨d1, d2, d3, d4⟩ := nd
  have t0 : TextApart link (nv A) := by simpa using ta 0 (by omega)
  have t1 : TextApart link (nv A + 8#64) := by rw [ssz_level_root.nv_add]; exact ta 1 (by omega)
  have t2 : TextApart link (nv A + 16#64) := by rw [ssz_level_root.nv_add]; exact ta 2 (by omega)
  have t3 : TextApart link (nv A + 24#64) := by rw [ssz_level_root.nv_add]; exact ta 3 (by omega)
  simp only [Straight, copy32, ld, stR]
  simp only [movLoad_step, movStore_step, live]
  simp [text, Regs.get_set_ne _ _ _ _ (Ne.symm d1), Regs.get_set_ne _ _ _ _ (Ne.symm d2),
    Regs.get_set_ne _ _ _ _ (Ne.symm d3), Regs.get_set_ne _ _ _ _ (Ne.symm d4), hd,
    Regs.get_set_ne _ _ _ _ (Ne.symm s1), Regs.get_set_ne _ _ _ _ (Ne.symm s2),
    Regs.get_set_ne _ _ _ _ (Ne.symm s3), Regs.get_set_ne _ _ _ _ (Ne.symm s4),
    textLoaded_store t0, textLoaded_store t1, textLoaded_store t2, textLoaded_store t3]

end

end Ssz.X86_64.ssz_subtree_root
