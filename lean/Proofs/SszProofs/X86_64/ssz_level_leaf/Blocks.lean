import SszProofs.X86_64.ssz_level_leaf.Copy
import SszProofs.X86_64.ssz_level_root.Blocks

/-! The straight blocks of `ssz_level_leaf` over any live state: final registers, memory,
RIP and the direction flag, the exact data accesses, and the RSP of every state. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (rip_add plain_of ld stR stI movR leaI)
open Crypto.ARM64.Imported (DataAccess)

theorem pre_plain : ∀ i ∈ preB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem pack_plain : ∀ i ∈ packB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem child_plain : ∀ i ∈ childB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem root_plain : ∀ i ∈ rootB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

/-- The registers after the pre block. -/
def preR (s : Cpu) : Regs :=
  ((((s.regs.set .rbx (s.regs.get .rdi)).set .r12 (s.regs.get .rsi)).set .r13 (s.regs.get .rdx)).set .r14
    (s.regs.get .rcx)).set .r15 (s.regs.get .r8)

/-- The memory after the four zero stores of the packed block. -/
def packZ (s : Cpu) : Mem :=
  (((s.mem.writeSize .q (s.regs.get .r15 + 0) 0).writeSize .q (s.regs.get .r15 + 8) 0).writeSize .q
    (s.regs.get .r15 + 0x10) 0).writeSize .q (s.regs.get .r15 + 0x18) 0

/-- The packed block's loads: the part start, the part length, the index (after the zero stores). -/
def packA (s : Cpu) : Val := (packZ s).readSize .q (s.regs.get .r12 + 0x10)
def packB' (s : Cpu) : Val := (packZ s).readSize .q (s.regs.get .r12 + 0x18)
def packI (s : Cpu) : Val := (packZ s).readSize .q (s.regs.get .r13 + 0)

/-- The byte count of the copy: `min 32 (B - 32 I)` as the `cmp`/`cmovb` pair computes it. -/
def packC (s : Cpu) : Val :=
  if (packB' s - (packI s <<< 5)).toNat < 32 then packB' s - (packI s <<< 5) else 32

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem pre_facts :
    (runBlock preB s).ms = none ∧ (runBlock preB s).rip = s.rip + BitVec.ofNat 64 15 ∧
    (runBlock preB s).regs = preR s ∧ (runBlock preB s).mem = s.mem ∧ (runBlock preB s).flags = s.flags := by
  simp only [runBlock, preB, List.foldl, movR]
  simp only [movReg_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Regs.get_set_ne, preR]

omit live in
theorem pre_access : accessList (observe s preB) = [] := by
  simp only [preB, observe, accessList, List.flatMap_cons, List.flatMap_nil, movR]
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem pack_facts :
    (runBlock packB s).ms = none ∧ (runBlock packB s).rip = s.rip + BitVec.ofNat 64 70 ∧
    (runBlock packB s).mem = packZ s ∧ (runBlock packB s).flags.df = s.flags.df ∧
    (runBlock packB s).regs.get .rsi = packA s + (packI s <<< 5) ∧
    (runBlock packB s).regs.get .rdi = s.regs.get .r15 ∧
    (runBlock packB s).regs.get .rcx = packC s ∧
    (∀ g, g ≠ .rsi → g ≠ .rdi → g ≠ .rcx → g ≠ .rax → g ≠ .rdx → (runBlock packB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, packB, List.foldl, ld, stI, movR, shlI, addRR, subRR, movC, cmpRR, cmovI]
  simp (config := {decide := true}) only [stImm_step, movLoad_step, live, ssz_get_generalized_index.shlI_step,
    addRR_step, subRR_step, ssz_get_generalized_index.movImmD_step, cmpRR_step, cmovb_step, movReg_step]
  have c32 : ((0x20 : Val) &&& Size.d.mask &&& Size.d.mask) = 32 := by decide
  refine ⟨trivial, by simp [rip_add], by simp [packZ], ?_, ?_, ?_, ?_, ?_⟩
  · simp [df_sub, df_add, df_shift]
  · simp (config := {decide := true}) [Regs.get_set_ne, packA, packI, packZ]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true]
    rw [ssz_value_level.sub_cf, c32]
    simp only [packC, packB', packI, packZ, BitVec.add_zero, decide_eq_true_eq]
    rfl
  · intro g n1 n2 n3 n4 n5
    simp (config := {decide := true}) [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
      Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)]
theorem pre_rsp : ∀ x ∈ observe s preB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, preB, movR]
  simp (config := {decide := true}) [movReg_step, live, Regs.get_set_ne]

theorem pre_straight (link : Link) (text : TextLoaded link s.mem) : Straight link preB s := by
  simp only [Straight, preB, movR]
  simp [movReg_step, live, text]

theorem pack_access :
    accessList (observe s packB) = [⟨true, s.regs.get .r15 + 0, 8⟩, ⟨true, s.regs.get .r15 + 8, 8⟩,
      ⟨true, s.regs.get .r15 + 0x10, 8⟩, ⟨true, s.regs.get .r15 + 0x18, 8⟩, ⟨false, s.regs.get .r12 + 0x10, 8⟩,
      ⟨false, s.regs.get .r12 + 0x18, 8⟩, ⟨false, s.regs.get .r13 + 0, 8⟩] := by
  simp only [observe, packB, ld, stI, movR, shlI, addRR, subRR, movC, cmpRR, cmovI, accessList, List.flatMap_cons,
    List.flatMap_nil]
  simp (config := {decide := true}) only [stImm_step, movLoad_step, live, ssz_get_generalized_index.shlI_step,
    addRR_step, subRR_step, ssz_get_generalized_index.movImmD_step, cmpRR_step, cmovb_step, movReg_step]
  simp (config := {decide := true}) [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    extraAccesses, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem pack_rsp : ∀ x ∈ observe s packB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, packB, ld, stI, movR, shlI, addRR, subRR, movC, cmpRR, cmovI]
  simp (config := {decide := true}) only [stImm_step, movLoad_step, live, ssz_get_generalized_index.shlI_step,
    addRR_step, subRR_step, ssz_get_generalized_index.movImmD_step, cmpRR_step, cmovb_step, movReg_step]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem pack_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10, 0x18] → TextApart link (s.regs.get .r15 + d)) :
    Straight link packB s := by
  have t0 : TextApart link (s.regs.get .r15) := by simpa using ta 0 (by simp)
  have t1 : TextApart link (s.regs.get .r15 + 8#64) := ta 8 (by simp)
  have t2 : TextApart link (s.regs.get .r15 + 16#64) := ta 0x10 (by simp)
  have t3 : TextApart link (s.regs.get .r15 + 24#64) := ta 0x18 (by simp)
  simp only [Straight, packB, ld, stI, movR, shlI, addRR, subRR, movC, cmpRR, cmovI]
  simp (config := {decide := true}) only [stImm_step, movLoad_step, live, ssz_get_generalized_index.shlI_step,
    addRR_step, subRR_step, ssz_get_generalized_index.movImmD_step, cmpRR_step, cmovb_step, movReg_step]
  simp [text, Regs.get_set_ne, textLoaded_store t0, textLoaded_store t1, textLoaded_store t2, textLoaded_store t3]

theorem child_facts :
    (runBlock childB s).ms = none ∧ (runBlock childB s).rip = s.rip + BitVec.ofNat 64 16 ∧
    (runBlock childB s).mem = s.mem ∧ (runBlock childB s).flags = s.flags ∧
    (runBlock childB s).regs.get .rbp = s.regs.get .r14 + 8 ∧
    (runBlock childB s).regs.get .rdi = s.regs.get .rbx ∧ (runBlock childB s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock childB s).regs.get .rdx = s.regs.get .r13 ∧ (runBlock childB s).regs.get .rcx = s.regs.get .r14 + 8 ∧
    (∀ g, g ≠ .rbp → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock childB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, childB, List.foldl, movR, leaI]
  simp only [movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1 n2 n3 n4 n5
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)]

omit live in
theorem child_access : accessList (observe s childB) = [] := by
  simp only [observe, childB, movR, leaI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [accessOf, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, extraAccesses]

theorem child_rsp : ∀ x ∈ observe s childB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, childB, movR, leaI]
  simp (config := {decide := true}) [movReg_step, lea_step, live, Regs.get_set_ne]

theorem child_straight (link : Link) (text : TextLoaded link s.mem) : Straight link childB s := by
  simp only [Straight, childB, movR, leaI]
  simp [movReg_step, lea_step, live, text]

/-- The child work size the root block stores: the work size less 0x68. -/
def rootW (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .r14 + 0) - 0x68

theorem root_facts :
    (runBlock rootB s).ms = none ∧ (runBlock rootB s).rip = s.rip + BitVec.ofNat 64 23 ∧
    (runBlock rootB s).mem = s.mem.writeSize .q (s.regs.get .rbp + 0x60 + 0) (rootW s) ∧
    (runBlock rootB s).flags.df = s.flags.df ∧
    (runBlock rootB s).regs.get .rdi = s.regs.get .rbx ∧ (runBlock rootB s).regs.get .rsi = s.regs.get .rbp ∧
    (runBlock rootB s).regs.get .rdx = s.regs.get .rbp + 0x60 ∧ (runBlock rootB s).regs.get .rcx = s.regs.get .r15 ∧
    (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock rootB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, rootB, List.foldl, movR, leaI, ld, stR, subI]
  simp only [movReg_step, lea_step, movLoad_step, movStore_step, subRI_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, by simp [df_sub], ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, rootW]
  intro g n1 n2 n3 n4 n5
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)]

theorem root_access :
    accessList (observe s rootB) = [⟨false, s.regs.get .r14 + 0, 8⟩, ⟨true, s.regs.get .rbp + 0x60 + 0, 8⟩] := by
  simp only [observe, rootB, movR, leaI, ld, stR, subI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movReg_step, lea_step, movLoad_step, movStore_step, subRI_step, live]
  simp (config := {decide := true}) [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    extraAccesses, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem root_rsp : ∀ x ∈ observe s rootB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, rootB, movR, leaI, ld, stR, subI]
  simp (config := {decide := true}) [movReg_step, lea_step, movLoad_step, movStore_step, subRI_step, live,
    Regs.get_set_ne]

theorem root_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : TextApart link (s.regs.get .rbp + 0x60 + 0)) : Straight link rootB s := by
  have ta' : TextApart link (s.regs.get .rbp + 96#64) := by simpa using ta
  simp only [Straight, rootB, movR, leaI, ld, stR, subI]
  simp only [movReg_step, lea_step, movLoad_step, movStore_step, subRI_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store ta']

end

end Ssz.X86_64.ssz_level_leaf
