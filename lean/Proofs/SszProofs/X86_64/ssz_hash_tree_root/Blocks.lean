import SszProofs.X86_64.ssz_hash_tree_root.Steps
import SszProofs.X86_64.ssz_level_root.Blocks
import SszProofs.X86_64.ssz_subtree_root.Loop1

/-! The straight blocks of `ssz_hash_tree_root` over any live state: final registers, memory,
RIP and flags, the exact data accesses, the RSP of every state, and `Straight`. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI rip_add plain_of cmpMId_step)
open Crypto.ARM64.Imported (DataAccess)

theorem pre_plain : ∀ i ∈ preB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem ctx_plain : ∀ i ∈ ctxB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem slot_plain : ∀ i ∈ slotB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem arg_plain : ∀ i ∈ argB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem work_plain : ∀ i ∈ workB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

/-- ROOT_NODE: the root `TypeNode` address from the descriptor at RDI. -/
def rootR (s : Cpu) : Val :=
  s.mem.readSize .q (s.regs.get .rdi + 0x28) * 0x48 + s.mem.readSize .q (s.regs.get .rdi + 8) + s.regs.get .rdi

/-- SETUP_CTX: the `nodes` word, the memory after its store, the `fields` word. -/
def ctxN (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdi + 8) + s.regs.get .rdi
def ctxM1 (s : Cpu) : Mem := s.mem.writeSize .q (s.regs.get .rbp + 0x60 + 0) (ctxN s)
def ctxF (s : Cpu) : Val := (ctxM1 s).readSize .q (s.regs.get .rdi + 0x18) + s.regs.get .rdi

/-- The stores of SETUP_CTX, with the Ctx at `rbp + 0x60` and the `sha` ByteList at `rbp + 8`. -/
def ctxM (s : Cpu) : Mem :=
  ((((((((ctxM1 s).writeSize .q (s.regs.get .rbp + 0x60 + 8) (ctxF s)).writeSize .q (s.regs.get .rbp + 0x60 + 0x10) 0).writeSize .q
    (s.regs.get .rbp + 0x60 + 0x18) 0).writeSize .q (s.regs.get .rbp + 0x60 + 0x20) (s.regs.get .rbp + 8)).writeSize .q
    (s.regs.get .rbp + 8 + 0) 0x58).writeSize .q (s.regs.get .rbp + 8 + 8) 0x18).writeSize .q
    (s.regs.get .rbp + 8 + 0x10) 0x40).writeSize .q (s.regs.get .rbp + 0x60 + 0x28) (s.rip + BitVec.ofNat 64 0x48 + BitVec.ofNat 64 7 + 0x764)

/-- TOP_SLOT: the memory after the `p` and `b` stores, the form it then stores. -/
def slotM0 (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.get .rsp + 0) (s.regs.get .r14)).writeSize .q (s.regs.get .rsp + 8) (s.regs.get .r14)
def formV (s : Cpu) : Val := if (slotM0 s).readSize .q (s.regs.get .r12 + 0x18) = 0 then 2 else 0

def slotM (s : Cpu) : Mem := (slotM0 s).writeSize .q (s.regs.get .rsp + 0x10) (formV s)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem pre_facts :
    (runBlock preB s).ms = none ∧ (runBlock preB s).rip = s.rip + BitVec.ofNat 64 33 ∧
    (runBlock preB s).mem = s.mem ∧
    (runBlock preB s).regs.get .r14 = s.regs.get .rsi ∧ (runBlock preB s).regs.get .r15 = s.regs.get .rcx ∧
    (runBlock preB s).regs.get .rbp = s.regs.get .rdx ∧ (runBlock preB s).regs.get .r12 = rootR s ∧
    (runBlock preB s).regs.get .rax = s.mem.readSize .q (s.regs.get .rdx + 0) ∧
    (runBlock preB s).regs.get .rsp = s.regs.get .rsp ∧ (runBlock preB s).regs.get .rdi = s.regs.get .rdi ∧
    (runBlock preB s).regs.get .rbx = s.regs.get .rbx ∧ (runBlock preB s).regs.get .r13 = s.regs.get .r13 ∧
    (runBlock preB s).flags.cf = decide ((s.mem.readSize .q (s.regs.get .rdx + 0)).toNat <
      (s.mem.readSize .q (rootR s + 0x40)).toNat) ∧ (runBlock preB s).flags.df = s.flags.df := by
  simp only [runBlock, preB, List.foldl, ld, movR, imulI, addRM, addRR, cmpRM]
  simp only [movLoad_step, movReg_step, imul3_step, addRMd_step,
    ssz_get_generalized_index.addRR_step, ssz_encode_value.cmpRM_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, rootR, ssz_value_level.sub_cf, df_sub,
    df_add, df_mul]

theorem pre_access :
    accessList (observe s preB) = [⟨false, s.regs.get .rdi + 0x28, 8⟩, ⟨false, s.regs.get .rdi + 8, 8⟩,
      ⟨false, s.regs.get .rdx + 0, 8⟩, ⟨false, rootR s + 0x40, 8⟩] := by
  simp only [observe, preB, ld, movR, imulI, addRM, addRR, cmpRM, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movReg_step, imul3_step,
    addRMd_step, ssz_get_generalized_index.addRR_step, live, accessOf_load, accessOf_movReg,
    accessOf_imulr, accessOf_addRMd, accessOf_binRegReg,
    ssz_subtree_root.accessOf_cmpRM, Regs.get_set_ne, rootR]

theorem pre_rsp : ∀ x ∈ observe s preB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, preB, ld, movR, imulI, addRM, addRR, cmpRM]
  simp (config := {decide := true}) [movLoad_step, movReg_step, imul3_step,
    addRMd_step, ssz_get_generalized_index.addRR_step, live, Regs.get_set_ne]

theorem pre_straight (link : Link) (text : TextLoaded link s.mem) : Straight link preB s := by
  simp only [Straight, preB, ld, movR, imulI, addRM, addRR, cmpRM]
  simp [movLoad_step, movReg_step, imul3_step, addRMd_step,
    ssz_get_generalized_index.addRR_step, ssz_encode_value.cmpRM_step, live, text]

theorem ctx_facts :
    (runBlock ctxB s).ms = none ∧ (runBlock ctxB s).rip = s.rip + BitVec.ofNat 64 83 ∧
    (runBlock ctxB s).mem = ctxM s ∧ (runBlock ctxB s).flags.df = s.flags.df ∧
    (runBlock ctxB s).regs.get .rbx = s.regs.get .rbp + 0x60 ∧
    (runBlock ctxB s).regs.get .rsp = s.regs.get .rsp ∧ (runBlock ctxB s).regs.get .rbp = s.regs.get .rbp ∧
    (runBlock ctxB s).regs.get .r12 = s.regs.get .r12 ∧ (runBlock ctxB s).regs.get .r14 = s.regs.get .r14 ∧
    (runBlock ctxB s).regs.get .r15 = s.regs.get .r15 := by
  simp only [runBlock, ctxB, List.foldl, ld, movR, leaI, stR, stI, addRR]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, by simp [df_add], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne, ctxM, ctxM1, ctxN, ctxF, rip_add]

theorem ctx_access :
    accessList (observe s ctxB) = [⟨false, s.regs.get .rdi + 8, 8⟩, ⟨true, s.regs.get .rbp + 0x60 + 0, 8⟩,
      ⟨false, s.regs.get .rdi + 0x18, 8⟩, ⟨true, s.regs.get .rbp + 0x60 + 8, 8⟩,
      ⟨true, s.regs.get .rbp + 0x60 + 0x10, 8⟩, ⟨true, s.regs.get .rbp + 0x60 + 0x18, 8⟩,
      ⟨true, s.regs.get .rbp + 0x60 + 0x20, 8⟩, ⟨true, s.regs.get .rbp + 8 + 0, 8⟩,
      ⟨true, s.regs.get .rbp + 8 + 8, 8⟩, ⟨true, s.regs.get .rbp + 8 + 0x10, 8⟩,
      ⟨true, s.regs.get .rbp + 0x60 + 0x28, 8⟩] := by
  simp only [observe, ctxB, ld, movR, leaI, stR, stI, addRR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  simp (config := {decide := true}) [accessOf_load, accessOf_store, accessOf_stImm, accessOf_lea, accessOf_binRegReg,
    Regs.get_set_ne, leaZ]

theorem ctx_rsp : ∀ x ∈ observe s ctxB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, ctxB, ld, movR, leaI, stR, stI, addRR]
  simp (config := {decide := true}) [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live, Regs.get_set_ne]

theorem ctx_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ k : Nat, k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136] → TextApart link (s.regs.get .rbp + BitVec.ofNat 64 k)) :
    Straight link ctxB s := by
  have c0 := ta 96 (by simp); have c1 := ta 104 (by simp); have c2 := ta 112 (by simp)
  have c3 := ta 120 (by simp); have c4 := ta 128 (by simp); have c5 := ta 136 (by simp)
  have s0 := ta 8 (by simp); have s1 := ta 16 (by simp); have s2 := ta 24 (by simp)
  simp only [Straight, ctxB, ld, movR, leaI, stR, stI, addRR]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, BitVec.add_assoc, textLoaded_store c0, textLoaded_store c1,
    textLoaded_store c2, textLoaded_store c3, textLoaded_store c4, textLoaded_store c5, textLoaded_store s0,
    textLoaded_store s1, textLoaded_store s2]

omit live in
theorem form_value (c : Prop) [Decidable c] :
    ((if c then 1#64 else 0#64) &&& Size.b.mask &&& Size.d.mask) <<< 1 &&& Size.d.mask &&& Size.d.mask =
      if c then 2#64 else 0#64 := by
  split <;> decide

omit live in
theorem accessOf_shlD : accessOf shlD s = [] := by
  simp [shlD, accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem slot_facts :
    (runBlock slotB s).ms = none ∧ (runBlock slotB s).rip = s.rip + BitVec.ofNat 64 27 ∧
    (runBlock slotB s).mem = slotM s ∧ (runBlock slotB s).flags.df = s.flags.df ∧
    (∀ g, g ≠ .rax → (runBlock slotB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, slotB, List.foldl, stR, zeroD, seteI]
  simp only [movStore_step, zeroD_step, cmpMId_step, live]
  simp only [sete_step, shlD_step, movStore_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, by simp [df_sub, df_logic, df_shift], ?_⟩
  · simp only [slotM, formV, slotM0]
    simp (config := {decide := true}) [Regs.get_set_ne, ssz_value_level.sub_zf]
    try rw [form_value]
  · intro g hg
    simp (config := {decide := true}) [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]

theorem slot_access :
    accessList (observe s slotB) = [⟨true, s.regs.get .rsp + 0, 8⟩, ⟨true, s.regs.get .rsp + 8, 8⟩,
      ⟨false, s.regs.get .r12 + 0x18, 8⟩, ⟨true, s.regs.get .rsp + 0x10, 8⟩] := by
  simp only [observe, slotB, stR, zeroD, seteI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movStore_step, zeroD_step, cmpMId_step, sete_step, shlD_step, live]
  simp (config := {decide := true}) [accessOf_store, accessOf_binRegReg, ssz_level_root.accessOf_cmpMId, Ea.offset, Ea.addr,
    accessOf_sete, Regs.get_set_ne]
  rw [accessOf_shlD]

theorem slot_rsp : ∀ x ∈ observe s slotB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, slotB, stR, zeroD, seteI]
  simp (config := {decide := true}) [movStore_step, zeroD_step, cmpMId_step, sete_step, shlD_step, live,
    Regs.get_set_ne]

theorem slot_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ k : Nat, k ∈ [0, 8, 16] → TextApart link (s.regs.get .rsp + BitVec.ofNat 64 k)) :
    Straight link slotB s := by
  have c0 := ta 0 (by simp); have c1 := ta 8 (by simp); have c2 := ta 16 (by simp)
  simp at c0
  simp only [Straight, slotB, stR, zeroD, seteI]
  simp only [movStore_step, zeroD_step, cmpMId_step, sete_step, shlD_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, BitVec.add_assoc, textLoaded_store c0,
    textLoaded_store c1, textLoaded_store c2]

theorem arg_facts :
    (runBlock argB s).ms = none ∧ (runBlock argB s).rip = s.rip + BitVec.ofNat 64 19 ∧
    (runBlock argB s).mem = s.mem ∧ (runBlock argB s).flags = s.flags ∧
    (runBlock argB s).regs.get .r13 = s.regs.get .rbp + 0xa0 ∧ (runBlock argB s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock argB s).regs.get .rsi = s.regs.get .r12 ∧ (runBlock argB s).regs.get .rdx = s.regs.get .rsp ∧
    (runBlock argB s).regs.get .rcx = s.regs.get .rbp + 0xa0 ∧
    (∀ g, g ≠ .r13 → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock argB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, argB, List.foldl, movR, leaI]
  simp only [movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1 n2 n3 n4 n5
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)]

omit live in
theorem arg_access : accessList (observe s argB) = [] := by
  simp only [observe, argB, movR, leaI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses]

theorem arg_rsp : ∀ x ∈ observe s argB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, argB, movR, leaI]
  simp (config := {decide := true}) [movReg_step, lea_step, live, Regs.get_set_ne]

theorem arg_straight (link : Link) (text : TextLoaded link s.mem) : Straight link argB s := by
  simp only [Straight, argB, movR, leaI]
  simp [movReg_step, lea_step, live, text]

/-- The work size word step 6 stores: the scratch size less 256. -/
def workW (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rbp + 0) - 0x100

theorem work_facts :
    (runBlock workB s).ms = none ∧ (runBlock workB s).rip = s.rip + BitVec.ofNat 64 29 ∧
    (runBlock workB s).mem = s.mem.writeSize .q (s.regs.get .rbp + 0x100 + 0) (workW s) ∧
    (runBlock workB s).flags.df = s.flags.df ∧
    (runBlock workB s).regs.get .rdi = s.regs.get .rbx ∧ (runBlock workB s).regs.get .rsi = s.regs.get .r13 ∧
    (runBlock workB s).regs.get .rdx = s.regs.get .rbp + 0x100 ∧ (runBlock workB s).regs.get .rcx = s.regs.get .r15 ∧
    (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock workB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, workB, List.foldl, movR, leaI, ld, stR, subI]
  simp only [movReg_step, lea_step, movLoad_step, movStore_step, ssz_get_generalized_index.subRI_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, by simp [df_sub], ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, workW]
  intro g n1 n2 n3 n4 n5
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)]

theorem work_access :
    accessList (observe s workB) = [⟨false, s.regs.get .rbp + 0, 8⟩, ⟨true, s.regs.get .rbp + 0x100 + 0, 8⟩] := by
  simp only [observe, workB, movR, leaI, ld, stR, subI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movReg_step, lea_step, movLoad_step, movStore_step, ssz_get_generalized_index.subRI_step, live]
  simp (config := {decide := true}) [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    extraAccesses, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem work_rsp : ∀ x ∈ observe s workB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, workB, movR, leaI, ld, stR, subI]
  simp (config := {decide := true}) [movReg_step, lea_step, movLoad_step, movStore_step,
    ssz_get_generalized_index.subRI_step, live, Regs.get_set_ne]

theorem work_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : TextApart link (s.regs.get .rbp + BitVec.ofNat 64 0x100)) : Straight link workB s := by
  simp only [Straight, workB, movR, leaI, ld, stR, subI]
  simp only [movReg_step, lea_step, movLoad_step, movStore_step, ssz_get_generalized_index.subRI_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store ta]

end

end Ssz.X86_64.ssz_hash_tree_root
