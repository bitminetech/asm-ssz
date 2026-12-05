import SszProofs.X86_64.ssz_serialize_size.Code
import SszProofs.X86_64.ssz_hash_tree_root.Blocks

/-! The straight blocks of the shared code over any live state: SETUP_CTX with any `lea`
displacement, the cursor store and the call arguments. The pre block and TOP_SLOT are the
blocks of `ssz_hash_tree_root` (`pre_facts`, `slot_facts`). -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)

theorem ctx_plain (d : Val) : ∀ i ∈ ctxB d, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [ctxB, Crypto.X86_64.isReturn, isCall, leaZ, ld, stR, stI, leaI, ssz_hash_tree_root.addRR]
theorem arg_plain : ∀ i ∈ argB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem leaZ_step (d : Val) :
    X86.step (leaZ d) s = {s with regs := s.regs.set .rax (s.rip + BitVec.ofNat 64 7 + d), rip := s.rip + BitVec.ofNat 64 7} := by
  simp [leaZ, X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal]

end

/-- SETUP_CTX: the `nodes` word, the memory after its store, the `fields` word. -/
def ctxN (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdi + 8) + s.regs.get .rdi
def ctxM1 (s : Cpu) : Mem := s.mem.writeSize .q (s.regs.get .rbp + 0x60 + 0) (ctxN s)
def ctxF (s : Cpu) : Val := (ctxM1 s).readSize .q (s.regs.get .rdi + 0x18) + s.regs.get .rdi

/-- The stores of SETUP_CTX, with the Ctx at `rbp + 0x60` and the `sha` ByteList at `rbp + 8`. -/
def ctxM (d : Val) (s : Cpu) : Mem :=
  ((((((((ctxM1 s).writeSize .q (s.regs.get .rbp + 0x60 + 8) (ctxF s)).writeSize .q (s.regs.get .rbp + 0x60 + 0x10) 0).writeSize .q
    (s.regs.get .rbp + 0x60 + 0x18) 0).writeSize .q (s.regs.get .rbp + 0x60 + 0x20) (s.regs.get .rbp + 8)).writeSize .q
    (s.regs.get .rbp + 8 + 0) 0x58).writeSize .q (s.regs.get .rbp + 8 + 8) 0x18).writeSize .q
    (s.regs.get .rbp + 8 + 0x10) 0x40).writeSize .q (s.regs.get .rbp + 0x60 + 0x28) (s.rip + BitVec.ofNat 64 0x48 + BitVec.ofNat 64 7 + d)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem ctx_facts (d : Val) :
    (runBlock (ctxB d) s).ms = none ∧ (runBlock (ctxB d) s).rip = s.rip + BitVec.ofNat 64 83 ∧
    (runBlock (ctxB d) s).mem = ctxM d s ∧ (runBlock (ctxB d) s).flags.df = s.flags.df ∧
    (runBlock (ctxB d) s).regs.get .rbx = s.regs.get .rbp + 0x60 ∧
    (runBlock (ctxB d) s).regs.get .rsp = s.regs.get .rsp ∧ (runBlock (ctxB d) s).regs.get .rbp = s.regs.get .rbp ∧
    (runBlock (ctxB d) s).regs.get .r12 = s.regs.get .r12 ∧ (runBlock (ctxB d) s).regs.get .r14 = s.regs.get .r14 ∧
    (runBlock (ctxB d) s).regs.get .r15 = s.regs.get .r15 := by
  simp only [runBlock, ctxB, List.foldl, ld, movR, leaI, stR, stI, ssz_hash_tree_root.addRR]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, by simp [df_add], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne, ctxM, ctxM1, ctxN, ctxF, rip_add]

theorem ctx_access (d : Val) :
    accessList (observe s (ctxB d)) = [⟨false, s.regs.get .rdi + 8, 8⟩, ⟨true, s.regs.get .rbp + 0x60 + 0, 8⟩,
      ⟨false, s.regs.get .rdi + 0x18, 8⟩, ⟨true, s.regs.get .rbp + 0x60 + 8, 8⟩,
      ⟨true, s.regs.get .rbp + 0x60 + 0x10, 8⟩, ⟨true, s.regs.get .rbp + 0x60 + 0x18, 8⟩,
      ⟨true, s.regs.get .rbp + 0x60 + 0x20, 8⟩, ⟨true, s.regs.get .rbp + 8 + 0, 8⟩,
      ⟨true, s.regs.get .rbp + 8 + 8, 8⟩, ⟨true, s.regs.get .rbp + 8 + 0x10, 8⟩,
      ⟨true, s.regs.get .rbp + 0x60 + 0x28, 8⟩] := by
  simp only [observe, ctxB, ld, movR, leaI, stR, stI, ssz_hash_tree_root.addRR, accessList, List.flatMap_cons,
    List.flatMap_nil]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  simp (config := {decide := true}) [accessOf_load, accessOf_store, accessOf_stImm, accessOf_lea, accessOf_binRegReg,
    Regs.get_set_ne, leaZ]

theorem ctx_rsp (d : Val) : ∀ x ∈ observe s (ctxB d), x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, ctxB, ld, movR, leaI, stR, stI, ssz_hash_tree_root.addRR]
  simp (config := {decide := true}) [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live, Regs.get_set_ne]

theorem ctx_straight (d : Val) (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ k : Nat, k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136] → TextApart link (s.regs.get .rbp + BitVec.ofNat 64 k)) :
    Straight link (ctxB d) s := by
  have c0 := ta 96 (by simp); have c1 := ta 104 (by simp); have c2 := ta 112 (by simp)
  have c3 := ta 120 (by simp); have c4 := ta 128 (by simp); have c5 := ta 136 (by simp)
  have s0 := ta 8 (by simp); have s1 := ta 16 (by simp); have s2 := ta 24 (by simp)
  simp only [Straight, ctxB, ld, movR, leaI, stR, stI, ssz_hash_tree_root.addRR]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, BitVec.add_assoc, textLoaded_store c0, textLoaded_store c1,
    textLoaded_store c2, textLoaded_store c3, textLoaded_store c4, textLoaded_store c5, textLoaded_store s0,
    textLoaded_store s1, textLoaded_store s2, leaZ]

theorem arg_facts :
    (runBlock argB s).ms = none ∧ (runBlock argB s).rip = s.rip + BitVec.ofNat 64 14 ∧
    (runBlock argB s).mem = s.mem ∧ (runBlock argB s).flags = s.flags ∧
    (runBlock argB s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock argB s).regs.get .rsi = s.regs.get .r12 ∧ (runBlock argB s).regs.get .rdx = s.regs.get .rsp ∧
    (runBlock argB s).regs.get .rcx = s.regs.get .rsp + 0x20 ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock argB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, argB, List.foldl, movR, leaI]
  simp only [movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n2 n3 n4 n5
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n2),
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

end

end Ssz.X86_64.SerTop
