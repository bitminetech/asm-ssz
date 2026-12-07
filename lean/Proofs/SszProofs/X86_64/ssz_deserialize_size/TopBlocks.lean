import SszProofs.X86_64.ssz_deserialize_size.Ctx

/-! The straight blocks of DE_TOP over any live state: `topT` (the first twelve instructions
of `topA`: offsets 0x8b to 0xbd) and `xor %r15d, %r15d`. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI rip_add plain_of)
open Ssz.X86_64.ssz_hash_tree_root (imulI addRM addRR cmpRM rootR)

/-- DE_TOP from the first load to the `test` of `ssz_size` (offsets 0x8b to 0xbd). -/
def topT : List Instr := topA.tail

theorem topT_plain : ∀ i ∈ topT, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [topT, topA, Crypto.X86_64.isReturn, isCall, ld, stR, addRR, testRR]

theorem leaIdx1_step (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.lea .q .rax {base := some .rsi, index := some .rdx}, 4⟩ s = {s with
      regs := s.regs.set .rax (s.regs.get .rsi + s.regs.get .rdx),
      rip := s.rip + BitVec.ofNat 64 4} := by
  simp [X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView,
    Op.lockIllegal, Scale.toVal]

/-- The words the first part of DE_TOP reads: `start` and `count`. -/
def topS (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .r13 + 8) + s.regs.get .r13
def topC (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .r13 + 0x10)

/-- The memory after `topT`: the `end` word of the `Ctx`, then the slot and cursor words. -/
def topM (s : Cpu) : Mem :=
  ((((s.mem.writeSize .q (s.regs.get .rbx + 0x18) (topS s + topC s)).writeSize .q (s.regs.get .rsp + 0x20)
    (topS s)).writeSize .q (s.regs.get .rsp + 0) (s.regs.get .r15)).writeSize .q (s.regs.get .rsp + 8)
    (s.regs.get .r15)).writeSize .q (s.regs.get .rsp + 0x18) (topC s)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem topT_facts :
    (runBlock topT s).ms = none ∧ (runBlock topT s).rip = s.rip + BitVec.ofNat 64 50 ∧
    (runBlock topT s).mem = topM s ∧ (runBlock topT s).flags.df = s.flags.df ∧
    Cc.e.eval (runBlock topT s).flags = decide ((runBlock topT s).regs.get .rax = 0) ∧
    (runBlock topT s).regs.get .rsi = topS s ∧ (runBlock topT s).regs.get .rdx = topC s ∧
    (runBlock topT s).regs.get .rcx = (topM s).readSize .q (s.regs.get .r12 + 0) ∧
    (runBlock topT s).regs.get .rax = (topM s).readSize .q (s.regs.get .r12 + 0x18) ∧
    (∀ g, g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → g ≠ .rax → (runBlock topT s).regs.get g = s.regs.get g) := by
  simp only [runBlock, topT, topA, List.tail, List.foldl, ld, stR, addRR, testRR]
  simp only [movLoad_step, movStore_step, leaIdx1_step, ssz_get_generalized_index.addRR_step,
    testRR_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro g n1 n2 n3 n4
       simp (config := {decide := true}) [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
         Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)])
    | (simp (config := {decide := true}) [Regs.get_set_ne, topM, topS, topC, Ssz.X86_64.df_logic, Ssz.X86_64.df_add,
         ssz_value_level.e_logic])

theorem topT_access :
    accessList (observe s topT) = [⟨false, s.regs.get .r13 + 8, 8⟩, ⟨false, s.regs.get .r13 + 0x10, 8⟩,
      ⟨true, s.regs.get .rbx + 0x18, 8⟩, ⟨true, s.regs.get .rsp + 0x20, 8⟩, ⟨true, s.regs.get .rsp + 0, 8⟩,
      ⟨true, s.regs.get .rsp + 8, 8⟩, ⟨true, s.regs.get .rsp + 0x18, 8⟩,
      ⟨false, s.regs.get .r12 + 0, 8⟩, ⟨false, s.regs.get .r12 + 0x18, 8⟩] := by
  simp only [observe, topT, topA, List.tail, ld, stR, addRR, testRR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, movStore_step, leaIdx1_step, ssz_get_generalized_index.addRR_step,
    testRR_step, live]
  simp (config := {decide := true}) [accessOf_load, accessOf_store, accessOf_lea, accessOf_binRegReg, Regs.get_set_ne,
    leaIdx1_step, movLoad_step, movStore_step, ssz_get_generalized_index.addRR_step, live]

theorem topT_rsp : ∀ x ∈ observe s topT, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, topT, topA, List.tail, ld, stR, addRR, testRR]
  simp only [movLoad_step, movStore_step, leaIdx1_step, ssz_get_generalized_index.addRR_step, testRR_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem topT_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ k : Nat, k ∈ [0x18] → TextApart link (s.regs.get .rbx + BitVec.ofNat 64 k))
    (tb : ∀ k : Nat, k ∈ [0x20, 0, 8, 0x18] → TextApart link (s.regs.get .rsp + BitVec.ofNat 64 k)) :
    Straight link topT s := by
  have c0 := ta 0x18 (by simp)
  have d0 := tb 0x20 (by simp); have d1 : TextApart link (s.regs.get .rsp) := by simpa using tb 0 (by simp)
  have d1' := d1; have d2 := tb 8 (by simp); have d3 := tb 0x18 (by simp)
  simp only [Straight, topT, topA, List.tail, ld, stR, addRR, testRR]
  simp only [movLoad_step, movStore_step, leaIdx1_step, ssz_get_generalized_index.addRR_step,
    testRR_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store c0, textLoaded_store d0,
    textLoaded_store d1, textLoaded_store d2, textLoaded_store d3, leaIdx1_step, movLoad_step, movStore_step,
    ssz_get_generalized_index.addRR_step, live]

end

end Ssz.X86_64.DeSer
