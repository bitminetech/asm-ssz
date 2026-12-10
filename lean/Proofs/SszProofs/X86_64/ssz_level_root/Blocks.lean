import SszProofs.X86_64.ssz_level_root.Code
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps
import SszProofs.X86_64.ssz_child_level.Steps

/-! The straight blocks of `ssz_level_root` over any live state: final registers, memory,
RIP and flags, the exact data accesses, the RSP of every state, and `Straight`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine MerkleRec
open Crypto.ARM64.Imported (DataAccess)

theorem rip_add (x : Val) (a b : Nat) : x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem plain_of (blk : List Instr) (h : blk.all (fun i => !Crypto.X86_64.isReturn i && !isCall i) = true) :
    ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  intro i hi
  have := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this

theorem pre_plain : ∀ i ∈ preB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem len_plain : ∀ i ∈ lenB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem af_plain : ∀ i ∈ afB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem hash_plain : ∀ i ∈ hashB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

/-- The level depth the pre block reads (after its store of 0 at RSP). -/
def preD (s : Cpu) : Val := (s.mem.writeSize .q (s.regs.get .rsp + 0) 0).readSize .q (s.regs.get .rsi + 0x28)

/-- The memory after the pre block: the `Range` (0, depth) at RSP. -/
def preM (s : Cpu) : Mem := (s.mem.writeSize .q (s.regs.get .rsp + 0) 0).writeSize .q (s.regs.get .rsp + 8) (preD s)

/-- The registers after the pre block. -/
def preR (s : Cpu) : Regs :=
  (((((((((s.regs.set .rbx (s.regs.get .rdi)).set .r12 (s.regs.get .rsi)).set .r13 (s.regs.get .rdx)).set .r14
    (s.regs.get .rcx)).set .rax (preD s)).set .rdi (s.regs.get .rdi)).set .rsi (s.regs.get .rsi)).set .rdx
    (s.regs.get .rsp)).set .rcx (s.regs.get .rdx)).set .r8 (s.regs.get .rcx)

/-- The length word the length block reads. -/
def mixL (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .r12 + 0x38)

/-- The memory after the length block: the mix-in bytes at RSP + 16. -/
def mixM (s : Cpu) : Mem :=
  (((s.mem.writeSize .q (s.regs.get .rsp + 0x10) (mixL s)).writeSize .q (s.regs.get .rsp + 0x18) 0).writeSize .q
    (s.regs.get .rsp + 0x20) 0).writeSize .q (s.regs.get .rsp + 0x28) 0

def lenR (s : Cpu) : Regs := s.regs.set .rax (mixL s)

/-- The node address `level.a`, read by the active fields block. -/
def afA (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .r12 + 0x10)

def afR (s : Cpu) : Regs :=
  ((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (afA s)).set .rdx (s.regs.get .rsp + 0x10)

def hashR (s : Cpu) : Regs :=
  (((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .r14)).set .rdx (s.regs.get .rsp + 0x10)).set .rcx
    (s.regs.get .r14)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem pre_facts :
    (runBlock preB s).ms = none ∧ (runBlock preB s).rip = s.rip + BitVec.ofNat 64 45 ∧
    (runBlock preB s).regs = preR s ∧ (runBlock preB s).mem = preM s ∧ (runBlock preB s).flags = s.flags := by
  simp only [runBlock, preB, List.foldl, ld, movR, stR, stI]
  simp only [movLoad_step, movReg_step, movStore_step, stImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Regs.get_set_ne, preR, preM, preD]

theorem pre_access :
    accessList (observe s preB) = [⟨true, s.regs.get .rsp + 0, 8⟩, ⟨false, s.regs.get .rsi + 0x28, 8⟩,
      ⟨true, s.regs.get .rsp + 8, 8⟩] := by
  simp only [observe, preB, ld, movR, stR, stI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, stImm_step, live, accessOf_load,
    accessOf_movReg, accessOf_store, accessOf_stImm, Regs.get_set_ne]

theorem pre_rsp : ∀ x ∈ observe s preB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, preB, ld, movR, stR, stI]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, stImm_step, live, Regs.get_set_ne]

theorem pre_straight (link : Link) (text : TextLoaded link s.mem)
    (t0 : TextApart link (s.regs.get .rsp)) (t8 : TextApart link (s.regs.get .rsp + 8#64)) : Straight link preB s := by
  simp only [Straight, preB, ld, movR, stR, stI]
  simp [movLoad_step, movReg_step, movStore_step, stImm_step, live, text, Regs.get_set_ne,
    textLoaded_store t0, textLoaded_store t8]

theorem len_facts :
    (runBlock lenB s).ms = none ∧ (runBlock lenB s).rip = s.rip + BitVec.ofNat 64 37 ∧
    (runBlock lenB s).regs = lenR s ∧ (runBlock lenB s).mem = mixM s ∧ (runBlock lenB s).flags = s.flags := by
  simp only [runBlock, lenB, List.foldl, ld, movR, stR, stI, leaI]
  simp only [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Regs.get_set_ne, lenR, mixM, mixL]

theorem len_access :
    accessList (observe s lenB) = [⟨false, s.regs.get .r12 + 0x38, 8⟩, ⟨true, s.regs.get .rsp + 0x10, 8⟩,
      ⟨true, s.regs.get .rsp + 0x18, 8⟩, ⟨true, s.regs.get .rsp + 0x20, 8⟩, ⟨true, s.regs.get .rsp + 0x28, 8⟩] := by
  simp only [observe, lenB, ld, movR, stR, stI, leaI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live,
    accessOf_load, accessOf_movReg, accessOf_store, accessOf_stImm, accessOf_lea, Regs.get_set_ne]

theorem len_rsp : ∀ x ∈ observe s lenB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, lenB, ld, movR, stR, stI, leaI]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live,
    Regs.get_set_ne]

theorem len_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0x10 : Val), 0x18, 0x20, 0x28] → TextApart link (s.regs.get .rsp + d)) :
    Straight link lenB s := by
  have t1 : TextApart link (s.regs.get .rsp + 16#64) := ta 0x10 (by simp)
  have t2 : TextApart link (s.regs.get .rsp + 24#64) := ta 0x18 (by simp)
  have t3 : TextApart link (s.regs.get .rsp + 32#64) := ta 0x20 (by simp)
  have t4 : TextApart link (s.regs.get .rsp + 40#64) := ta 0x28 (by simp)
  simp only [Straight, lenB, ld, movR, stR, stI, leaI]
  simp [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live, text, Regs.get_set_ne,
    textLoaded_store t1, textLoaded_store t2, textLoaded_store t3, textLoaded_store t4]

theorem af_facts :
    (runBlock afB s).ms = none ∧ (runBlock afB s).rip = s.rip + BitVec.ofNat 64 13 ∧
    (runBlock afB s).regs = afR s ∧ (runBlock afB s).mem = s.mem ∧ (runBlock afB s).flags = s.flags := by
  simp only [runBlock, afB, List.foldl, ld, movR, stR, stI, leaI]
  simp only [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Regs.get_set_ne, afR, afA]

theorem af_access : accessList (observe s afB) = [⟨false, s.regs.get .r12 + 0x10, 8⟩] := by
  simp only [observe, afB, ld, movR, stR, stI, leaI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live,
    accessOf_load, accessOf_movReg, accessOf_store, accessOf_stImm, accessOf_lea, Regs.get_set_ne]

theorem af_rsp : ∀ x ∈ observe s afB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, afB, ld, movR, stR, stI, leaI]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live,
    Regs.get_set_ne]

theorem af_straight (link : Link) (text : TextLoaded link s.mem) : Straight link afB s := by
  simp only [Straight, afB, ld, movR, stR, stI, leaI]
  simp [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live, text, Regs.get_set_ne]

theorem hash_facts :
    (runBlock hashB s).ms = none ∧ (runBlock hashB s).rip = s.rip + BitVec.ofNat 64 14 ∧
    (runBlock hashB s).regs = hashR s ∧ (runBlock hashB s).mem = s.mem ∧ (runBlock hashB s).flags = s.flags := by
  simp only [runBlock, hashB, List.foldl, ld, movR, stR, stI, leaI]
  simp only [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Regs.get_set_ne, hashR]

theorem hash_access : accessList (observe s hashB) = [] := by
  simp only [observe, hashB, ld, movR, stR, stI, leaI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live,
    accessOf_load, accessOf_movReg, accessOf_store, accessOf_stImm, accessOf_lea, Regs.get_set_ne]

theorem hash_rsp : ∀ x ∈ observe s hashB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, hashB, ld, movR, stR, stI, leaI]
  simp (config := {decide := true}) [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live,
    Regs.get_set_ne]

theorem hash_straight (link : Link) (text : TextLoaded link s.mem) : Straight link hashB s := by
  simp only [Straight, hashB, ld, movR, stR, stI, leaI]
  simp [movLoad_step, movReg_step, movStore_step, stImm_step, lea_step, live, text, Regs.get_set_ne]

end

end Ssz.X86_64.ssz_level_root
