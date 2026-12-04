import SszProofs.X86_64.ssz_build_proof.Blocks0
import SszProofs.X86_64.ssz_hash_tree_root.Steps

/-! The SETUP_CTX block of `ssz_build_proof` (offsets 88 to 184: SETUP_CTX over RCX, `bsr`, the
pass word) over any live state. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)

theorem ctxB_plain : ∀ i ∈ ctxB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

/-- The RIP-relative `lea` at 160. -/
def leaZ : Instr := ⟨.lea .q .rax {disp := 0x1709, ripRel := true}, 7⟩

theorem leaZ_step (s : Cpu) (live : s.ms = none) :
    X86.step leaZ s = {s with regs := s.regs.set .rax (s.rip + BitVec.ofNat 64 7 + 0x1709), rip := s.rip + BitVec.ofNat 64 7} := by
  simp [leaZ, X86.step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal]

/-- SETUP_CTX: the `nodes` word, the memory after its store, the `fields` word. -/
def ctxN (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdi + 8) + s.regs.get .rdi
def ctxM1 (s : Cpu) : Mem := s.mem.writeSize .q (s.regs.get .rcx + 0x60 + 0) (ctxN s)
def ctxF (s : Cpu) : Val := (ctxM1 s).readSize .q (s.regs.get .rdi + 0x18) + s.regs.get .rdi

/-- The stores of SETUP_CTX (the Ctx at `rcx + 0x60`, the `sha` ByteList at `rcx + 8`) and of
the pass word at `rsp + 0x38`. -/
def ctxM (s : Cpu) : Mem :=
  (((((((((ctxM1 s).writeSize .q (s.regs.get .rcx + 0x60 + 8) (ctxF s)).writeSize .q (s.regs.get .rcx + 0x60 + 0x10) 0).writeSize .q
    (s.regs.get .rcx + 0x60 + 0x18) 0).writeSize .q (s.regs.get .rcx + 0x60 + 0x20) (s.regs.get .rcx + 8)).writeSize .q
    (s.regs.get .rcx + 8 + 0) 0x58).writeSize .q (s.regs.get .rcx + 8 + 8) 0x18).writeSize .q
    (s.regs.get .rcx + 8 + 0x10) 0x40).writeSize .q (s.regs.get .rcx + 0x60 + 0x28)
    (s.rip + BitVec.ofNat 64 72 + BitVec.ofNat 64 7 + 0x1709)).writeSize .q (s.regs.get .rsp + 0x38) 0

theorem ctxB_eq : ctxB = [⟨.lea .q .rbx {base := some .rcx, disp := 0x60}, 4⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0x8}), 4⟩,
  ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x0}) (.reg .rax), 3⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0x18}), 4⟩,
  ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x8}) (.reg .rax), 4⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x10}) (.imm 0x0), 8⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x18}) (.imm 0x0), 8⟩,
  ⟨.lea .q .rax {base := some .rcx, disp := 0x8}, 4⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x20}) (.reg .rax), 4⟩,
  ⟨.mov .q (.mem {base := some .rax, disp := 0x0}) (.imm 0x58), 7⟩,
  ⟨.mov .q (.mem {base := some .rax, disp := 0x8}) (.imm 0x18), 8⟩,
  ⟨.mov .q (.mem {base := some .rax, disp := 0x10}) (.imm 0x40), 8⟩,
  leaZ,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x28}) (.reg .rax), 4⟩,
  ⟨.bitcnt .bsr .q .rbp (.reg .r15), 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 9⟩] := rfl

section
variable (s : Cpu) (live : s.ms = none) (nz : s.regs.get .r15 ≠ 0)
include live nz

theorem ctxB_facts :
    (runBlock ctxB s).ms = none ∧ (runBlock ctxB s).rip = s.rip + BitVec.ofNat 64 96 ∧
    (runBlock ctxB s).mem = ctxM s ∧ (runBlock ctxB s).flags.df = s.flags.df ∧
    (runBlock ctxB s).regs.get .rbx = s.regs.get .rcx + 0x60 ∧
    (runBlock ctxB s).regs.get .rbp = BitVec.ofNat 64 (Value.bitScanReverse .q (s.regs.get .r15)) ∧
    (runBlock ctxB s).regs.get .rsp = s.regs.get .rsp ∧ (runBlock ctxB s).regs.get .r15 = s.regs.get .r15 ∧
    (runBlock ctxB s).regs.get .r12 = s.regs.get .r12 ∧ (runBlock ctxB s).regs.get .rcx = s.regs.get .rcx ∧
    (runBlock ctxB s).regs.get .rdi = s.regs.get .rdi := by
  rw [ctxB_eq]
  simp only [runBlock, List.foldl]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  rw [bsr_step _ (by simp) _ _ _ (by simpa [Regs.get_set_ne] using nz)]
  rw [stImm_step _ (by simp)]
  refine ⟨by simp [live], by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne, ctxM, ctxM1, ctxN, ctxF, rip_add,
    df_add, Flags.bitScan]

theorem ctxB_access :
    accessList (observe s ctxB) = [⟨false, s.regs.get .rdi + 8, 8⟩, ⟨true, s.regs.get .rcx + 0x60 + 0, 8⟩,
      ⟨false, s.regs.get .rdi + 0x18, 8⟩, ⟨true, s.regs.get .rcx + 0x60 + 8, 8⟩,
      ⟨true, s.regs.get .rcx + 0x60 + 0x10, 8⟩, ⟨true, s.regs.get .rcx + 0x60 + 0x18, 8⟩,
      ⟨true, s.regs.get .rcx + 0x60 + 0x20, 8⟩, ⟨true, s.regs.get .rcx + 8 + 0, 8⟩,
      ⟨true, s.regs.get .rcx + 8 + 8, 8⟩, ⟨true, s.regs.get .rcx + 8 + 0x10, 8⟩,
      ⟨true, s.regs.get .rcx + 0x60 + 0x28, 8⟩, ⟨true, s.regs.get .rsp + 0x38, 8⟩] := by
  rw [ctxB_eq]
  simp only [observe, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  rw [bsr_step _ (by simp) _ _ _ (by simpa [Regs.get_set_ne] using nz)]
  simp (config := {decide := true}) [accessOf_load, accessOf_store, accessOf_stImm, accessOf_lea, accessOf_binRegReg,
    accessOf_bsr, Regs.get_set_ne, leaZ]

theorem ctxB_rsp : ∀ x ∈ observe s ctxB, x.1.regs.get .rsp = s.regs.get .rsp := by
  rw [ctxB_eq]
  simp only [observe]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  rw [bsr_step _ (by simp) _ _ _ (by simpa [Regs.get_set_ne] using nz)]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem ctxB_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ k : Nat, k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136] → TextApart link (s.regs.get .rcx + BitVec.ofNat 64 k))
    (tp : TextApart link (s.regs.get .rsp + 0x38)) :
    Straight link ctxB s := by
  have c0 := ta 96 (by simp); have c1 := ta 104 (by simp); have c2 := ta 112 (by simp)
  have c3 := ta 120 (by simp); have c4 := ta 128 (by simp); have c5 := ta 136 (by simp)
  have s0 := ta 8 (by simp); have s1 := ta 16 (by simp); have s2 := ta 24 (by simp)
  rw [ctxB_eq]
  simp only [Straight]
  simp only [movLoad_step, movReg_step, lea_step, movStore_step, stImm_step, leaZ_step,
    ssz_get_generalized_index.addRR_step, live]
  rw [bsr_step _ (by simp) _ _ _ (by simpa [Regs.get_set_ne] using nz)]
  simp (config := {decide := true}) [text, Regs.get_set_ne, BitVec.add_assoc, textLoaded_store c0, textLoaded_store c1,
    textLoaded_store c2, textLoaded_store c3, textLoaded_store c4, textLoaded_store c5, textLoaded_store s0,
    textLoaded_store s1, textLoaded_store s2, leaZ_step, bsr_step, stImm_step]

end

end Ssz.X86_64.ssz_build_proof
