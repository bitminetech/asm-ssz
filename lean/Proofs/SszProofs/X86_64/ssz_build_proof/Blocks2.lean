import SszProofs.X86_64.ssz_build_proof.Blocks1

/-! Label 30 of `ssz_build_proof` over any live state: `slotB` (offsets 184 to 241: TOP_SLOT
from the value slot, the arguments of `ssz_value_level`) and `workB` (246 to 275: the work
and its size word, `used` := 0). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)

theorem slotB_plain : ∀ i ∈ slotB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)
theorem workB_plain : ∀ i ∈ workB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

/-- The value word, the memory after the `p` and `b` stores, the root address, the form. -/
def valV (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp + 0x60)
def slotM0 (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.get .rsp + 0) (valV s)).writeSize .q (s.regs.get .rsp + 8) (valV s)
def rootV (s : Cpu) : Val := (slotM0 s).readSize .q (s.regs.get .rsp + 0x78)
def formV (s : Cpu) : Val := if (slotM0 s).readSize .q (rootV s + 0x18) = 0 then 2 else 0
def slotM (s : Cpu) : Mem := (slotM0 s).writeSize .q (s.regs.get .rsp + 0x10) (formV s)
def scrV (s : Cpu) : Val := (slotM s).readSize .q (s.regs.get .rsp + 0x70)

theorem slotB_eq : slotB = [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x60}), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x0}) (.reg .rax), 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x8}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 0x78}), 5⟩,
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
  ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 0x18}) (.imm 0x0), 5⟩,
  ⟨.setcc .e (.reg .rax), 3⟩,
  ssz_hash_tree_root.shlD,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x10}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x70}), 5⟩,
  ⟨.lea .q .r12 {base := some .rax, disp := 0xa0}, 7⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩,
  ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩] := rfl

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem cmpMem_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get b + d)) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

omit live in
theorem accessOf_cmpMem (b : GPR) (d imm : Val) (len : Nat) :
    accessOf ⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

omit live in
theorem accessOf_shl1 : accessOf ⟨.shift .shl .d (.reg .rax) (.imm8 0x1), 2⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses, Crypto.X86_64.operandAccess]

theorem slotB_facts :
    (runBlock slotB s).ms = none ∧ (runBlock slotB s).rip = s.rip + BitVec.ofNat 64 57 ∧
    (runBlock slotB s).mem = slotM s ∧ (runBlock slotB s).flags.df = s.flags.df ∧
    (runBlock slotB s).regs.get .r12 = scrV s + 0xa0 ∧ (runBlock slotB s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock slotB s).regs.get .rsi = rootV s ∧ (runBlock slotB s).regs.get .rdx = s.regs.get .rsp ∧
    (runBlock slotB s).regs.get .rcx = scrV s + 0xa0 ∧
    (runBlock slotB s).regs.get .rsp = s.regs.get .rsp ∧ (runBlock slotB s).regs.get .rbx = s.regs.get .rbx ∧
    (runBlock slotB s).regs.get .rbp = s.regs.get .rbp ∧ (runBlock slotB s).regs.get .r15 = s.regs.get .r15 := by
  rw [slotB_eq]; simp only [runBlock, List.foldl]
  simp only [movLoad_step, movStore_step, zeroD_step, cmpMem_step, live]
  simp only [sete_step, ssz_hash_tree_root.shlD_step, movStore_step, movLoad_step, lea_step, movReg_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, by simp [df_sub, df_logic, df_shift], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne, slotM, formV, slotM0, valV, rootV, scrV,
    ssz_value_level.sub_zf]
  all_goals try rw [ssz_hash_tree_root.form_value]

theorem slotB_access :
    accessList (observe s slotB) = [⟨false, s.regs.get .rsp + 0x60, 8⟩, ⟨true, s.regs.get .rsp + 0, 8⟩,
      ⟨true, s.regs.get .rsp + 8, 8⟩, ⟨false, s.regs.get .rsp + 0x78, 8⟩, ⟨false, rootV s + 0x18, 8⟩,
      ⟨true, s.regs.get .rsp + 0x10, 8⟩, ⟨false, s.regs.get .rsp + 0x70, 8⟩] := by
  rw [slotB_eq]; simp only [observe, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, movStore_step, zeroD_step, cmpMem_step, sete_step, ssz_hash_tree_root.shlD_step,
    lea_step, movReg_step, live]
  simp (config := {decide := true}) [accessOf_load, accessOf_store, accessOf_binRegReg, accessOf_cmpMem,
    Ea.offset, Ea.addr, accessOf_sete, accessOf_lea, accessOf_movReg, Regs.get_set_ne, rootV, slotM0, valV,
    ssz_hash_tree_root.accessOf_shlD]

theorem slotB_rsp : ∀ x ∈ observe s slotB, x.1.regs.get .rsp = s.regs.get .rsp := by
  rw [slotB_eq]; simp only [observe]
  simp (config := {decide := true}) [movLoad_step, movStore_step, zeroD_step, cmpMem_step, sete_step,
    ssz_hash_tree_root.shlD_step, lea_step, movReg_step, live, Regs.get_set_ne]

theorem slotB_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ k : Nat, k ∈ [0, 8, 16] → TextApart link (s.regs.get .rsp + BitVec.ofNat 64 k)) :
    Straight link slotB s := by
  have c0 := ta 0 (by simp); have c1 := ta 8 (by simp); have c2 := ta 16 (by simp)
  simp at c0
  rw [slotB_eq]; simp only [Straight]
  simp only [movLoad_step, movStore_step, zeroD_step, cmpMem_step, sete_step, ssz_hash_tree_root.shlD_step,
    lea_step, movReg_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, BitVec.add_assoc, textLoaded_store c0,
    textLoaded_store c1, textLoaded_store c2]

/-- The work size word `workB` stores: the scratch size less 256. -/
def workW (s : Cpu) : Val := s.mem.readSize .q (s.mem.readSize .q (s.regs.get .rsp + 0x70) + 0) - 0x100

theorem workB_facts :
    (runBlock workB s).ms = none ∧ (runBlock workB s).rip = s.rip + BitVec.ofNat 64 29 ∧
    (runBlock workB s).mem = s.mem.writeSize .q (s.mem.readSize .q (s.regs.get .rsp + 0x70) + 0x100 + 0) (workW s) ∧
    (runBlock workB s).flags.df = s.flags.df ∧
    (runBlock workB s).regs.get .r13 = s.mem.readSize .q (s.regs.get .rsp + 0x70) + 0x100 ∧
    (runBlock workB s).regs.get .r14 = 0 ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r13 → g ≠ .r14 → (runBlock workB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, workB, List.foldl]
  simp only [movReg_step, lea_step, movLoad_step, movStore_step, ssz_get_generalized_index.subRI_step, zeroD_step,
    live]
  refine ⟨trivial, by simp [rip_add], ?_, by simp [df_sub, df_logic], ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, workW]
  intro g n1 n2 n3 n4
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)]

theorem workB_access :
    accessList (observe s workB) = [⟨false, s.regs.get .rsp + 0x70, 8⟩,
      ⟨false, s.mem.readSize .q (s.regs.get .rsp + 0x70) + 0, 8⟩,
      ⟨true, s.mem.readSize .q (s.regs.get .rsp + 0x70) + 0x100 + 0, 8⟩] := by
  simp only [observe, workB, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movReg_step, lea_step, movLoad_step, movStore_step, ssz_get_generalized_index.subRI_step, live]
  simp (config := {decide := true}) [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    extraAccesses, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem workB_rsp : ∀ x ∈ observe s workB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, workB]
  simp (config := {decide := true}) [movReg_step, lea_step, movLoad_step, movStore_step,
    ssz_get_generalized_index.subRI_step, live, Regs.get_set_ne]

theorem workB_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : TextApart link (s.mem.readSize .q (s.regs.get .rsp + 0x70) + 0x100)) : Straight link workB s := by
  have ta2 : TextApart link (s.mem.readSize .q (s.regs.get .rsp + 112#64) + 256#64) := ta
  simp only [Straight, workB]
  simp only [movReg_step, lea_step, movLoad_step, movStore_step, ssz_get_generalized_index.subRI_step, zeroD_step,
    live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store ta2]

end

end Ssz.X86_64.ssz_build_proof
