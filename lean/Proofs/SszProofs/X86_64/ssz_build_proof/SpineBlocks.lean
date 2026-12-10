import SszProofs.X86_64.ssz_build_proof.Tree5

/-! The blocks of the spine loop of `ssz_build_proof` (labels 59 to 65, offsets 958 to 1240):
`spA` (offsets 994 to 1038: the bit, `used + 1`, the node address, the depth `d` and `2 ^ d`),
`zeroB` (1060: the zero node), `leftB` (1096: the range and the arguments of `ssz_progressive_root`),
`rightB2` (1150: the arguments of `ssz_subtree_root`), `redoB` (1187: `d` and `2 ^ d` again),
`addB` (1200: `lo += 2 ^ d`, `d` against 64), `nextB` (1226: `d := d + 2`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add rip_add plain_of)
open Ssz.X86_64.ssz_get_generalized_index (clCount)

/-- Offsets 994 to 1038. -/
def spA : List Instr := [
  ⟨.un .dec .q (.reg .rcx), 3⟩,
  ⟨.mov .q (.reg .rax) (.reg .r15), 3⟩,
  ⟨.shift .shr .q (.reg .rax) (.cl), 3⟩,
  ⟨.un .inc .q (.reg .r14), 3⟩,
  ⟨.mov .q (.reg .r8) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .r8) (.reg .r14), 3⟩,
  ⟨.shift .shl .q (.reg .r8) (.imm8 0x5), 4⟩,
  ⟨.bin .add .q (.reg .r8) (.mem {base := some .rsp, disp := 0x68}), 5⟩,
  ⟨.bin .add .q (.reg .r8) (.imm 0x18), 4⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 0x58}), 5⟩,
  ⟨.mov .d (.reg .rdx) (.imm 0x1), 5⟩,
  ⟨.shift .shl .q (.reg .rdx) .cl, 3⟩]

theorem l_spA : listed bp 994 spA = true := by decide +kernel
theorem l_spT : listed bp 1038 [⟨.bin .test .b (.reg .rax) (.imm 0x1), 2⟩] = true := by decide +kernel
theorem l_cmp975 : listed bp 975 [⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x80}), 8⟩] = true := by
  decide +kernel
theorem l_cmp983 : listed bp 983 [⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r12, disp := 0x8}), 5⟩] = true := by
  decide +kernel
theorem l_b1054' : listed bp 1054 [⟨.bin .cmp .q (.reg .rcx) (.imm 0x40), 4⟩] = true := by decide +kernel
theorem l_b958' : listed bp 958 [⟨.mov .q (.mem {base := some .rsp, disp := 0x58}) (.imm 0x0), 9⟩] = true := by
  decide +kernel
theorem l_b1214' : listed bp 1214 [⟨.mov .q (.mem {base := some .rsp, disp := 0x80}) (.imm 0xffffffffffffffff), 12⟩] = true := by
  decide +kernel

theorem one_d : (1#64 &&& Size.d.mask &&& Size.d.mask) = 1#64 := by decide

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem addMR_step (b r : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.mem {base := some b, disp := d}) (.reg r), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.mem.readSize .q (s.regs.get b + d)) (s.regs.get r) s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) + s.regs.get r)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal,
    and_mask_q, Flags.addResult]

theorem sp967_facts :
    (runBlock b967 s).ms = none ∧ (runBlock b967 s).rip = s.rip + BitVec.ofNat 64 6 ∧
    (runBlock b967 s).mem = s.mem ∧
    (runBlock b967 s).flags = Flags.sub .q (s.regs.get .rbp) (s.regs.get .r14) s.flags ∧
    (runBlock b967 s).regs.get .rcx = s.regs.get .rbp - s.regs.get .r14 ∧
    (∀ g, g ≠ .rcx → (runBlock b967 s).regs.get g = s.regs.get g) := by
  simp only [runBlock, b967, List.foldl]
  simp only [movReg_step, ssz_level_leaf.subRR_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]
  intro g n1
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem sp967_access : accessList (observe s b967) = [] := by
  simp only [observe, b967, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem sp967_rsp : ∀ x ∈ observe s b967, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b967]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step, live, Regs.get_set_ne]

theorem sp967_straight (link : Link) (text : TextLoaded link s.mem) : Straight link b967 s := by
  simp only [Straight, b967]
  simp only [movReg_step, ssz_level_leaf.subRR_step, live]
  simp [text]

theorem spA_facts :
    (runBlock spA s).ms = none ∧ (runBlock spA s).rip = s.rip + BitVec.ofNat 64 44 ∧
    (runBlock spA s).mem = s.mem ∧ (runBlock spA s).flags.df = s.flags.df ∧
    (runBlock spA s).regs.get .rcx = s.mem.readSize .q (s.regs.get .rsp + 0x58) ∧
    (runBlock spA s).regs.get .rax = s.regs.get .r15 >>> ((s.regs.get .rcx - 1#64).toNat % 64) ∧
    (runBlock spA s).regs.get .r14 = s.regs.get .r14 + 1#64 ∧
    (runBlock spA s).regs.get .r8 = ((s.regs.get .rbp - (s.regs.get .r14 + 1#64)) <<< (5 : Nat)) +
      s.mem.readSize .q (s.regs.get .rsp + 0x68) + 0x18 ∧
    (runBlock spA s).regs.get .rdx = 1#64 <<< ((s.mem.readSize .q (s.regs.get .rsp + 0x58)).toNat % 64) ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r14 → g ≠ .r8 → (runBlock spA s).regs.get g = s.regs.get g) := by
  simp only [runBlock, spA, List.foldl]
  simp (config := {decide := true}) only [decR_step, movReg_step, ssz_get_generalized_index.shrCl_step, inc_step,
    ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, movLoad_step,
    ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · first | rfl | simp
  · split_ifs <;> simp [df_add, df_shift, df_sub, df_inc, df_dec']
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, ssz_get_generalized_index.clCount_eq, one_d]
  intro g n1 n2 n3 n4 n5
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)]

theorem spA_access :
    accessList (observe s spA) = [⟨false, s.regs.get .rsp + 0x68, 8⟩, ⟨false, s.regs.get .rsp + 0x58, 8⟩] := by
  simp only [observe, spA, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [decR_step, movReg_step, ssz_get_generalized_index.shrCl_step, inc_step,
    ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, movLoad_step,
    ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem spA_rsp : ∀ x ∈ observe s spA, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, spA]
  simp (config := {decide := true}) [decR_step, movReg_step, ssz_get_generalized_index.shrCl_step, inc_step,
    ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, movLoad_step,
    ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, live, Regs.get_set_ne]

theorem spA_straight (link : Link) (text : TextLoaded link s.mem) : Straight link spA s := by
  simp only [Straight, spA]
  simp (config := {decide := true}) only [decR_step, movReg_step, ssz_get_generalized_index.shrCl_step, inc_step,
    ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, movLoad_step,
    ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, live]
  simp [text]

theorem zeroB_facts :
    (runBlock b1060 s).ms = none ∧ (runBlock b1060 s).rip = s.rip + BitVec.ofNat 64 31 ∧
    (runBlock b1060 s).mem = (((s.mem.writeSize .q (s.regs.get .r8 + 0) 0).writeSize .q (s.regs.get .r8 + 8) 0).writeSize
      .q (s.regs.get .r8 + 0x10) 0).writeSize .q (s.regs.get .r8 + 0x18) 0 ∧
    (runBlock b1060 s).flags = s.flags ∧ (runBlock b1060 s).regs = s.regs := by
  simp only [runBlock, b1060, List.foldl]
  simp only [stImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> first | trivial | rfl

theorem zeroB_access :
    accessList (observe s b1060) = [⟨true, s.regs.get .r8 + 0, 8⟩, ⟨true, s.regs.get .r8 + 8, 8⟩,
      ⟨true, s.regs.get .r8 + 0x10, 8⟩, ⟨true, s.regs.get .r8 + 0x18, 8⟩] := by
  simp only [observe, b1060, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [stImm_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem zeroB_rsp : ∀ x ∈ observe s b1060, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b1060]
  simp (config := {decide := true}) [stImm_step, live]

theorem zeroB_straight (link : Link) (text : TextLoaded link s.mem) (t0 : TextApart link (s.regs.get .r8 + 0))
    (t1 : TextApart link (s.regs.get .r8 + 8)) (t2 : TextApart link (s.regs.get .r8 + 0x10))
    (t3 : TextApart link (s.regs.get .r8 + 0x18)) : Straight link b1060 s := by
  have t0' : TextApart link (s.regs.get .r8) := by simpa using t0
  have t1' : TextApart link (s.regs.get .r8 + 8#64) := t1
  have t2' : TextApart link (s.regs.get .r8 + 16#64) := t2
  have t3' : TextApart link (s.regs.get .r8 + 24#64) := t3
  simp only [Straight, b1060]
  simp only [stImm_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t0', textLoaded_store t1',
    textLoaded_store t2', textLoaded_store t3']

theorem leftB_facts :
    let M1 := s.mem.writeSize .q (s.regs.get .rsp + 0x20) (s.regs.get .rdx + s.mem.readSize .q (s.regs.get .rsp + 0x80))
    (runBlock b1096 s).ms = none ∧ (runBlock b1096 s).rip = s.rip + BitVec.ofNat 64 36 ∧
    (runBlock b1096 s).mem = M1.writeSize .q (s.regs.get .rsp + 0x28) (s.regs.get .rcx + 2) ∧
    (runBlock b1096 s).flags.df = s.flags.df ∧
    (runBlock b1096 s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock b1096 s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock b1096 s).regs.get .rdx = s.regs.get .rsp + 0x20 ∧
    (runBlock b1096 s).regs.get .rcx = s.regs.get .r13 ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock b1096 s).regs.get g = s.regs.get g) := by
  intro M1
  simp only [runBlock, b1096, List.foldl]
  simp (config := {decide := true}) only [addRMd_step, addRI_step, movStore_step, movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, M1]
  · simp only [df_add]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, M1]
  intro g n1 n2 n3 n4
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)]

theorem leftB_access :
    accessList (observe s b1096) = [⟨false, s.regs.get .rsp + 0x80, 8⟩, ⟨true, s.regs.get .rsp + 0x20, 8⟩,
      ⟨true, s.regs.get .rsp + 0x28, 8⟩] := by
  simp only [observe, b1096, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [addRMd_step, addRI_step, movStore_step, movReg_step, lea_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem leftB_rsp : ∀ x ∈ observe s b1096, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b1096]
  simp (config := {decide := true}) [addRMd_step, addRI_step, movStore_step, movReg_step, lea_step, live,
    Regs.get_set_ne]

theorem leftB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x20))
    (t2 : TextApart link (s.regs.get .rsp + 0x28)) : Straight link b1096 s := by
  have t1' : TextApart link (s.regs.get .rsp + 32#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 40#64) := t2
  simp only [Straight, b1096]
  simp (config := {decide := true}) only [addRMd_step, addRI_step, movStore_step, movReg_step, lea_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2']

theorem rightB2_facts :
    let M1 := s.mem.writeSize .q (s.regs.get .rsp + 0x20) (s.mem.readSize .q (s.regs.get .rsp + 0x80))
    (runBlock b1150 s).ms = none ∧ (runBlock b1150 s).rip = s.rip + BitVec.ofNat 64 32 ∧
    (runBlock b1150 s).mem = M1.writeSize .q (s.regs.get .rsp + 0x28) (s.regs.get .rcx) ∧
    (runBlock b1150 s).flags = s.flags ∧
    (runBlock b1150 s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock b1150 s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock b1150 s).regs.get .rdx = s.regs.get .rsp + 0x20 ∧
    (runBlock b1150 s).regs.get .rcx = s.regs.get .r13 ∧
    (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → (runBlock b1150 s).regs.get g = s.regs.get g) := by
  intro M1
  simp only [runBlock, b1150, List.foldl]
  simp only [movLoad_step, movStore_step, movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, M1]
  intro g n1 n2 n3 n4 n5
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)]

theorem rightB2_access :
    accessList (observe s b1150) = [⟨false, s.regs.get .rsp + 0x80, 8⟩, ⟨true, s.regs.get .rsp + 0x20, 8⟩,
      ⟨true, s.regs.get .rsp + 0x28, 8⟩] := by
  simp only [observe, b1150, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, movStore_step, movReg_step, lea_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem rightB2_rsp : ∀ x ∈ observe s b1150, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b1150]
  simp (config := {decide := true}) [movLoad_step, movStore_step, movReg_step, lea_step, live, Regs.get_set_ne]

theorem rightB2_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x20))
    (t2 : TextApart link (s.regs.get .rsp + 0x28)) : Straight link b1150 s := by
  have t1' : TextApart link (s.regs.get .rsp + 32#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 40#64) := t2
  simp only [Straight, b1150]
  simp only [movLoad_step, movStore_step, movReg_step, lea_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2']

theorem redoB_facts :
    (runBlock b1187 s).ms = none ∧ (runBlock b1187 s).rip = s.rip + BitVec.ofNat 64 13 ∧
    (runBlock b1187 s).mem = s.mem ∧ (runBlock b1187 s).flags.df = s.flags.df ∧
    (runBlock b1187 s).regs.get .rcx = s.mem.readSize .q (s.regs.get .rsp + 0x58) ∧
    (runBlock b1187 s).regs.get .rdx = 1#64 <<< ((s.mem.readSize .q (s.regs.get .rsp + 0x58)).toNat % 64) ∧
    (∀ g, g ≠ .rcx → g ≠ .rdx → (runBlock b1187 s).regs.get g = s.regs.get g) := by
  simp only [runBlock, b1187, List.foldl]
  simp (config := {decide := true}) only [movLoad_step, ssz_get_generalized_index.movImmD_step,
    ssz_get_generalized_index.shlCl_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_⟩
  · first | rfl | simp
  · split_ifs <;> simp [df_shift]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, ssz_get_generalized_index.clCount_eq, one_d]
  intro g n1 n2
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem redoB_access : accessList (observe s b1187) = [⟨false, s.regs.get .rsp + 0x58, 8⟩] := by
  simp only [observe, b1187, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.movImmD_step,
    ssz_get_generalized_index.shlCl_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem redoB_rsp : ∀ x ∈ observe s b1187, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b1187]
  simp (config := {decide := true}) [movLoad_step, ssz_get_generalized_index.movImmD_step,
    ssz_get_generalized_index.shlCl_step, live, Regs.get_set_ne]

theorem redoB_straight (link : Link) (text : TextLoaded link s.mem) : Straight link b1187 s := by
  simp only [Straight, b1187]
  simp (config := {decide := true}) only [movLoad_step, ssz_get_generalized_index.movImmD_step,
    ssz_get_generalized_index.shlCl_step, live]
  simp [text]

theorem spAdd_facts :
    (runBlock b1200 s).ms = none ∧ (runBlock b1200 s).rip = s.rip + BitVec.ofNat 64 12 ∧
    (runBlock b1200 s).mem = s.mem.writeSize .q (s.regs.get .rsp + 0x80)
      (s.mem.readSize .q (s.regs.get .rsp + 0x80) + s.regs.get .rdx) ∧
    (runBlock b1200 s).flags = Flags.sub .q (s.regs.get .rcx) 0x40
      (Flags.add .q (s.mem.readSize .q (s.regs.get .rsp + 0x80)) (s.regs.get .rdx) s.flags) ∧
    (runBlock b1200 s).regs = s.regs := by
  simp only [runBlock, b1200, List.foldl]
  simp only [addMR_step, ssz_progressive_root.cmpRI_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> first | trivial | rfl

theorem spAdd_access : accessList (observe s b1200) = [⟨false, s.regs.get .rsp + 0x80, 8⟩, ⟨true, s.regs.get .rsp + 0x80, 8⟩] := by
  simp only [observe, b1200, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [addMR_step, ssz_progressive_root.cmpRI_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem spAdd_rsp : ∀ x ∈ observe s b1200, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b1200]
  simp (config := {decide := true}) [addMR_step, ssz_progressive_root.cmpRI_step, live]

theorem spAdd_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x80)) :
    Straight link b1200 s := by
  have t1' : TextApart link (s.regs.get .rsp + 128#64) := t1
  simp only [Straight, b1200]
  simp only [addMR_step, ssz_progressive_root.cmpRI_step, live]
  simp (config := {decide := true}) [text, textLoaded_store t1']

theorem spNext_facts :
    (runBlock b1226 s).ms = none ∧ (runBlock b1226 s).rip = s.rip + BitVec.ofNat 64 9 ∧
    (runBlock b1226 s).mem = s.mem.writeSize .q (s.regs.get .rsp + 0x58) (s.regs.get .rcx + 2) ∧
    (runBlock b1226 s).flags.df = s.flags.df ∧
    (runBlock b1226 s).regs.get .rcx = s.regs.get .rcx + 2 ∧
    (∀ g, g ≠ .rcx → (runBlock b1226 s).regs.get g = s.regs.get g) := by
  simp only [runBlock, b1226, List.foldl]
  simp (config := {decide := true}) only [addRI_step, movStore_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]
  · simp only [df_add]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]
  intro g n1
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem spNext_access : accessList (observe s b1226) = [⟨true, s.regs.get .rsp + 0x58, 8⟩] := by
  simp only [observe, b1226, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [addRI_step, movStore_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem spNext_rsp : ∀ x ∈ observe s b1226, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b1226]
  simp (config := {decide := true}) [addRI_step, movStore_step, live, Regs.get_set_ne]

theorem spNext_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x58)) :
    Straight link b1226 s := by
  have t1' : TextApart link (s.regs.get .rsp + 88#64) := t1
  simp only [Straight, b1226]
  simp (config := {decide := true}) only [addRI_step, movStore_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1']

end

end Ssz.X86_64.ssz_build_proof
