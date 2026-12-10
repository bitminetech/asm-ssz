import SszProofs.X86_64.ssz_build_proof.Mix2
import SszProofs.X86_64.ssz_progressive_root.Blocks

/-! The blocks of the tree loop of `ssz_build_proof` that no sibling call touches (labels 35, 37 and 36):
`b497` (`lo` := 0 at `SP + 128`, the level depth into `SP + 88`, depth against 64), `b529` (`T`, `q`
and `step`), `b558` (`step` against `T`), `turnB` (one turn: `step + 1`, the index bit, `q := 2q + bit`,
`used + 1`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add rip_add plain_of)
open Ssz.X86_64.ssz_get_generalized_index (clCount)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem b497_facts :
    let M1 := s.mem.writeSize .q (s.regs.get .rsp + 0x80) 0
    let x := M1.readSize .q (s.regs.get .r12 + 0x28)
    (runBlock b497 s).ms = none ∧ (runBlock b497 s).rip = s.rip + BitVec.ofNat 64 26 ∧
    (runBlock b497 s).mem = M1.writeSize .q (s.regs.get .rsp + 0x58) x ∧
    (runBlock b497 s).flags = Flags.sub .q x 0x40 s.flags ∧
    (runBlock b497 s).regs.get .rax = x ∧
    (∀ g, g ≠ .rax → (runBlock b497 s).regs.get g = s.regs.get g) := by
  intro M1 x
  simp only [runBlock, b497, List.foldl]
  simp only [movStore_step, movLoad_step, stImm_step, ssz_progressive_root.cmpRI_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, M1, x]
  intro g n1
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem b497_access :
    accessList (observe s b497) = [⟨true, s.regs.get .rsp + 0x80, 8⟩, ⟨false, s.regs.get .r12 + 0x28, 8⟩,
      ⟨true, s.regs.get .rsp + 0x58, 8⟩] := by
  simp only [observe, b497, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movStore_step, movLoad_step, stImm_step, ssz_progressive_root.cmpRI_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem b497_rsp : ∀ x ∈ observe s b497, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b497]
  simp (config := {decide := true}) [movStore_step, movLoad_step, stImm_step, ssz_progressive_root.cmpRI_step, live,
    Regs.get_set_ne]

theorem b497_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x80))
    (t2 : TextApart link (s.regs.get .rsp + 0x58)) : Straight link b497 s := by
  have t1' : TextApart link (s.regs.get .rsp + 128#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 88#64) := t2
  simp only [Straight, b497]
  simp only [movStore_step, movLoad_step, stImm_step, ssz_progressive_root.cmpRI_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2']

theorem b529_facts :
    let x := s.regs.get .rbp - s.regs.get .r14
    (runBlock b529 s).ms = none ∧ (runBlock b529 s).rip = s.rip + BitVec.ofNat 64 29 ∧
    (runBlock b529 s).mem = ((s.mem.writeSize .q (s.regs.get .rsp + 0x50) x).writeSize .q (s.regs.get .rsp + 0x40) 0).writeSize
      .q (s.regs.get .rsp + 0x48) 0 ∧
    (runBlock b529 s).flags.df = s.flags.df ∧
    (∀ g, g ≠ .rax → (runBlock b529 s).regs.get g = s.regs.get g) := by
  intro x
  simp only [runBlock, b529, List.foldl]
  simp only [movReg_step, ssz_level_leaf.subRR_step, movStore_step, stImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, x, df_sub]
  intro g n1
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem b529_access :
    accessList (observe s b529) = [⟨true, s.regs.get .rsp + 0x50, 8⟩, ⟨true, s.regs.get .rsp + 0x40, 8⟩,
      ⟨true, s.regs.get .rsp + 0x48, 8⟩] := by
  simp only [observe, b529, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step, movStore_step, stImm_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem b529_rsp : ∀ x ∈ observe s b529, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b529]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step, movStore_step, stImm_step, live,
    Regs.get_set_ne]

theorem b529_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x50))
    (t3 : TextApart link (s.regs.get .rsp + 0x40)) (t4 : TextApart link (s.regs.get .rsp + 0x48)) :
    Straight link b529 s := by
  have t1' : TextApart link (s.regs.get .rsp + 80#64) := t1
  have t3' : TextApart link (s.regs.get .rsp + 64#64) := t3
  have t4' : TextApart link (s.regs.get .rsp + 72#64) := t4
  simp only [Straight, b529]
  simp only [movReg_step, ssz_level_leaf.subRR_step, movStore_step, stImm_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t3',
    textLoaded_store t4']

theorem cmpT_facts :
    (runBlock b558 s).ms = none ∧ (runBlock b558 s).rip = s.rip + BitVec.ofNat 64 10 ∧
    (runBlock b558 s).mem = s.mem ∧ (runBlock b558 s).flags.df = s.flags.df ∧
    (runBlock b558 s).flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .rsp + 0x48))
      (s.mem.readSize .q (s.regs.get .rsp + 0x50)) s.flags ∧
    (runBlock b558 s).regs.get .rax = s.mem.readSize .q (s.regs.get .rsp + 0x48) ∧
    (∀ g, g ≠ .rax → (runBlock b558 s).regs.get g = s.regs.get g) := by
  simp only [runBlock, b558, List.foldl]
  simp only [movLoad_step, MerkleSteps.cmpRM_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, df_sub]
  intro g n1
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem cmpT_access :
    accessList (observe s b558) = [⟨false, s.regs.get .rsp + 0x48, 8⟩, ⟨false, s.regs.get .rsp + 0x50, 8⟩] := by
  simp only [observe, b558, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, MerkleSteps.cmpRM_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem cmpT_rsp : ∀ x ∈ observe s b558, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b558]
  simp (config := {decide := true}) [movLoad_step, MerkleSteps.cmpRM_step, live, Regs.get_set_ne]

theorem cmpT_straight (link : Link) (text : TextLoaded link s.mem) : Straight link b558 s := by
  simp only [Straight, b558]
  simp only [movLoad_step, MerkleSteps.cmpRM_step, live]
  simp [text]

theorem turnB_facts :
    let x1 := s.regs.get .rax + 1#64
    let M1 := s.mem.writeSize .q (s.regs.get .rsp + 0x48) x1
    let c1 := M1.readSize .q (s.regs.get .rsp + 0x50) - x1
    let d1 := s.regs.get .r15 >>> (c1.toNat % 64)
    let b1 := d1 &&& Size.d.mask &&& ((1 : Val) &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask
    let q1 := b1 + M1.readSize .q (s.regs.get .rsp + 0x40) * 2 + 0
    (runBlock turnB s).ms = none ∧ (runBlock turnB s).rip = s.rip + BitVec.ofNat 64 42 ∧
    (runBlock turnB s).mem = M1.writeSize .q (s.regs.get .rsp + 0x40) q1 ∧
    (runBlock turnB s).flags.df = s.flags.df ∧
    (runBlock turnB s).regs.get .rax = q1 ∧
    (runBlock turnB s).regs.get .r14 = s.regs.get .r14 + 1#64 ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r14 → (runBlock turnB s).regs.get g = s.regs.get g) := by
  intro x1 M1 c1 d1 b1 q1
  simp only [runBlock, turnB, List.foldl]
  simp (config := {decide := true}) only [inc_step, movStore_step, movLoad_step, ssz_level_leaf.subRR_step,
    movReg_step, ssz_get_generalized_index.shrCl_step, MerkleSteps.andRId_step, leaS2_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne, ssz_get_generalized_index.clCount_eq, M1, q1, b1, d1, c1, x1]
  · simp only [df_inc, df_logic, df_sub]
    split <;> simp [df_shift, df_inc, df_logic, df_sub]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, ssz_get_generalized_index.clCount_eq,
    M1, q1, b1, d1, c1, x1]
  intro g n1 n2 n3 n4
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)]

theorem turnB_access :
    accessList (observe s turnB) = [⟨true, s.regs.get .rsp + 0x48, 8⟩, ⟨false, s.regs.get .rsp + 0x50, 8⟩,
      ⟨false, s.regs.get .rsp + 0x40, 8⟩, ⟨true, s.regs.get .rsp + 0x40, 8⟩] := by
  simp only [observe, turnB, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [inc_step, movStore_step, movLoad_step, ssz_level_leaf.subRR_step,
    movReg_step, ssz_get_generalized_index.shrCl_step, MerkleSteps.andRId_step, leaS2_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem turnB_rsp : ∀ x ∈ observe s turnB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, turnB]
  simp (config := {decide := true}) [inc_step, movStore_step, movLoad_step, ssz_level_leaf.subRR_step,
    movReg_step, ssz_get_generalized_index.shrCl_step, MerkleSteps.andRId_step, leaS2_step, live,
    Regs.get_set_ne]

theorem turnB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x48))
    (t2 : TextApart link (s.regs.get .rsp + 0x40)) : Straight link turnB s := by
  have t1' : TextApart link (s.regs.get .rsp + 72#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 64#64) := t2
  simp only [Straight, turnB]
  simp (config := {decide := true}) only [inc_step, movStore_step, movLoad_step, ssz_level_leaf.subRR_step,
    movReg_step, ssz_get_generalized_index.shrCl_step, MerkleSteps.andRId_step, leaS2_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2']

end


/-- Offsets 715 to 745: the address of the node and of the zero root of the sibling depth. -/
def zPre : List Instr := [
  ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .rsi) (.reg .r14), 3⟩,
  ⟨.shift .shl .q (.reg .rsi) (.imm8 0x5), 4⟩,
  ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rsp, disp := 0x68}), 5⟩,
  ⟨.bin .add .q (.reg .rsi) (.imm 0x18), 4⟩,
  ⟨.shift .shl .q (.reg .rcx) (.imm8 0x5), 4⟩,
  ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 0x28}), 4⟩,
  ⟨.bin .add .q (.reg .rdx) (.reg .rcx), 3⟩]

theorem b715_eq : b715 = zPre ++ Ssz.X86_64.ssz_subtree_root.copy32 .rdx .rsi 3 := by decide +kernel
theorem l_zPre : listed bp 715 zPre = true := by decide +kernel
theorem l_zCopy : listed bp 745 (Ssz.X86_64.ssz_subtree_root.copy32 .rdx .rsi 3) = true := by decide +kernel

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem addB_facts :
    let c1 := s.mem.readSize .q (s.regs.get .rsp + 0x58) - s.mem.readSize .q (s.regs.get .rsp + 0x48)
    let l1 := (s.regs.get .rax ^^^ 0x1) <<< (c1.toNat % 64)
    let w := s.mem.readSize .q (s.regs.get .rsp + 0x80)
    (runBlock b635 s).ms = none ∧ (runBlock b635 s).rip = s.rip + BitVec.ofNat 64 25 ∧
    (runBlock b635 s).mem = s.mem ∧ (runBlock b635 s).flags.df = s.flags.df ∧
    (runBlock b635 s).flags.cf = Flags.addCF .q l1 w ∧
    (runBlock b635 s).regs.get .rax = l1 + w ∧ (runBlock b635 s).regs.get .rcx = c1 ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → (runBlock b635 s).regs.get g = s.regs.get g) := by
  intro c1 l1 w
  simp only [runBlock, b635, List.foldl]
  simp (config := {decide := true}) only [xorRI_step, movLoad_step, subRM_step, ssz_get_generalized_index.shlCl_step,
    addRMd_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [df_add, df_shift, df_sub]
    split <;> simp [df_shift, df_sub, df_logic]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, ssz_get_generalized_index.clCount_eq,
    c1, l1, w, Flags.add]
  intro g n1 n2
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem addB_access :
    accessList (observe s b635) = [⟨false, s.regs.get .rsp + 0x58, 8⟩, ⟨false, s.regs.get .rsp + 0x48, 8⟩,
      ⟨false, s.regs.get .rsp + 0x80, 8⟩] := by
  simp only [observe, b635, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [xorRI_step, movLoad_step, subRM_step, ssz_get_generalized_index.shlCl_step,
    addRMd_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem addB_rsp : ∀ x ∈ observe s b635, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b635]
  simp (config := {decide := true}) [xorRI_step, movLoad_step, subRM_step, ssz_get_generalized_index.shlCl_step,
    addRMd_step, live, Regs.get_set_ne]

theorem addB_straight (link : Link) (text : TextLoaded link s.mem) : Straight link b635 s := by
  simp only [Straight, b635]
  simp (config := {decide := true}) only [xorRI_step, movLoad_step, subRM_step, ssz_get_generalized_index.shlCl_step,
    addRMd_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne]

theorem argsB_facts :
    let M1 := s.mem.writeSize .q (s.regs.get .rsp + 0x20) (s.regs.get .rax)
    let M2 := M1.writeSize .q (s.regs.get .rsp + 0x28) (s.regs.get .rcx)
    (runBlock b662 s).ms = none ∧ (runBlock b662 s).rip = s.rip + BitVec.ofNat 64 43 ∧
    (runBlock b662 s).mem = M2 ∧ (runBlock b662 s).flags.df = s.flags.df ∧
    (runBlock b662 s).regs.get .r8 = ((s.regs.get .rbp - s.regs.get .r14) <<< (5 : Nat)) +
      M2.readSize .q (s.regs.get .rsp + 0x68) + 0x18 ∧
    (runBlock b662 s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock b662 s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock b662 s).regs.get .rdx = s.regs.get .rsp + 0x20 ∧
    (runBlock b662 s).regs.get .rcx = s.regs.get .r13 ∧
    (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → g ≠ .rdi → g ≠ .rsi →
      (runBlock b662 s).regs.get g = s.regs.get g) := by
  intro M1 M2
  simp only [runBlock, b662, List.foldl]
  simp (config := {decide := true}) only [movStore_step, movReg_step, ssz_level_leaf.subRR_step,
    ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [M2, M1]
  · simp only [df_add, df_shift, df_sub]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, M2, M1]
  intro g n1 n2 n3 n4 n5
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4),
    Regs.get_set_ne _ _ _ _ (Ne.symm n5)]

theorem zPre_facts :
    (runBlock zPre s).ms = none ∧ (runBlock zPre s).rip = s.rip + BitVec.ofNat 64 30 ∧
    (runBlock zPre s).mem = s.mem ∧ (runBlock zPre s).flags.df = s.flags.df ∧
    (runBlock zPre s).regs.get .rsi = ((s.regs.get .rbp - s.regs.get .r14) <<< (5 : Nat)) +
      s.mem.readSize .q (s.regs.get .rsp + 0x68) + 0x18 ∧
    (runBlock zPre s).regs.get .rcx = s.regs.get .rcx <<< (5 : Nat) ∧
    (runBlock zPre s).regs.get .rdx = s.mem.readSize .q (s.regs.get .rbx + 0x28) + (s.regs.get .rcx <<< (5 : Nat)) ∧
    (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → (runBlock zPre s).regs.get g = s.regs.get g) := by
  simp only [runBlock, zPre, List.foldl]
  simp (config := {decide := true}) only [movReg_step, ssz_level_leaf.subRR_step,
    ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, movLoad_step, ssz_get_generalized_index.addRR_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [df_add, df_shift, df_sub]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1 n2 n3
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3)]

theorem zPre_access :
    accessList (observe s zPre) = [⟨false, s.regs.get .rsp + 0x68, 8⟩, ⟨false, s.regs.get .rbx + 0x28, 8⟩] := by
  simp only [observe, zPre, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step,
    ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, movLoad_step, ssz_get_generalized_index.addRR_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem zPre_rsp : ∀ x ∈ observe s zPre, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, zPre]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step,
    ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, movLoad_step, ssz_get_generalized_index.addRR_step, live,
    Regs.get_set_ne]

theorem zPre_straight (link : Link) (text : TextLoaded link s.mem) : Straight link zPre s := by
  simp only [Straight, zPre]
  simp (config := {decide := true}) only [movReg_step, ssz_level_leaf.subRR_step,
    ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, movLoad_step, ssz_get_generalized_index.addRR_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne]

theorem argsB_access :
    accessList (observe s b662) = [⟨true, s.regs.get .rsp + 0x20, 8⟩, ⟨true, s.regs.get .rsp + 0x28, 8⟩,
      ⟨false, s.regs.get .rsp + 0x68, 8⟩] := by
  simp only [observe, b662, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movStore_step, movReg_step, ssz_level_leaf.subRR_step,
    ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, lea_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem argsB_rsp : ∀ x ∈ observe s b662, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b662]
  simp (config := {decide := true}) [movStore_step, movReg_step, ssz_level_leaf.subRR_step,
    ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, lea_step, live, Regs.get_set_ne]

theorem argsB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x20))
    (t2 : TextApart link (s.regs.get .rsp + 0x28)) : Straight link b662 s := by
  have t1' : TextApart link (s.regs.get .rsp + 32#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 40#64) := t2
  simp only [Straight, b662]
  simp (config := {decide := true}) only [movStore_step, movReg_step, ssz_level_leaf.subRR_step,
    ssz_get_generalized_index.shlI_step, addRMd_step, addRI_step, lea_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2']

end



end Ssz.X86_64.ssz_build_proof
