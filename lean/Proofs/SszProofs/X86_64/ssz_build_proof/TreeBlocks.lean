import SszProofs.X86_64.ssz_build_proof.Mix2

/-! The blocks of the tree loop of `ssz_build_proof` (labels 35 and 36, offsets 443 to 621):
`treeB` (the loop words `T`, depth, `q`, `step`), `cmpT` (`step` against `T`), `turnB` (one
turn: `step + 1`, the index bit, `q := 2q + bit`, `used + 1`), `sibB` (the sibling range and
the arguments of `ssz_subtree_root`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add rip_add plain_of)
open Ssz.X86_64.ssz_get_generalized_index (clCount)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem treeB_facts :
    let M1 := s.mem.writeSize .q (s.regs.get .rsp + 0x50) (s.regs.get .rbp - s.regs.get .r14)
    let M2 := M1.writeSize .q (s.regs.get .rsp + 0x58) (M1.readSize .q (s.regs.get .r12 + 0x28))
    (runBlock treeB s).ms = none ∧ (runBlock treeB s).rip = s.rip + BitVec.ofNat 64 39 ∧
    (runBlock treeB s).mem = (M2.writeSize .q (s.regs.get .rsp + 0x40) 0).writeSize .q (s.regs.get .rsp + 0x48) 0 ∧
    (runBlock treeB s).flags.df = s.flags.df ∧
    (∀ g, g ≠ .rax → (runBlock treeB s).regs.get g = s.regs.get g) := by
  intro M1 M2
  simp only [runBlock, treeB, List.foldl]
  simp only [movReg_step, ssz_level_leaf.subRR_step, movStore_step, movLoad_step, stImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, M1, M2, df_sub]
  intro g n1
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem treeB_access :
    accessList (observe s treeB) = [⟨true, s.regs.get .rsp + 0x50, 8⟩, ⟨false, s.regs.get .r12 + 0x28, 8⟩,
      ⟨true, s.regs.get .rsp + 0x58, 8⟩, ⟨true, s.regs.get .rsp + 0x40, 8⟩, ⟨true, s.regs.get .rsp + 0x48, 8⟩] := by
  simp only [observe, treeB, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step, movStore_step, movLoad_step, stImm_step,
    live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem treeB_rsp : ∀ x ∈ observe s treeB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, treeB]
  simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step, movStore_step, movLoad_step, stImm_step,
    live, Regs.get_set_ne]

theorem treeB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x50))
    (t2 : TextApart link (s.regs.get .rsp + 0x58)) (t3 : TextApart link (s.regs.get .rsp + 0x40))
    (t4 : TextApart link (s.regs.get .rsp + 0x48)) : Straight link treeB s := by
  have t1' : TextApart link (s.regs.get .rsp + 80#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 88#64) := t2
  have t3' : TextApart link (s.regs.get .rsp + 64#64) := t3
  have t4' : TextApart link (s.regs.get .rsp + 72#64) := t4
  simp only [Straight, treeB]
  simp only [movReg_step, ssz_level_leaf.subRR_step, movStore_step, movLoad_step, stImm_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2',
    textLoaded_store t3', textLoaded_store t4']

theorem cmpT_facts :
    (runBlock cmpT s).ms = none ∧ (runBlock cmpT s).rip = s.rip + BitVec.ofNat 64 10 ∧
    (runBlock cmpT s).mem = s.mem ∧ (runBlock cmpT s).flags.df = s.flags.df ∧
    (runBlock cmpT s).flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .rsp + 0x48))
      (s.mem.readSize .q (s.regs.get .rsp + 0x50)) s.flags ∧
    (runBlock cmpT s).regs.get .rax = s.mem.readSize .q (s.regs.get .rsp + 0x48) ∧
    (∀ g, g ≠ .rax → (runBlock cmpT s).regs.get g = s.regs.get g) := by
  simp only [runBlock, cmpT, List.foldl]
  simp only [movLoad_step, ssz_encode_value.cmpRM_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, df_sub]
  intro g n1
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

theorem cmpT_access :
    accessList (observe s cmpT) = [⟨false, s.regs.get .rsp + 0x48, 8⟩, ⟨false, s.regs.get .rsp + 0x50, 8⟩] := by
  simp only [observe, cmpT, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [movLoad_step, ssz_encode_value.cmpRM_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem cmpT_rsp : ∀ x ∈ observe s cmpT, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, cmpT]
  simp (config := {decide := true}) [movLoad_step, ssz_encode_value.cmpRM_step, live, Regs.get_set_ne]

theorem cmpT_straight (link : Link) (text : TextLoaded link s.mem) : Straight link cmpT s := by
  simp only [Straight, cmpT]
  simp only [movLoad_step, ssz_encode_value.cmpRM_step, live]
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
    movReg_step, ssz_get_generalized_index.shrCl_step, ssz_encode_value.andRId_step, leaS2_step, live]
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
    movReg_step, ssz_get_generalized_index.shrCl_step, ssz_encode_value.andRId_step, leaS2_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem turnB_rsp : ∀ x ∈ observe s turnB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, turnB]
  simp (config := {decide := true}) [inc_step, movStore_step, movLoad_step, ssz_level_leaf.subRR_step,
    movReg_step, ssz_get_generalized_index.shrCl_step, ssz_encode_value.andRId_step, leaS2_step, live,
    Regs.get_set_ne]

theorem turnB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x48))
    (t2 : TextApart link (s.regs.get .rsp + 0x40)) : Straight link turnB s := by
  have t1' : TextApart link (s.regs.get .rsp + 72#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 64#64) := t2
  simp only [Straight, turnB]
  simp (config := {decide := true}) only [inc_step, movStore_step, movLoad_step, ssz_level_leaf.subRR_step,
    movReg_step, ssz_get_generalized_index.shrCl_step, ssz_encode_value.andRId_step, leaS2_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2']

theorem sibB_facts :
    let c1 := s.mem.readSize .q (s.regs.get .rsp + 0x58) - s.mem.readSize .q (s.regs.get .rsp + 0x48)
    let l1 := (s.regs.get .rax ^^^ 0x1) <<< (c1.toNat % 64)
    let M1 := s.mem.writeSize .q (s.regs.get .rsp + 0x20) l1
    let M2 := M1.writeSize .q (s.regs.get .rsp + 0x28) c1
    (runBlock sibB s).ms = none ∧ (runBlock sibB s).rip = s.rip + BitVec.ofNat 64 60 ∧
    (runBlock sibB s).mem = M2 ∧ (runBlock sibB s).flags.df = s.flags.df ∧
    (runBlock sibB s).regs.get .r8 = ((s.regs.get .rbp - s.regs.get .r14) <<< (5 : Nat)) +
      M2.readSize .q (s.regs.get .rsp + 0x68) + 0x18 ∧
    (runBlock sibB s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock sibB s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock sibB s).regs.get .rdx = s.regs.get .rsp + 0x20 ∧
    (runBlock sibB s).regs.get .rcx = s.regs.get .r13 ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → g ≠ .rdi → g ≠ .rsi →
      (runBlock sibB s).regs.get g = s.regs.get g) := by
  intro c1 l1 M1 M2
  simp only [runBlock, sibB, List.foldl]
  simp (config := {decide := true}) only [xorRI_step, movLoad_step, subRM_step, ssz_get_generalized_index.shlCl_step,
    movStore_step, movReg_step, ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step,
    addRI_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne, ssz_get_generalized_index.clCount_eq, M2, M1, l1, c1]
  · simp only [df_add, df_shift, df_sub]
    split <;> simp [df_shift, df_sub, df_logic]
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, ssz_get_generalized_index.clCount_eq,
    M2, M1, l1, c1]
  intro g n1 n2 n3 n4 n5 n6
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4),
    Regs.get_set_ne _ _ _ _ (Ne.symm n5), Regs.get_set_ne _ _ _ _ (Ne.symm n6)]

theorem sibB_access :
    accessList (observe s sibB) = [⟨false, s.regs.get .rsp + 0x58, 8⟩, ⟨false, s.regs.get .rsp + 0x48, 8⟩,
      ⟨true, s.regs.get .rsp + 0x20, 8⟩, ⟨true, s.regs.get .rsp + 0x28, 8⟩, ⟨false, s.regs.get .rsp + 0x68, 8⟩] := by
  simp only [observe, sibB, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [xorRI_step, movLoad_step, subRM_step, ssz_get_generalized_index.shlCl_step,
    movStore_step, movReg_step, ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step,
    addRI_step, lea_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem sibB_rsp : ∀ x ∈ observe s sibB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, sibB]
  simp (config := {decide := true}) [xorRI_step, movLoad_step, subRM_step, ssz_get_generalized_index.shlCl_step,
    movStore_step, movReg_step, ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step,
    addRI_step, lea_step, live, Regs.get_set_ne]

theorem sibB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x20))
    (t2 : TextApart link (s.regs.get .rsp + 0x28)) : Straight link sibB s := by
  have t1' : TextApart link (s.regs.get .rsp + 32#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 40#64) := t2
  simp only [Straight, sibB]
  simp (config := {decide := true}) only [xorRI_step, movLoad_step, subRM_step, ssz_get_generalized_index.shlCl_step,
    movStore_step, movReg_step, ssz_level_leaf.subRR_step, ssz_get_generalized_index.shlI_step, addRMd_step,
    addRI_step, lea_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2']

end

end Ssz.X86_64.ssz_build_proof
