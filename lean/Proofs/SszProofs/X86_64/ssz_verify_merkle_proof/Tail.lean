import SszProofs.X86_64.ssz_verify_merkle_proof.Blocks

/-! The end of `ssz_verify_merkle_proof`: the compare with `root` and the store of
`valid`, and the three refusal moves. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

theorem setz_val (y : BitVec 64) (b : Bool) :
    (y &&& ~~~Size.b.mask ||| (if b = true then 1#64 else 0#64) &&& Size.b.mask) &&& Size.b.mask &&& Size.b.mask &&&
      Size.d.mask = if b = true then 1#64 else 0#64 := by
  have k : ~~~Size.b.mask &&& Size.b.mask = 0#64 := by decide
  have c1 : (1#64 &&& Size.b.mask) &&& Size.b.mask &&& Size.b.mask &&& Size.d.mask = 1#64 := by decide
  have c0 : (0#64 &&& Size.b.mask) &&& Size.b.mask &&& Size.b.mask &&& Size.d.mask = 0#64 := by decide
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc y, k, BitVec.and_zero, BitVec.zero_or]
  cases b
  · simpa [BitVec.and_assoc] using c0
  · simpa [BitVec.and_assoc] using c1

/-- The OR of the four word differences between the node at RSP + 0x58 and `root`. -/
def cmpX (s : Cpu) : Val :=
  (s.mem.readSize .q (s.regs.get .rsp + 0x58) ^^^ s.mem.readSize .q (s.regs.get .r13) |||
    s.mem.readSize .q (s.regs.get .rsp + 0x60) ^^^ s.mem.readSize .q (s.regs.get .r13 + 8)) |||
    s.mem.readSize .q (s.regs.get .rsp + 0x68) ^^^ s.mem.readSize .q (s.regs.get .r13 + 0x10) |||
    s.mem.readSize .q (s.regs.get .rsp + 0x70) ^^^ s.mem.readSize .q (s.regs.get .r13 + 0x18)

section
variable (s : Cpu) (live : s.ms = none)
include live

set_option maxHeartbeats 800000 in
theorem cmpB_facts :
    (runBlock cmpB s).ms = none ∧ (runBlock cmpB s).rip = s.rip + BitVec.ofNat 64 56 ∧
    (runBlock cmpB s).regs.get .rax = 0 ∧
    (∀ g, g ∉ [GPR.rax, .rcx] → (runBlock cmpB s).regs.get g = s.regs.get g) ∧
    (runBlock cmpB s).mem = s.mem.writeSize .q (s.regs.get .r14) (if cmpX s = 0 then 1#64 else 0#64) := by
  simp only [runBlock, cmpB, List.foldl, ld, st]
  simp only [movLoad_step, xorRM_step, orRR_step, sete_step, movzbl_step, movStore_step, zeroD_step, live]
  refine ⟨trivial, by simp [rip_add], by simp, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    obtain ⟨h1, h2⟩ := hg
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm h1), Regs.get_set_ne _ _ _ _ (Ne.symm h2)]
  · simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, and_mask_q]
    rw [setz_val]
    simp [cmpX]

set_option maxHeartbeats 800000 in
theorem cmpB_access : accessList (observe s cmpB) =
    [⟨false, s.regs.get .rsp + 0x58, 8⟩, ⟨false, s.regs.get .r13, 8⟩, ⟨false, s.regs.get .rsp + 0x60, 8⟩,
     ⟨false, s.regs.get .r13 + 8, 8⟩, ⟨false, s.regs.get .rsp + 0x68, 8⟩, ⟨false, s.regs.get .r13 + 0x10, 8⟩,
     ⟨false, s.regs.get .rsp + 0x70, 8⟩, ⟨false, s.regs.get .r13 + 0x18, 8⟩, ⟨true, s.regs.get .r14, 8⟩] := by
  simp only [observe, cmpB, ld, st, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, xorRM_step, orRR_step, sete_step, movzbl_step, movStore_step, live, accessOf_load,
    accessOf_xorRM, accessOf_binRegReg, accessOf_sete, accessOf_movzbl, accessOf_store]
  simp (config := {decide := true}) [Regs.get_set_ne]

set_option maxHeartbeats 800000 in
theorem cmpB_rsp : ∀ x ∈ observe s cmpB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, cmpB, ld, st]
  simp only [movLoad_step, xorRM_step, orRR_step, sete_step, movzbl_step, movStore_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

set_option maxHeartbeats 800000 in
theorem cmpB_straight (link : Link) (text : TextLoaded link s.mem) (apart : TextApart link (s.regs.get .r14)) :
    Straight link cmpB s := by
  simp only [Straight, cmpB, ld, st]
  simp only [movLoad_step, xorRM_step, orRR_step, sete_step, movzbl_step, movStore_step, zeroD_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne, text, textLoaded_store apart]

theorem movImmD_facts (v : Val) (hv : v.toNat < 2 ^ 32) (len : Nat) :
    (X86.step ⟨.mov .d (.reg .rax) (.imm v), len⟩ s).ms = none ∧
    (X86.step ⟨.mov .d (.reg .rax) (.imm v), len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.mov .d (.reg .rax) (.imm v), len⟩ s).regs.get .rax = v ∧
    (∀ g, g ≠ .rax → (X86.step ⟨.mov .d (.reg .rax) (.imm v), len⟩ s).regs.get g = s.regs.get g) ∧
    (X86.step ⟨.mov .d (.reg .rax) (.imm v), len⟩ s).mem = s.mem := by
  rw [movImmD_step s live]
  refine ⟨live, rfl, ?_, fun g hg => by simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], rfl⟩
  simp only [Regs.get_set_same]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_and, show Size.d.mask.toNat = 2 ^ 32 - 1 from rfl]
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_eq_of_lt hv]

end

end Ssz.X86_64.ssz_verify_merkle_proof
