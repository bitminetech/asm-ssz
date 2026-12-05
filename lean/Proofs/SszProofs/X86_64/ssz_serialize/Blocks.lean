import SszProofs.X86_64.ssz_serialize.Code
import SszProofs.X86_64.ssz_serialize_size.Blocks

/-! The straight blocks of `ssz_serialize` past the shared head: the size check block and
the header block. -/
namespace Ssz.X86_64.ssz_serialize
open X86 Ssz.X86_64 Machine MerkleRec SerTop
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI rip_add)

theorem mid_plain : ∀ i ∈ midB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [midB, Crypto.X86_64.isReturn, isCall, ld, leaI]
theorem hdr_plain : ∀ i ∈ hdrB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [hdrB, Crypto.X86_64.isReturn, isCall, stI, stR, leaI]

/-- The cursor word read at `rsp + 32`. -/
abbrev curW (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp + 0x20)

/-- The memory after the header block. -/
def hdrM (s : Cpu) : Mem :=
  (((s.mem.writeSize .q (s.regs.get .r15 + 8) 0x18).writeSize .q (s.regs.get .r15 + 0x10) (s.regs.get .r13)).writeSize .q
    (s.regs.get .rbx + 0x10) 1).writeSize .q (s.regs.get .rsp + 0x20) (s.regs.get .r15 + 0x18)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem mid_facts :
    (runBlock midB s).ms = none ∧ (runBlock midB s).rip = s.rip + BitVec.ofNat 64 12 ∧
    (runBlock midB s).mem = s.mem ∧
    (runBlock midB s).regs.get .r13 = curW s ∧
    (runBlock midB s).flags.cf = decide ((curW s + 0x18).toNat < (s.mem.readSize .q (s.regs.get .r15 + 0)).toNat) ∧
    (runBlock midB s).flags.zf = decide (curW s + 0x18 = s.mem.readSize .q (s.regs.get .r15 + 0)) ∧
    (runBlock midB s).flags.df = s.flags.df ∧
    (∀ g, g ≠ .r13 → g ≠ .rax → (runBlock midB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, midB, List.foldl, ld, leaI]
  simp only [movLoad_step, lea_step, ssz_encode_value.cmpRM_step, live]
  refine ⟨trivial, by simp [rip_add], trivial, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne] <;> rfl
  · simp (config := {decide := true}) [Regs.get_set_ne, ssz_value_level.sub_cf] <;> rfl
  · simp (config := {decide := true}) [Regs.get_set_ne, ssz_value_level.sub_zf] <;> rfl
  · simp [Ssz.X86_64.df_sub]
  · intro g n1 n2
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem mid_access :
    accessList (observe s midB) = [⟨false, s.regs.get .rsp + 0x20, 8⟩, ⟨false, s.regs.get .r15 + 0, 8⟩] := by
  simp only [observe, midB, ld, leaI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, lea_step, live]
  simp (config := {decide := true}) [accessOf_load, accessOf_lea, ssz_subtree_root.accessOf_cmpRM, Regs.get_set_ne]

theorem mid_rsp : ∀ x ∈ observe s midB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, midB, ld, leaI]
  simp (config := {decide := true}) [movLoad_step, lea_step, ssz_encode_value.cmpRM_step, live, Regs.get_set_ne]

theorem mid_straight (link : Link) (text : TextLoaded link s.mem) : Straight link midB s := by
  simp only [Straight, midB, ld, leaI]
  simp [movLoad_step, lea_step, ssz_encode_value.cmpRM_step, live, text]

theorem hdr_facts :
    (runBlock hdrB s).ms = none ∧ (runBlock hdrB s).rip = s.rip + BitVec.ofNat 64 29 ∧
    (runBlock hdrB s).mem = hdrM s ∧ (runBlock hdrB s).flags = s.flags ∧
    (∀ g, g ≠ .rax → (runBlock hdrB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, hdrB, List.foldl, stI, stR, leaI]
  simp only [movStore_step, stImm_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, trivial, ?_⟩
  · simp (config := {decide := true}) [hdrM, Regs.get_set_ne]
  · intro g hg
    simp (config := {decide := true}) [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]

theorem hdr_access :
    accessList (observe s hdrB) = [⟨true, s.regs.get .r15 + 8, 8⟩, ⟨true, s.regs.get .r15 + 0x10, 8⟩,
      ⟨true, s.regs.get .rbx + 0x10, 8⟩, ⟨true, s.regs.get .rsp + 0x20, 8⟩] := by
  simp only [observe, hdrB, stI, stR, leaI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movStore_step, stImm_step, lea_step, live]
  simp (config := {decide := true}) [accessOf_store, accessOf_stImm, accessOf_lea, Regs.get_set_ne]

theorem hdr_rsp : ∀ x ∈ observe s hdrB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, hdrB, stI, stR, leaI]
  simp (config := {decide := true}) [movStore_step, stImm_step, lea_step, live, Regs.get_set_ne]

theorem hdr_straight (link : Link) (text : TextLoaded link s.mem)
    (t8 : TextApart link (s.regs.get .r15 + 8)) (t16 : TextApart link (s.regs.get .r15 + 0x10))
    (tw : TextApart link (s.regs.get .rbx + 0x10)) (tc : TextApart link (s.regs.get .rsp + 0x20)) :
    Straight link hdrB s := by
  simp only [Straight, hdrB, stI, stR, leaI]
  simp only [movStore_step, stImm_step, lea_step, live]
  have t8' : TextApart link (s.regs.get .r15 + BitVec.ofNat 64 8) := t8
  have t16' : TextApart link (s.regs.get .r15 + BitVec.ofNat 64 16) := t16
  have tw' : TextApart link (s.regs.get .rbx + BitVec.ofNat 64 16) := tw
  have tc' : TextApart link (s.regs.get .rsp + BitVec.ofNat 64 32) := tc
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t8', textLoaded_store t16',
    textLoaded_store tw', textLoaded_store tc']

end

end Ssz.X86_64.ssz_serialize
