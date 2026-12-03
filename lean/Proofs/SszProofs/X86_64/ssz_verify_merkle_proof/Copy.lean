import SszProofs.X86_64.ssz_verify_merkle_proof.Code
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps

/-! The COPY32 macro (`copy dst src`) as straight-line code: its final state, its
per-state facts, its data accesses and its RSP. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

/-- Memory after COPY32 from `B` to `A`: four 8-byte stores of loads from `M`. -/
def copyMem (M : Mem) (A B : Val) : Mem :=
  (((M.writeSize .q A (M.readSize .q B)).writeSize .q (A + 8) (M.readSize .q (B + 8))).writeSize .q
    (A + 0x10) (M.readSize .q (B + 0x10))).writeSize .q (A + 0x18) (M.readSize .q (B + 0x18))

/-- The scratch registers COPY32 uses. -/
def scratch : List GPR := [.r8, .r9, .r10, .r11]

/-- The data accesses of COPY32. -/
def copyAcc (A B : Val) : List DataAccess :=
  [⟨false, B, 8⟩, ⟨false, B + 8, 8⟩, ⟨false, B + 0x10, 8⟩, ⟨false, B + 0x18, 8⟩,
   ⟨true, A, 8⟩, ⟨true, A + 8, 8⟩, ⟨true, A + 0x10, 8⟩, ⟨true, A + 0x18, 8⟩]

section
variable (s : Cpu) (live : s.ms = none) (dst src : GPR)
  (hd : dst ∉ scratch) (hs : src ∉ scratch)
include live hd hs

set_option maxHeartbeats 400000 in
theorem copy_facts :
    (runBlock (copy dst src) s).ms = none ∧
    (runBlock (copy dst src) s).rip = s.rip + BitVec.ofNat 64 30 ∧
    (∀ g, g ∉ scratch → (runBlock (copy dst src) s).regs.get g = s.regs.get g) ∧
    (runBlock (copy dst src) s).mem = copyMem s.mem (s.regs.get dst) (s.regs.get src) := by
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd hs
  obtain ⟨d8, d9, d10, d11⟩ := hd
  obtain ⟨s8, s9, s10, s11⟩ := hs
  simp only [runBlock, copy, List.foldl, ld, st]
  simp only [movLoad_step, movStore_step, live]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  · intro g hg
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    obtain ⟨g8, g9, g10, g11⟩ := hg
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm g8), Regs.get_set_ne _ _ _ _ (Ne.symm g9),
      Regs.get_set_ne _ _ _ _ (Ne.symm g10), Regs.get_set_ne _ _ _ _ (Ne.symm g11)]
  · simp [Regs.get_set_ne _ _ _ _ (Ne.symm d8), Regs.get_set_ne _ _ _ _ (Ne.symm d9),
      Regs.get_set_ne _ _ _ _ (Ne.symm d10), Regs.get_set_ne _ _ _ _ (Ne.symm d11),
      Regs.get_set_ne _ _ _ _ (Ne.symm s8), Regs.get_set_ne _ _ _ _ (Ne.symm s9),
      Regs.get_set_ne _ _ _ _ (Ne.symm s10), Regs.get_set_ne _ _ _ _ (Ne.symm s11), copyMem]

set_option maxHeartbeats 400000 in
theorem copy_access : accessList (observe s (copy dst src)) = copyAcc (s.regs.get dst) (s.regs.get src) := by
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd hs
  obtain ⟨d8, d9, d10, d11⟩ := hd
  obtain ⟨s8, s9, s10, s11⟩ := hs
  simp only [observe, copy, ld, st, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, movStore_step, live, accessOf_load, accessOf_store]
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm d8), Regs.get_set_ne _ _ _ _ (Ne.symm d9),
      Regs.get_set_ne _ _ _ _ (Ne.symm d10), Regs.get_set_ne _ _ _ _ (Ne.symm d11),
      Regs.get_set_ne _ _ _ _ (Ne.symm s8), Regs.get_set_ne _ _ _ _ (Ne.symm s9),
      Regs.get_set_ne _ _ _ _ (Ne.symm s10), Regs.get_set_ne _ _ _ _ (Ne.symm s11), copyAcc]

theorem copy_rsp : ∀ x ∈ observe s (copy dst src), x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, copy, ld, st]
  simp only [movLoad_step, movStore_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

set_option maxHeartbeats 400000 in
theorem copy_straight (link : Link) (text : TextLoaded link s.mem)
    (apart : ∀ k : Nat, k ≤ 24 → TextApart link (s.regs.get dst + BitVec.ofNat 64 k)) :
    Straight link (copy dst src) s := by
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd hs
  obtain ⟨d8, d9, d10, d11⟩ := hd
  have a0 := apart 0 (by omega)
  have a8 := apart 8 (by omega)
  have a16 := apart 16 (by omega)
  have a24 := apart 24 (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at a0
  simp only [Straight, copy, ld, st]
  simp only [movLoad_step, movStore_step, live]
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm d8), Regs.get_set_ne _ _ _ _ (Ne.symm d9),
      Regs.get_set_ne _ _ _ _ (Ne.symm d10), Regs.get_set_ne _ _ _ _ (Ne.symm d11), text,
      textLoaded_store a0, textLoaded_store a8, textLoaded_store a16, textLoaded_store a24]

end

theorem copy_plain (dst src : GPR) : ∀ i ∈ copy dst src, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [copy, ld, st, Crypto.X86_64.isReturn, isCall]

/-- `copyMem` at natural-number addresses is the shared `copy4`. -/
theorem copyMem_nat (M : Mem) (A B : Nat) :
    copyMem M (BitVec.ofNat 64 A) (BitVec.ofNat 64 B) = copy4 M M A B := by
  simp only [copyMem, copy4, ofNat_add_lit]

end Ssz.X86_64.ssz_verify_merkle_proof
