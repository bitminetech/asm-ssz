import SszProofs.X86_64.Straight
import SszProofs.X86_64.hash_pair.Code
import SszProofs.X86_64.Access
import SszProofs.X86_64.Exec

/-! `ssz_hash_pair` after ENTER, up to the call: the `sha` pointer load, the two
32-byte copies into the `sha` ByteList input, and the two argument moves. -/
namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Ssz.X86_64.hash_pair

/-- The 21 instructions from offset 14 to the call. -/
def body : List Instr := pre.drop 7

def bodyOffset : Nat := 14

theorem body_listed : listed hash_pair bodyOffset body = true := by decide +kernel

/-- Memory after the two copies, from memory `m`, with `sha` the ByteList address. -/
def bodyMem (m : Mem) (sha left right : Val) : Mem :=
  let m1 := ((((m.writeSize .q (sha + 0x18) (m.readSize .q left)).writeSize .q (sha + 0x18 + 8)
    (m.readSize .q (left + 8))).writeSize .q (sha + 0x18 + 0x10) (m.readSize .q (left + 0x10))).writeSize .q
    (sha + 0x18 + 0x18) (m.readSize .q (left + 0x18)))
  ((((m1.writeSize .q (sha + 0x18 + 0x20) (m1.readSize .q right)).writeSize .q (sha + 0x18 + 0x20 + 8)
    (m1.readSize .q (right + 8))).writeSize .q (sha + 0x18 + 0x20 + 0x10) (m1.readSize .q (right + 0x10))).writeSize .q
    (sha + 0x18 + 0x20 + 0x18) (m1.readSize .q (right + 0x18)))

set_option maxHeartbeats 400000 in
theorem body_state (s : Cpu) (live : s.ms = none) :
    (runBlock body s).ms = none ∧
    (runBlock body s).rip = s.rip + 78 ∧
    (runBlock body s).regs.get .rdi = s.mem.readSize .q (s.regs.get .rdi + 0x20) ∧
    (runBlock body s).regs.get .rsi = s.regs.get .rcx ∧
    (runBlock body s).regs.get .rsp = s.regs.get .rsp ∧
    (∀ g ∈ [GPR.rbp, .r12, .r13, .r14, .r15], (runBlock body s).regs.get g = s.regs.get g) ∧
    (runBlock body s).mem = bodyMem s.mem (s.mem.readSize .q (s.regs.get .rdi + 0x20)) (s.regs.get .rsi)
      (s.regs.get .rdx) := by
  simp only [runBlock, body, pre, List.drop, List.foldl, ld, st]
  simp only [movLoad_step, movStore_step, lea_step, movReg_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, bodyMem, BitVec.add_assoc]

set_option maxHeartbeats 400000 in
theorem body_straight (link : Link) (s : Cpu) (live : s.ms = none) (text : TextLoaded link s.mem)
    (apart : ∀ d : Val, 24 ≤ d.toNat → d.toNat ≤ 80 → TextApart link (s.mem.readSize .q (s.regs.get .rdi + 0x20) + d)) :
    Straight link body s := by
  simp only [Straight, body, pre, List.drop, ld, st]
  simp only [movLoad_step, movStore_step, lea_step, movReg_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, text, BitVec.add_assoc]
  repeat' apply And.intro
  all_goals
    repeat (first | with_reducible refine (textLoaded_store ?_).mpr ?_ | with_reducible exact text |
      exact apart _ (by decide) (by decide))

open Crypto.ARM64.Imported (DataAccess) in
/-- The data accesses of the body, from the entry RDI, RSI, RDX and the `sha` address. -/
def bodyAccess (ctx left right sha : Val) : List DataAccess :=
  [⟨false, ctx + 0x20, 8⟩,
   ⟨false, left, 8⟩, ⟨false, left + 8, 8⟩, ⟨false, left + 0x10, 8⟩, ⟨false, left + 0x18, 8⟩,
   ⟨true, sha + 0x18, 8⟩, ⟨true, sha + 0x18 + 8, 8⟩, ⟨true, sha + 0x18 + 0x10, 8⟩, ⟨true, sha + 0x18 + 0x18, 8⟩,
   ⟨false, right, 8⟩, ⟨false, right + 8, 8⟩, ⟨false, right + 0x10, 8⟩, ⟨false, right + 0x18, 8⟩,
   ⟨true, sha + 0x18 + 0x20, 8⟩, ⟨true, sha + 0x18 + 0x20 + 8, 8⟩, ⟨true, sha + 0x18 + 0x20 + 0x10, 8⟩,
   ⟨true, sha + 0x18 + 0x20 + 0x18, 8⟩]

open Machine in
set_option maxHeartbeats 400000 in
theorem body_access (s : Cpu) (live : s.ms = none) :
    accessList (observe s body) = bodyAccess (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx)
      (s.mem.readSize .q (s.regs.get .rdi + 0x20)) := by
  simp only [observe, body, pre, List.drop, ld, st, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, movStore_step, lea_step, movReg_step, live, accessOf_load, accessOf_store,
    accessOf_lea, accessOf_movReg]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, bodyAccess, BitVec.add_assoc]

open Machine in
set_option maxHeartbeats 400000 in
theorem body_rsp (s : Cpu) (live : s.ms = none) :
    ∀ x ∈ observe s body, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, body, pre, List.drop, ld, st]
  simp only [movLoad_step, movStore_step, lea_step, movReg_step, live]
  simp (config := {decide := true}) [Regs.get_set_ne]

open Machine in
theorem body_plain : ∀ i ∈ body, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  decide

end Ssz.X86_64.ssz_hash_pair
