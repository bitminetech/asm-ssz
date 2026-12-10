import SszProofs.ARM64.ssz_encode_value.Refused

/-! The branch after the encoder's child call transfers RANGE to the rollback path. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (pev)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem child_refusal {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event}
    {o : Nat} {rel : BitVec 64} (he : entry m a) (A : Adm e m a) (at_ : At e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (plain : Plain o)
    (inst : instrAt o = some (.cbz .W64 true (.gpr 0#5) rel))
    (target : BitVec.ofNat 64 o + rel = BitVec.ofNat 64 5820)
    (status : u.readReg64 (.gpr 0#5) = 31#64) (saved : u.mem.read64 (S0 e.state + 136#64) = Oc m a)
    (len : evs.length + 17 ≤ stepBound m a) : ∃ f tr, Refused e m a f tr := by
  obtain ⟨f, branch, ctx, jump⟩ :=
    step_cbnz_taken (ret := ret e) at_.ctx pc plain inst target (by rw [status]; decide)
  have g : GoodE e m a [pev e.base o (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ok_pev (low0' he A)
  refine ⟨f, _, ⟨at_.ext branch ctx g (fun j _ => jump.regs j), jump.pc,
    (jump.regs _).trans status, ?_, ?_⟩⟩
  · rw [jump.mem]; exact saved
  · simp only [List.length_append, List.length_cons, List.length_nil]
    exact len

end Ssz.ARM64.ssz_encode_value
