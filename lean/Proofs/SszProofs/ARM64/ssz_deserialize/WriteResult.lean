import SszProofs.ARM64.ssz_deserialize.Final
import SszProofs.ARM64.ssz_deserialize.WriteFinish
import SszProofs.ARM64.ssz_deserialize.WriteReference

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.MerkleRec
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.DecodeWalk (lastStore DeserializeHolds)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Turn the write pass's actual status, canonical bytes, and preserved header into the result. -/
theorem res_write (he : entry m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {st0 st : DState} {size : Nat}
    (hmeasure : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st0, size))
    (hwrite : deTopWalk (DD m a) m a.value (startN m a) (byteListCount m a.serialized) = .ok (st, size))
    (fits : ¬((rootNode m a.type).sszSize = 0 ∧ u64At m a.value < size))
    {status : Nat} {m' : Bytes} (ok : status = 0)
    (bytes : ∀ k, (if (rootNode m a.type).sszSize ≠ 0 then a.value else a.value + 8) ≤ k →
      k < a.value + size → byteAt m' k = (lastStore st.writes k).getD 0)
    (header : (rootNode m a.type).sszSize = 0 → u64At m' a.value = u64At m a.value) :
    spec.result m a status m' := by
  refine Ssz.Proofs.Reference.DecodeWalk.result_of_walk_deserialize Ssz.Proofs.Reference.DecodeStores.topComposes
    m a he status m' ?_
  have rootEq := rootNode_rec he
  rw [Ssz.Proofs.Reference.DecodeWalk.deserializeWalk_ok _ _ _ _ _ _ _ _ _ st0 st
    (by rw [rootEq]; exact big) hmeasure (by rw [rootEq]; exact fits) hwrite]
  unfold DeserializeHolds
  rw [rootEq]
  refine ⟨ok, bytes, ?_⟩
  intro notFixed
  apply header
  by_contra fixed
  simp [fixed] at notFixed

/-- The common epilogue preserves the full result and restores all caller registers. -/
theorem finish_write_result (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {t : State}
    {st0 st : DState} {size : Nat}
    (hmeasure : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st0, size))
    (hwrite : deTopWalk (DD m a) m a.value (startN m a) (byteListCount m a.serialized) = .ok (st, size))
    (fits : ¬((rootNode m a.type).sszSize = 0 ∧ u64At m a.value < size))
    (ct : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t)
    (pc : t.pc = e.base + BitVec.ofNat 64 8368) (ok : t.readReg64 (x 0) = 0#64)
    (bytes : ∀ k, (if (rootNode m a.type).sszSize ≠ 0 then a.value else a.value + 8) ≤ k →
      k < a.value + size → byteAt (fun p => t.mem.read8 p) k = (lastStore st.writes k).getD 0)
    (header : (rootNode m a.type).sszSize = 0 →
      u64At (fun p => t.mem.read8 p) a.value = u64At m a.value)
    (kept : ∀ p, ¬writable m a p → ¬stack e p → t.mem.read8 p = m p) :
    ∃ f L, Rest e m a 8 t f L := by
  have lo : LeaveOk e.state (Wall e m a) :=
    leave_ok A (Wc := writable m a) (B := 4384) (fun p hw hs => notStack A (Or.inr hw) hs)
  obtain ⟨f, walk, out⟩ := tail_end ct pc lo
  refine ⟨f, _, ⟨walk, good_leave A, ?_,
    ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
  · simp only [leaveTrace, List.length_cons, List.length_nil]
    decide
  · rw [out.x0, out.mem, ok]
    exact res_write he big hmeasure hwrite fits rfl bytes header
  · intro p hw hs
    rw [out.mem]
    exact kept p hw hs

end
end Ssz.ARM64.ssz_deserialize
