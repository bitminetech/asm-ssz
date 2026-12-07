import SszProofs.RISCV64.ssz_deserialize_size.PubRead
import SszProofs.RISCV64.ssz_decode_value.PubFinal

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot top_nums)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

/-- The wrapper's callee trace with the cursor words initialized by the chosen slot form. -/
theorem decTraceTop4224 : DecTraceTop4224 := by
  intro m a he hr base sp
  obtain ⟨A, n, cs, H⟩ := ssz_decode_value.Pub.decTraceTop cBound m a he hr base sp
  refine ⟨A, n, cs, fun e m' hb hs ent adm ag => H e m' a ⟨a.room, rfl⟩ hb hs ent adm ?_⟩
  intro p h
  rcases h with h | h | h | (h | h) | h
  · exact ag p (Or.inl h)
  · exact ag p (Or.inr (Or.inl h))
  · exact ag p (Or.inr (Or.inr (Or.inl h)))
  · exact ag p (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

end Ssz.RISCV64.ssz_deserialize_size
