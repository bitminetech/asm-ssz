import SszProofs.X86_64.ssz_decode_value.Paths
import SszProofs.X86_64.ssz_decode_value.Stores
import SszProofs.Reference.DecodePadding

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference
open Ssz.Contract.DecodeValue
open Ssz.X86_64.ssz_decode_value (specW machineW stepBound walk walk_eq resultW writableW InStores lastStore_cover)
open Ssz.Proofs.Reference.DecodeWalk (lastStore)
open Ssz.Proofs.Reference.DecodePadding (resultKeep decodeValue_link_entry_keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

/-- The decoder's induction retains all bytes outside the accepted walk's actual stores.
The wrapper uses this stronger frame guarantee to retain its initialized padding. -/
theorem decodeResultKeep {m : Bytes} {a : Ssz.Contract.DecodeValue.Args} {e : Env} {run : Ssz.Contract.Run}
    (ent : Ssz.Contract.DecodeValue.entry m a)
    (G : specW.Guarantees .x86_64 stepBound (machineW.stack e) m a run)
    (outside : ∀ p, valueRegion m a p → ¬Machine.stack e p ∧ ¬Within a.cursor 16 p) :
    resultKeep m a run.status run.after := by
  have res : resultW m a run.status run.after := G.result
  apply decodeValue_link_entry_keep m a ent run.status run.after
  rw [← walk_eq]
  unfold resultW at res
  cases h : walk m a with
  | error c =>
    rw [h] at res
    exact res
  | ok st =>
    rw [h] at res
    refine ⟨res.1, res.2.1, res.2.2.1, res.2.2.2, ?_⟩
    intro mode p vp untouched
    obtain ⟨ns, nc⟩ := outside p vp
    apply G.unchanged p ?_ ns
    intro w
    rcases w with w | ⟨_, s, hs, w⟩
    · exact nc w
    · have eq : s = st := Except.ok.inj (hs.symm.trans h)
      subst s
      exact lastStore_cover _ _ w untouched

end Ssz.X86_64.ssz_deserialize
