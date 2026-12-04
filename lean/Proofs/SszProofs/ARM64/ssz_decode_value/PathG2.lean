import SszProofs.ARM64.ssz_decode_value.PathG
import SszProofs.Reference.DecodeRequests

/-!
`size_facts : SizeFacts` from the reference lemmas of label 288 (`DecodeRequests`:
`size_store_288`, `size_store_region`, `lastStore_lt`), so `path_g : PathG stB` holds for
every `stB` with no hypothesis.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.Layout (u64Bytes)
open Ssz.Reference (DState)
open Ssz.Proofs.Reference.DecodeWalk (lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem size_facts : SizeFacts := by
  intro m a st he hw hn hstep
  have hpl : (slotRef m a).form ≠ Ssz.Layout.formPlace := by rw [hn]; decide
  obtain ⟨_, _, h8, h64, _⟩ := Ssz.Proofs.Reference.DecodeRequests.size_store_288 m a he hpl st hstep
  have hreg := Ssz.Proofs.Reference.DecodeRequests.size_store_region m a he hw hpl
  have hwk := g_walk hstep
  rw [if_pos hn] at hwk
  have hw' : Ssz.Reference.decWalk (D m a) m (endAddr m a) (Ssz.Layout.valueFuel (D m a)) (nodeIndex m a)
      (slotRef m a) (scope m a) ⟨pos m a, next m a, []⟩ =
      .ok (st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p))) := by
    unfold wv at hwk; exact hwk
  have hlt := Ssz.Proofs.Reference.DecodeRequests.lastStore_lt m a he hw _ hw'
  refine ⟨h8, h64, fun k hk => hreg k hk, fun x hx => ?_⟩
  cases hl : lastStore st.writes x with
  | none => rfl
  | some y =>
    exfalso
    have h := hlt x
    simp only [DState.store] at h
    rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, hl] at h
    cases hs : lastStore [((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p))] x with
    | none => rw [hs] at h; have := h y rfl; omega
    | some z => rw [hs] at h; have := h z rfl; omega

/-- Group (g): label 288 for every instruction bound. -/
theorem path_g {stB : Bytes → Args → Nat} : PathG stB := path_g_of size_facts

end Ssz.ARM64.ssz_decode_value
