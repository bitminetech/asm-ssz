import SszProofs.ARM64.MerkleRecCall
import SszProofs.ARM64.MerkleRecStep2

/-!
`Good` for a caller's own events: events without a call whose accesses are stack
or image bytes, readable or writable bytes (loads), or writable bytes (stores).
-/

namespace Ssz.ARM64.Contract

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

/-- One own event of a caller, towards its guarantees. -/
def OwnOk (e : Env) (R W : Address → Prop) (B : Nat) (ev : Event) : Prop :=
  ev.target = none ∧ (e.state.sp - ev.low).toNat ≤ B ∧
    ∀ acc ∈ ev.accesses, ∀ p ∈ DataAccess.addresses acc, stack e p ∨ image e p ∨
      ((acc.write = true → W p) ∧ (acc.write = false → R p ∨ W p))

theorem good_of_own {e : Env} {R W : Address → Prop} {names : List String} {B : Nat} {evs : List Event}
    (h : ∀ ev ∈ evs, OwnOk e R W B ev) : Good e R W names B evs where
  rd p hp := by
    obtain ⟨ev, hev, _, acc, hacc, hw, hpa, ns, ni⟩ := data_of hp
    rcases (h ev hev).2.2 acc hacc p hpa with h1 | h1 | h1
    · exact absurd h1 ns
    · exact absurd h1 ni
    · exact h1.2 hw
  wr p hp := by
    obtain ⟨ev, hev, _, acc, hacc, hw, hpa, ns, ni⟩ := data_of hp
    rcases (h ev hev).2.2 acc hacc p hpa with h1 | h1 | h1
    · exact absurd h1 ns
    · exact absurd h1 ni
    · exact h1.1 hw
  cl c hc := by
    simp only [calls, List.mem_filterMap, List.mem_filter] at hc
    obtain ⟨ev, ⟨hev, _⟩, ht⟩ := hc
    rw [(h ev hev).1] at ht
    exact absurd ht (by simp)
  st ev hev _ := (h ev hev).2.1

/-- The bytes of one 8-byte access. -/
theorem addresses8 {w : Bool} {a p : BitVec 64} (hp : p ∈ DataAccess.addresses ⟨w, a, 8⟩) : Within a 8 p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact within_offset a i 8 hi (by omega)

theorem ownOk_pev {e : Env} {R W : Address → Prop} {B : Nat} {base S : BitVec 64} {o : Nat}
    (hl : (e.state.sp - S).toNat ≤ B) : OwnOk e R W B (MerkleRec.pev base o S) :=
  ⟨rfl, hl, fun acc h => by simp [MerkleRec.pev, plainEvent] at h⟩

theorem ownOk_aev {e : Env} {R W : Address → Prop} {B : Nat} {base S a : BitVec 64} {o : Nat} {w : Bool}
    (hl : (e.state.sp - S).toNat ≤ B)
    (hp : ∀ p, Within a 8 p → stack e p ∨ image e p ∨ ((w = true → W p) ∧ (w = false → R p ∨ W p))) :
    OwnOk e R W B (MerkleRec.aev base o S w a) :=
  ⟨rfl, hl, fun acc h p hpa => by
    simp only [MerkleRec.aev, List.mem_singleton] at h
    subst h
    exact hp p (addresses8 hpa)⟩

theorem ownOk_pair {e : Env} {R W : Address → Prop} {B : Nat} {base S a : BitVec 64} {o : Nat} {w : Bool}
    (hl : (e.state.sp - S).toNat ≤ B)
    (hp : ∀ p, Within a 8 p ∨ Within (a + 8#64) 8 p →
      stack e p ∨ image e p ∨ ((w = true → W p) ∧ (w = false → R p ∨ W p))) :
    OwnOk e R W B (MerkleRec.pairEv base o S w a) :=
  ⟨rfl, hl, fun acc h p hpa => by
    simp only [MerkleRec.pairEv, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact hp p (Or.inl (addresses8 hpa))
    · exact hp p (Or.inr (addresses8 hpa))⟩

theorem ownOk_pairEvent {e : Env} {R W : Address → Prop} {B : Nat} {pc S a : BitVec 64} {w : Bool}
    (hl : (e.state.sp - S).toNat ≤ B)
    (hp : ∀ p, Within a 8 p ∨ Within (a + 8#64) 8 p →
      stack e p ∨ image e p ∨ ((w = true → W p) ∧ (w = false → R p ∨ W p))) :
    OwnOk e R W B (pairEvent pc S w a) :=
  ⟨rfl, hl, fun acc h p hpa => by
    simp only [pairEvent, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact hp p (Or.inl (addresses8 hpa))
    · exact hp p (Or.inr (addresses8 hpa))⟩

theorem ownOk_plainEvent {e : Env} {R W : Address → Prop} {B : Nat} {pc S : BitVec 64}
    (hl : (e.state.sp - S).toNat ≤ B) : OwnOk e R W B (plainEvent pc S) :=
  ⟨rfl, hl, fun acc h => by simp [plainEvent] at h⟩

end Ssz.ARM64.Contract
