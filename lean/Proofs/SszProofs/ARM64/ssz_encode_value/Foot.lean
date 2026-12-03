import SszProofs.ARM64.ssz_encode_value.DoneEq

/-!
The guarantees of the call's own events towards its caller (`Good`), event by event:
plain events, 8-byte loads and stores (`aev`), n-byte accesses (`bev`), and the events
of `COPY_OUT` (`copyTr`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.ARM64.ssz_value_level (pev aev)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {R W : Address → Prop} {B : Nat} {names : List String} {base S : BitVec 64}

theorem ok_pev {o : Nat} (hl : (e.state.sp - S).toNat ≤ B) : OwnOk e R W B (pev base o S) :=
  ownOk_plainEvent hl

theorem ok_aev {o : Nat} {w : Bool} {A : BitVec 64} (hl : (e.state.sp - S).toNat ≤ B)
    (hp : ∀ p, Within A 8 p → (w = true → W p) ∧ (w = false → R p ∨ W p)) : OwnOk e R W B (aev base o S w A) :=
  ownOk_aev hl fun p h => Or.inr (Or.inr (hp p h))

theorem ok_rd {o : Nat} {A : BitVec 64} (hl : (e.state.sp - S).toNat ≤ B)
    (hp : ∀ p, Within A 8 p → R p ∨ W p) : OwnOk e R W B (aev base o S false A) :=
  ok_aev hl fun p h => ⟨fun c => absurd c (by decide), fun _ => hp p h⟩

theorem ok_wr {o : Nat} {A : BitVec 64} (hl : (e.state.sp - S).toNat ≤ B)
    (hp : ∀ p, Within A 8 p → W p) : OwnOk e R W B (aev base o S true A) :=
  ok_aev hl fun p h => ⟨fun _ => hp p h, fun c => absurd c (by decide)⟩

theorem mem_addresses {w : Bool} {A p : BitVec 64} {n : Nat} (hp : p ∈ DataAccess.addresses ⟨w, A, n⟩) :
    ∃ i, i < n ∧ p = A + BitVec.ofNat 64 i := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨i, hi, rfl⟩

theorem ok_bev {o n : Nat} {w : Bool} {A : BitVec 64} (hl : (e.state.sp - S).toNat ≤ B)
    (hp : ∀ i, i < n → (w = true → W (A + BitVec.ofNat 64 i)) ∧ (w = false → R (A + BitVec.ofNat 64 i) ∨ W (A + BitVec.ofNat 64 i))) :
    OwnOk e R W B (bev base o S w A n) :=
  ⟨rfl, hl, fun acc h p hpa => by
    simp only [bev, List.mem_singleton] at h
    subst h
    obtain ⟨i, hi, rfl⟩ := mem_addresses hpa
    exact Or.inr (Or.inr (hp i hi))⟩

theorem good_list {evs : List Event} (h : ∀ ev ∈ evs, OwnOk e R W B ev) : Good e R W names B evs :=
  good_of_own h

theorem byteTr_ok {c : Nat} {src dst : BitVec 64} (hl : (e.state.sp - S).toNat ≤ B) :
    ∀ k i, (∀ j, i ≤ j → j < i + k → (R (src + BitVec.ofNat 64 j) ∨ W (src + BitVec.ofNat 64 j)) ∧
      W (dst + BitVec.ofNat 64 j)) →
    ∀ ev ∈ byteTr base c S src dst k i, OwnOk e R W B ev
  | 0, _, _ => by
    intro ev hev
    simp only [byteTr, List.mem_singleton] at hev
    subst hev; exact ok_pev hl
  | k + 1, i, h => by
    intro ev hev
    simp only [byteTr, List.cons_append, List.nil_append, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | hev
    · exact ok_pev hl
    · exact ok_bev hl fun j hj => ⟨fun c => absurd c (by decide), fun _ => by
        have := (h i (Nat.le_refl _) (by omega)).1
        have e0 : j = 0 := by omega
        subst e0; simpa using this⟩
    · exact ok_bev hl fun j hj => ⟨fun _ => by
        have := (h i (Nat.le_refl _) (by omega)).2
        have e0 : j = 0 := by omega
        subst e0; simpa using this, fun c => absurd c (by decide)⟩
    · exact ok_pev hl
    · exact ok_pev hl
    · exact byteTr_ok hl k (i + 1) (fun j h1 h2 => h j (by omega) (by omega)) ev hev

/-- The events of `COPY_OUT`. -/
theorem copyTr_ok {c n : Nat} {K X src O wr : BitVec 64} (hl : (e.state.sp - S).toNat ≤ B)
    (hK : ∀ p, Within (K + 0#64) 8 p → W p) (hX : ∀ p, Within (X + 16#64) 8 p → R p ∨ W p)
    (hb : wr ≠ 0#64 → ∀ j, j < n → (R (src + BitVec.ofNat 64 j) ∨ W (src + BitVec.ofNat 64 j)) ∧
      W (O + BitVec.ofNat 64 j)) :
    ∀ ev ∈ copyTr base c S K X src O n wr, OwnOk e R W B ev := by
  intro ev hev
  simp only [copyTr, List.cons_append, List.nil_append, List.mem_cons] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | hev
  · exact ok_rd hl fun p h => Or.inr (hK p h)
  · exact ok_pev hl
  · exact ok_wr hl hK
  · exact ok_rd hl hX
  · exact ok_pev hl
  · split at hev
    · simp at hev
    · rename_i hw
      exact byteTr_ok hl n 0 (fun j _ h2 => hb hw j (by omega)) ev hev

end

end Ssz.ARM64.ssz_encode_value
