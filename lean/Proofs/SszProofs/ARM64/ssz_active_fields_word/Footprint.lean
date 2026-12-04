import SszProofs.ARM64.ssz_active_fields_word.Entry

/-!
The events of `ssz_active_fields_word` stay in its footprint: every event has SP as its stack
base and no call target, every store is inside the 32 bytes at `O`, and every load reads bytes
with the property `P` (the contract's readable bytes) or bytes of `out`.
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- An event in the footprint: stack base `S`, no call, stores inside `[O, O + 32)`, loads of `P` bytes
or of bytes of `out`. -/
structure AfGood (S O : BitVec 64) (P : BitVec 64 → Prop) (ev : Event) : Prop where
  low : ev.low = S
  target : ev.target = none
  acc : ∀ x ∈ ev.accesses, (x.write = true → ∀ p, Within x.address x.bytes p → Within O 32 p) ∧
    (x.write = false → ∀ p, Within x.address x.bytes p → P p ∨ Within O 32 p)

/-- Every event of a list is in the footprint. -/
def AllAf (S O : BitVec 64) (P : BitVec 64 → Prop) (l : List Event) : Prop := ∀ ev ∈ l, AfGood S O P ev

variable {base S O : BitVec 64} {P : BitVec 64 → Prop}

theorem af_nil : AllAf S O P [] := fun _ h => by cases h

theorem af_cons {ev : Event} {l : List Event} (h : AfGood S O P ev) (t : AllAf S O P l) :
    AllAf S O P (ev :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact t x hx

theorem af_append {l r : List Event} (h : AllAf S O P l) (t : AllAf S O P r) : AllAf S O P (l ++ r) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact t x hx

theorem good_pev (o : Nat) : AfGood S O P (pev base o S) :=
  ⟨rfl, rfl, fun x hx => by simp [pev, plainEvent] at hx⟩

theorem good_r (o : Nat) {A : BitVec 64} (h : AfRd8 P A) : AfGood S O P (aev base o S false A) := by
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  simp only [aev, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact ⟨fun hw => (by cases hw), fun _ p hp => Or.inl (h p hp)⟩

theorem good_pair (o c : Nat) (hc : c + 16 ≤ 32) :
    AfGood S O P (pairEv base o S true (O + BitVec.ofNat 64 c)) := by
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  simp only [pairEv, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨fun _ p hp => within_stp hc (Or.inl hp), fun h => (by cases h)⟩
  · exact ⟨fun _ p hp => within_stp hc (Or.inr hp), fun h => (by cases h)⟩

theorem good_bR (o : Nat) {a : BitVec 64} (h : Within O 32 a) : AfGood S O P (bev base o S false a) := by
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  simp only [bev, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact ⟨fun hw => (by cases hw), fun _ p hp => Or.inr (by rw [within_one hp]; exact h)⟩

theorem good_bW (o : Nat) {a : BitVec 64} (h : Within O 32 a) : AfGood S O P (bev base o S true a) := by
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  simp only [bev, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact ⟨fun _ p hp => (by rw [within_one hp]; exact h), fun hw => (by cases hw)⟩

theorem loop_good (hO : O.toNat + 32 ≤ 2 ^ 64) (M : Memory) :
    ∀ n A, FlagsFoot P M n A → AllAf S O P (loopTr base S O M n A) := by
  intro n
  induction n with
  | zero => intro A _; simp only [loopTr]; exact af_cons (good_pev _) af_nil
  | succ n ih =>
    intro A h
    obtain ⟨h1, h2, h3⟩ := h
    have hw := addr_within hO h2
    simp only [loopTr]
    exact af_cons (good_pev _) (af_cons (good_r _ h1) (af_cons (good_pev _) (af_cons (good_pev _)
      (af_cons (good_pev _) (af_cons (good_pev _) (af_cons (good_pev _) (af_cons (good_bR _ hw)
        (af_cons (good_pev _) (af_cons (good_bW _ hw) (af_cons (good_pev _) (af_cons (good_pev _)
          (af_cons (good_pev _) (ih _ h3)))))))))))))

theorem trAF_good (hO : O.toNat + 32 ≤ 2 ^ 64) (M : Memory) {C N : BitVec 64}
    (hF : AfRd8 P (C + 8#64)) (hE : AfRd8 P (N + 16#64)) (hL : AfRd8 P (N + 8#64))
    (hfl : FlagsFoot P M (M.read64 (N + 8#64)).toNat (firstRec M C N)) :
    AllAf S O P (trAF base S C N O M) := by
  unfold trAF
  refine af_append (af_append ?_ (loop_good hO M _ _ hfl)) ?_
  · exact af_cons (good_pair _ 0 (by omega)) (af_cons (good_pair _ 16 (by omega))
      (af_cons (good_r _ hF) (af_cons (good_r _ hE) (af_cons (good_pev _) (af_cons (good_r _ hL) af_nil)))))
  · exact af_cons (good_pev _) (af_cons (good_pev _) af_nil)

theorem trAF_length (base S C N O : BitVec 64) (M : Memory) :
    (trAF base S C N O M).length = 13 * (M.read64 (N + 8#64)).toNat + 9 := by
  unfold trAF
  simp only [List.length_append, List.length_cons, List.length_nil, loopTr_length]
  omega

theorem mem_addr_within {acc : DataAccess} {p : BitVec 64} (h : p ∈ Ssz.ARM64.Contract.DataAccess.addresses acc) :
    Within acc.address acc.bytes p := by
  simp only [Ssz.ARM64.Contract.DataAccess.addresses, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  unfold Within
  rw [address_delta, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

end Ssz.ARM64.ssz_active_fields_word
