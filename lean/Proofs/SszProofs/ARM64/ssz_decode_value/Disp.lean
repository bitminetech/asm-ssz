import SszProofs.ARM64.ssz_decode_value.Exit

/-!
Tools for the path groups of `ssz_decode_value` from `Core`:

- `Core.ext`: `Core` after a stretch that keeps X19 to X21 and the frame bytes from
  `S0 + 128`.
- `good_rd`, `good_frame`, `good_cur`: the guarantees of one load of `RdV` bytes, one store
  to the frame, one access of the cursor.
- `node_word`: a word of the call's node record after ENTER (`RdOk`, its value).
- `eq_iff'`, `hi_iff'`, `ofNat_eq_iff`: the flag tests on natural numbers.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags flags_z flags_c)
open Ssz.Layout (u64At)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem eq_iff' (a b : BitVec 64) : ConditionHolds .EQ (subFlags a b) = decide (a = b) := by
  simp only [ConditionHolds, flags_z]

theorem ne_iff' (a b : BitVec 64) : ConditionHolds .NE (subFlags a b) = !decide (a = b) := by
  simp only [ConditionHolds, flags_z]

theorem hi_iff' (a b : BitVec 64) : ConditionHolds .HI (subFlags a b) = decide (b.toNat < a.toNat) := by
  have hz := flags_z a b
  have hc := flags_c a b
  simp only [ConditionHolds, hz, hc]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : b.toNat ≤ a.toNat
    · simp [h, h2]; omega
    · simp [h, h2]; omega

theorem cc_iff' (a b : BitVec 64) : ConditionHolds .CC (subFlags a b) = decide (a.toNat < b.toNat) := by
  simp only [ConditionHolds, flags_c]
  by_cases h : b.toNat ≤ a.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem cs_iff' (a b : BitVec 64) : ConditionHolds .CS (subFlags a b) = decide (b.toNat ≤ a.toNat) := by
  simp only [ConditionHolds, flags_c]

/-- `a - b` as a BitVec subtraction is the natural subtraction when `b ≤ a < 2^64`. -/
theorem ofNat_sub64 {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

theorem ofNat_eq_iff {k n : Nat} (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 k = BitVec.ofNat 64 n ↔ k = n := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn] at this
    exact this
  · intro h; rw [h]

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m x

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `Core` after a stretch that keeps X19 to X21 and the frame bytes from `S0 + 128`. -/
theorem Core.ext {u v : State} {evs evs' : List Event} (h : Core e m a u evs)
    (sg : Seg e.base e.sha (ret e) u v evs') (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs')
    (r : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (fr : ∀ p, Within (S0 e.state + 128#64) 32 p → v.mem.read8 p = u.mem.read8 p) :
    Core e m a v (evs ++ evs') := by
  have w : ∀ c, c + 8 ≤ 32 → ∀ k, k < 8 →
      Within (S0 e.state + 128#64) 32 (S0 e.state + BitVec.ofNat 64 (128 + c) + BitVec.ofNat 64 k) := by
    intro c hc k hk; unfold Within; bv_omega
  refine ⟨h.seg.trans sg, c, h.good.append g, by rw [r _ (Or.inl rfl), h.x19],
    by rw [r _ (Or.inr (Or.inl rfl)), h.x20], by rw [r _ (Or.inr (Or.inr rfl)), h.x21], ?_, ?_, ?_⟩
  · intro k hk
    rw [fr _ (by unfold Within; bv_omega)]; exact h.saved k hk
  · rw [← h.slotP]
    have e1 : S0 e.state + 144#64 = S0 e.state + BitVec.ofNat 64 (128 + 16) := by bv_omega
    rw [e1]; exact read64_congr fun k hk => fr _ (w 16 (by omega) k hk)
  · rw [← h.slotForm]
    have e1 : S0 e.state + 152#64 = S0 e.state + BitVec.ofNat 64 (128 + 24) := by bv_omega
    rw [e1]; exact read64_congr fun k hk => fr _ (w 24 (by omega) k hk)

theorem good_rd (A : Adm e m a) {x : Nat} (hx : x + 8 ≤ 2 ^ 64) (h : ∀ q, Ssz.Layout.Within x 8 q → RdV m a q)
    (o : Nat) : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base o (T0 e).sp false (BitVec.ofNat 64 x)] := by
  apply good_of_own
  rw [sp_T0]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ownOk_aev (low0 A) fun p hp => Or.inr (Or.inr ⟨fun c => absurd c (by decide), fun _ => by
    rw [within_nat_iff hx] at hp; exact Or.inl (rdv_readable (h p hp))⟩)

/-- One access of 8 bytes of the cursor (offset 0 or 8). -/
theorem good_cur (he : entry m a) (A : Adm e m a) {c : Nat} (hc : c + 8 ≤ 16) (o : Nat) (w : Bool) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base o (T0 e).sp w (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 c)] := by
  have hf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  apply good_of_own
  rw [sp_T0]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  have hw : ∀ p, Within (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 c) 8 p → writable m a p := by
    intro p hp
    refine Or.inl ?_
    rw [ofNat_add, within_nat_iff (by omega)] at hp
    unfold Ssz.Layout.Within at hp ⊢; omega
  exact ownOk_aev (low0 A) fun p hp => Or.inr (Or.inr ⟨fun _ => hw p hp, fun _ => Or.inr (hw p hp)⟩)

/-- A word of the call's node record after ENTER. -/
theorem node_word (he : entry m a) (A : Adm e m a) {c : Nat} (hc : c + 8 ≤ 72) (o : Nat) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 a.node + BitVec.ofNat 64 c) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 a.node + BitVec.ofNat 64 c) = BitVec.ofNat 64 (u64At m (a.node + c)) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.node + BitVec.ofNat 64 c)] := by
  obtain ⟨nf, nr⟩ := node_rdv he c hc
  rw [ofNat_add]
  exact ⟨rdok he A nf nr, rd_val0 A nf nr, good_rd A nf nr o⟩

end

end Ssz.ARM64.ssz_decode_value
