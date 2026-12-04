import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Bytes

/-!
`ssz_subtree_root` when `lo ≥ count` (the `b.lo` at 5980 falls through): `out` := the
zero root of `depth` from the zero table (5984 to 6008), then the end.
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem shl5 (n : Nat) : (BitVec.ofNat 64 n) <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    Nat.mul_comm]

theorem add_shl5 (a n : Nat) : BitVec.ofNat 64 a + (BitVec.ofNat 64 n) <<< 5 = BitVec.ofNat 64 (a + 32 * n) := by
  rw [shl5, ← BitVec.ofNat_add]

theorem cc_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CC (subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (x < y) := by
  rw [show subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) =
    (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).2 from rfl,
    Ssz.ARM64.ssz_get_generalized_index.cond_cc, toNat_ofNat_lt hx, toNat_ofNat_lt hy]

theorem cs_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CS (subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (y ≤ x) := by
  rw [show subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) =
    (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).2 from rfl,
    Ssz.ARM64.ssz_get_generalized_index.cond_cs, toNat_ofNat_lt hx, toNat_ofNat_lt hy]

/-- The events of a COPY32, towards a caller. -/
theorem good_copy {e : Env} {R W : Address → Prop} {B : Nat} {base S src dst : BitVec 64} {o : Nat}
    (d : (e.state.sp - S).toNat ≤ B)
    (hs : ∀ p, Within src 32 p → stack e p ∨ image e p ∨ R p ∨ W p)
    (hd : ∀ p, Within dst 32 p → stack e p ∨ image e p ∨ W p) :
    Good e R W names B (copyTr base o S src dst) := by
  have sh : ∀ (a : BitVec 64) (c : Nat), c + 16 ≤ 32 → ∀ p, Within (a + BitVec.ofNat 64 c) 8 p ∨
      Within (a + BitVec.ofNat 64 c + 8#64) 8 p → Within a 32 p := by
    intro a c hc p hp
    rcases hp with hp | hp
    · exact within_shift_n hp (by omega) (by omega)
    · rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add] at hp
      exact within_shift_n hp (by omega) (by omega)
  apply good_of_own
  intro ev hev
  simp only [copyTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl
  · refine ownOk_pair d fun p hp => ?_
    rcases hs p (sh src 0 (by omega) p hp) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨fun h' => absurd h' (by decide), fun _ => h⟩)
  · refine ownOk_pair d fun p hp => ?_
    rcases hd p (sh dst 0 (by omega) p hp) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨fun _ => h, fun _ => Or.inr h⟩)
  · refine ownOk_pair d fun p hp => ?_
    rcases hs p (sh src 16 (by omega) p hp) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨fun h' => absurd h' (by decide), fun _ => h⟩)
  · refine ownOk_pair d fun p hp => ?_
    rcases hd p (sh dst 16 (by omega) p hp) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨fun _ => h, fun _ => Or.inr h⟩)

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem ctx_fits (he : SubtreeRoot.entry m a) : a.ctx + 64 ≤ 2 ^ 64 := by
  have := he.1.2.2.1; unfold Fits at this; exact this

theorem zero_fits (he : SubtreeRoot.entry m a) : ctxZero m a.ctx + 65 * 32 ≤ 2 ^ 64 := by
  have := he.1.2.2.2.2.2.2.1.1; unfold Fits at this; exact this

theorem zero_rootAt (he : SubtreeRoot.entry m a) (j : Nat) (hj : j ≤ 64) :
    rootAt m (ctxZero m a.ctx + 32 * j) = EthLib.Serialization.Ssz.zeroSubtree j :=
  Ssz.Proofs.Reference.CallSite.SubtreeCall.zero_root he
    (Ssz.Proofs.Reference.CallSite.SubtreeCall.HashSetup.of_kept he (fun _ _ _ => rfl)) j hj

/-- The zero table bytes are readable contract bytes. -/
theorem zero_rd (he : SubtreeRoot.entry m a) {j : Nat} (hj : j ≤ 64) :
    ∀ p, Ssz.Layout.Within (ctxZero m a.ctx + 32 * j) 32 p → SubtreeRoot.readable m a p := by
  intro p hp
  exact Or.inl (Or.inr (Or.inr (Or.inr (by unfold Ssz.Layout.Within at hp ⊢; omega))))

theorem ctx_rd (he : SubtreeRoot.entry m a) {k : Nat} (hk : k + 8 ≤ 64) :
    ∀ p, Ssz.Layout.Within (a.ctx + k) 8 p → SubtreeRoot.readable m a p := by
  intro p hp
  exact Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega)))

theorem rC_add (A : Adm e m a) (k : Nat) : rC e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.ctx + k) := by
  show e.state.readReg64 (.gpr 0#5) + _ = _
  rw [reg0 A, ← BitVec.ofNat_add]

theorem zero_val (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    (s0 e.state).mem.read64 (rC e.state + 40#64) = BitVec.ofNat 64 (ctxZero m a.ctx) := by
  rw [show rC e.state + 40#64 = rC e.state + BitVec.ofNat 64 40 from rfl, rC_add A 40]
  have hF := ctx_fits he
  exact rd0 he A (by omega) (fun p hp => Or.inl (ctx_rd he (k := 40) (by omega) p hp))

/-- The level bytes are not in `out`. -/
theorem level_notOut (he : SubtreeRoot.entry m a) {p : Address} (hp : Ssz.Layout.Within a.level levelSize p) :
    ¬Ssz.Layout.Within a.out 32 p := by
  have h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro ho; unfold Ssz.Layout.Apart at h13; unfold Ssz.Layout.Within at hp ho; omega

theorem levelAt_same {m₁ m₂ : Bytes} {l : Nat} (h : ∀ i, i < 80 → m₂ (addr (l + i)) = m₁ (addr (l + i))) :
    levelAt m₂ l = levelAt m₁ l := by
  have hs : SameBytes m₁ m₂ l 80 := h
  have h0 : u64At m₂ l = u64At m₁ l := u64At_same (sb_sub hs (Nat.le_refl l) (by omega))
  unfold levelAt
  rw [h0, u64_in hs 8 (by omega), u64_in hs 16 (by omega), u64_in hs 24 (by omega), u64_in hs 32 (by omega),
    u64_in hs 40 (by omega), u64_in hs 48 (by omega), u64_in hs 56 (by omega), u64_in hs 64 (by omega),
    u64_in hs 72 (by omega)]

end

end Ssz.ARM64.ssz_subtree_root.T
