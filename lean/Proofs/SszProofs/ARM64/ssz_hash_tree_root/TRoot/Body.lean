import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TRoot.Head

/-!
`ssz_level_root` from the return of `ssz_subtree_root` (5840) to its own return:
the mixin test, the mix-in through `ssz_hash_pair` when `mixin` ≠ 0, and the end.
-/

namespace Ssz.ARM64.ssz_level_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem levelAt_congr {m₁ m₂ : Bytes} {l : Nat} (h : SameBytes m₁ m₂ l 80) : levelAt m₂ l = levelAt m₁ l := by
  have h0 : u64At m₂ l = u64At m₁ l := u64At_same (sb_sub h (Nat.le_refl l) (by omega))
  unfold levelAt
  rw [h0, u64_in h 8 (by omega), u64_in h 16 (by omega), u64_in h 24 (by omega), u64_in h 32 (by omega),
    u64_in h 40 (by omega), u64_in h 48 (by omega), u64_in h 56 (by omega), u64_in h 64 (by omega),
    u64_in h 72 (by omega)]

theorem within112 {S p : BitVec 64} (h : Within (S + 112#64) 32 p) : Within (S + 96#64) 48 p := by
  unfold Within at *
  have e : p - (S + 96#64) = (p - (S + 112#64)) + 16#64 := by bv_omega
  rw [e, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

/-- The own events after the subtree call, towards the guarantees. -/
def FinOut (e : Env) (m : Bytes) (a : LevelRoot.Args) (f fin : State) (evs : List Event) : Prop :=
  Walk e.base e.sha (e.state.readReg64 (x 30)) f fin evs ∧ Returned e fin ∧ fin.readReg64 (x 0) = 0#64 ∧
    Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) evs ∧ evs.length ≤ 6312 ∧
    LevelRoot.result m a Status.OK (fun p => fin.mem.read8 p) ∧
    ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → fin.mem.read8 p = m p

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args}

theorem S0_dist (he : LevelRoot.entry m a) (A : Adm e m a) : (e.state.sp - S0 e.state).toNat ≤ Bnd m a := by
  rw [S0_eq]
  have h : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by
    have := (room he A).1; bv_omega
  rw [h]; have := (bound he).2; omega

/-- A load of `Level` doubleword `k`, as an own event. -/
theorem ownOk_level (he : LevelRoot.entry m a) (A : Adm e m a) {k o : Nat} (hk : k + 8 ≤ 64) :
    OwnOk e (LevelRoot.readable m a) (LevelRoot.writable m a) (Bnd m a)
      (aev e.base o (S0 e.state) false (rL e.state + BitVec.ofNat 64 k)) := by
  have hF : a.level + 96 ≤ 2 ^ 64 := by have := he.2.2.2.1; unfold Fits levelSize at this; exact this
  apply ownOk_aev (S0_dist he A)
  intro p hp
  rw [rL_add A, within_nat_iff (by omega)] at hp
  right; right
  refine ⟨fun h => absurd h (by decide), fun _ => Or.inl (Or.inr (Or.inl ?_))⟩
  unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega

/-- A store or load of frame bytes, as an own event. -/
theorem ownOk_frame (he : LevelRoot.entry m a) (A : Adm e m a) {c o : Nat} {w : Bool} (hc : c + 8 ≤ 144) :
    OwnOk e (LevelRoot.readable m a) (LevelRoot.writable m a) (Bnd m a)
      (aev e.base o (S0 e.state) w (S0 e.state + BitVec.ofNat 64 c)) :=
  ownOk_aev (S0_dist he A) fun p hp => Or.inl (frame_within he A hc hp)

theorem ownOk_framePair (he : LevelRoot.entry m a) (A : Adm e m a) {c o : Nat} {w : Bool} (hc : c + 16 ≤ 144) :
    OwnOk e (LevelRoot.readable m a) (LevelRoot.writable m a) (Bnd m a)
      (pairEv e.base o (S0 e.state) w (S0 e.state + BitVec.ofNat 64 c)) :=
  ownOk_pair (S0_dist he A) fun p hp => by
    rcases hp with hp | hp
    · exact Or.inl (frame_within he A (by omega : c + 8 ≤ 144) hp)
    · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [e1] at hp
      exact Or.inl (frame_within he A (by omega : c + 8 + 8 ≤ 144) hp)

theorem ownOk_pev' (he : LevelRoot.entry m a) (A : Adm e m a) {o : Nat} :
    OwnOk e (LevelRoot.readable m a) (LevelRoot.writable m a) (Bnd m a) (pev e.base o (S0 e.state)) :=
  ownOk_pev (S0_dist he A)

/-- The LEAVE events. -/
theorem good_leave (he : LevelRoot.entry m a) (A : Adm e m a) :
    Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
      (leaveTrace e.base 5888 (S0 e.state) 144) := by
  apply good_of_own
  have d := S0_dist he A
  have pr : ∀ c, c + 16 ≤ 96 → ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨
      Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p → stack e p ∨ image e p ∨
      ((false = true → LevelRoot.writable m a p) ∧
        (false = false → LevelRoot.readable m a p ∨ LevelRoot.writable m a p)) := by
    intro c hc p hp
    left
    rcases hp with hp | hp
    · exact frame_within he A (by omega : c + 8 ≤ 144) hp
    · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [e1] at hp
      exact frame_within he A (by omega : c + 8 + 8 ≤ 144) hp
  intro ev hev
  simp only [leaveTrace, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pairEvent d (pr 80 (by omega))
  · exact ownOk_pairEvent d (pr 64 (by omega))
  · exact ownOk_pairEvent d (pr 48 (by omega))
  · exact ownOk_pairEvent d (pr 32 (by omega))
  · exact ownOk_pairEvent d (pr 16 (by omega))
  · exact ownOk_pairEvent d (by
      have h := pr 0 (by omega)
      simpa only [BitVec.add_zero] using h)
  · apply ownOk_plainEvent
    have r := room he A
    have h : (e.state.sp - (S0 e.state + BitVec.ofNat 64 144)).toNat = 0 := by
      rw [S0_eq]; bv_omega
    rw [h]; exact Nat.zero_le _

end

end Ssz.ARM64.ssz_level_root.T
