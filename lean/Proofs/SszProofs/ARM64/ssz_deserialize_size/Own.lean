import SszProofs.ARM64.ssz_deserialize_size.Tail
import SszProofs.ARM64.ssz_deserialize_size.Vals

/-!
`ssz_deserialize_size`: the guarantees of its own events (`OwnOk` of each access): loads
of readable bytes, stores into `scratch`, the frame and the slot on the stack.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args} {base : BitVec 64} {o : Nat}

abbrev OK (e : Env) (m : Bytes) (a : Args) : Event → Prop := OwnOk e (readable m a) (writable m a) 4384

theorem ok_pev (A : Adm e m a) : OK e m a (pev base o (S0 e.state)) := ownOk_pev (S0_dist A)

theorem ok_rd (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) (h : ∀ p, Ssz.Layout.Within N 8 p → readable m a p) :
    OK e m a (aev base o (S0 e.state) false (BitVec.ofNat 64 N)) :=
  ownOk_aev (S0_dist A) fun p hp =>
    Or.inr (Or.inr ⟨fun h => absurd h (by decide), fun _ => Or.inl (h p ((within_nat_iff hN p).mp hp))⟩)

theorem ok_wr (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) (h : ∀ p, Ssz.Layout.Within N 8 p → writable m a p) :
    OK e m a (aev base o (S0 e.state) true (BitVec.ofNat 64 N)) :=
  ownOk_aev (S0_dist A) fun p hp =>
    Or.inr (Or.inr ⟨fun _ => h p ((within_nat_iff hN p).mp hp), fun h => absurd h (by decide)⟩)

theorem ok_frame (A : Adm e m a) {c : Nat} (hc : c + 8 ≤ 160) {w : Bool} :
    OK e m a (aev base o (S0 e.state) w (S0 e.state + BitVec.ofNat 64 c)) :=
  ownOk_aev (S0_dist A) fun p hp => Or.inl (frame_within A hc hp)

/-- The ENTER events. -/
theorem good_enter (A : Adm e m a) :
    Good e (readable m a) (writable m a) spec.callees 4384 (enterTrace e.base 8496 e.state.sp 160) := by
  have d := S0_dist A
  have fp : e.state.sp + (0 - BitVec.ofNat 64 160) = S0 e.state := (S0_eq' _).symm
  have pr : ∀ c, c + 16 ≤ 96 → ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨
      Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p → stack e p ∨ image e p ∨
      ((true = true → writable m a p) ∧ (true = false → readable m a p ∨ writable m a p)) := by
    intro c hc p hp
    left
    rcases hp with hp | hp
    · exact frame_within A (by omega : c + 8 ≤ 160) hp
    · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [e1] at hp
      exact frame_within A (by omega : c + 8 + 8 ≤ 160) hp
  have pr0 := pr 0 (by omega)
  rw [BitVec.add_zero] at pr0
  apply good_of_own
  intro ev hev
  simp only [enterTrace, fp, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pairEvent (by simp) pr0
  · exact ownOk_plainEvent d
  · exact ownOk_pairEvent d (pr 16 (by omega))
  · exact ownOk_pairEvent d (pr 32 (by omega))
  · exact ownOk_pairEvent d (pr 48 (by omega))
  · exact ownOk_pairEvent d (pr 64 (by omega))
  · exact ownOk_pairEvent d (pr 80 (by omega))

/-- The LEAVE events. -/
theorem good_leave (A : Adm e m a) :
    Good e (readable m a) (writable m a) spec.callees 4384 (leaveTrace e.base 8892 (S0 e.state) 160) := by
  have d := S0_dist A
  have pr : ∀ c, c + 16 ≤ 96 → ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨
      Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p → stack e p ∨ image e p ∨
      ((false = true → writable m a p) ∧ (false = false → readable m a p ∨ writable m a p)) := by
    intro c hc p hp
    left
    rcases hp with hp | hp
    · exact frame_within A (by omega : c + 8 ≤ 160) hp
    · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [e1] at hp
      exact frame_within A (by omega : c + 8 + 8 ≤ 160) hp
  have pr0 := pr 0 (by omega)
  rw [BitVec.add_zero] at pr0
  have hl : (e.state.sp - (S0 e.state + BitVec.ofNat 64 160)).toNat ≤ 4384 := by
    rw [S0_eq]; have : e.state.sp - BitVec.ofNat 64 160 + BitVec.ofNat 64 160 = e.state.sp := by bv_omega
    rw [this]; simp
  apply good_of_own
  intro ev hev
  simp only [leaveTrace, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pairEvent d (pr 80 (by omega))
  · exact ownOk_pairEvent d (pr 64 (by omega))
  · exact ownOk_pairEvent d (pr 48 (by omega))
  · exact ownOk_pairEvent d (pr 32 (by omega))
  · exact ownOk_pairEvent d (pr 16 (by omega))
  · exact ownOk_pairEvent d pr0
  · exact ownOk_plainEvent hl

end

end Ssz.ARM64.ssz_deserialize_size
