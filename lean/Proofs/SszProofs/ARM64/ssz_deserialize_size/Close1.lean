import SszProofs.ARM64.ssz_deserialize_size.Run
import SszProofs.ARM64.ssz_deserialize_size.CallSetup2
import SszProofs.ARM64.ssz_deserialize_size.CallD

/-!
`ssz_deserialize_size`: contract facts the run needs: bytes outside `Wall`, the loads of
readable words, the write permissions of the scratch words and the frame, LEAVE's facts.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A range above the frame base, as natural numbers. -/
theorem within_S0 (A : Adm e m a) {c n : Nat} (h : c + n ≤ 160) (p : BitVec 64) :
    Within (S0 e.state + BitVec.ofNat 64 c) n p ↔
      (S0 e.state).toNat + c ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat + c + n := by
  have r := room A
  have hsp := e.state.sp.isLt
  have S := S0_toNat r.1
  have ha : (S0 e.state + BitVec.ofNat 64 c).toNat = (S0 e.state).toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hp := p.isLt
  unfold Within
  rw [BitVec.toNat_sub, ha]
  constructor
  · intro w
    by_cases le : (S0 e.state).toNat + c ≤ p.toNat
    · rw [show 2 ^ 64 - ((S0 e.state).toNat + c) + p.toNat = 2 ^ 64 + (p.toNat - ((S0 e.state).toNat + c)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at w
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at w
      omega
  · rintro ⟨h1, h2⟩
    rw [show 2 ^ 64 - ((S0 e.state).toNat + c) + p.toNat = 2 ^ 64 + (p.toNat - ((S0 e.state).toNat + c)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

theorem al0 (A : Adm e m a) : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned (room A).1

/-- A byte neither writable nor on the stack is outside `Wr`. -/
theorem notWr (A : Adm e m a) {Wc : BitVec 64 → Prop} {B : Nat} (hB : B ≤ 4384) {p : BitVec 64}
    (hw : ¬Wc p) (hs : ¬stack e p) : ¬Wr e.state Wc B p := by
  have r := room A
  have S := S0_toNat r.1
  rintro (h | h | h)
  · exact hw h
  · exact hs ((stack_iff A p).mpr ⟨by omega, by omega⟩)
  · exact hs (frame_within A (c := 96) (k := 48) (by omega) h)

/-- LEAVE's facts under `Wr` of a set with no stack byte. -/
theorem leave_ok (A : Adm e m a) {Wc : BitVec 64 → Prop} {B : Nat} (hWc : ∀ p, Wc p → ¬stack e p) :
    LeaveOk e.state (Wr e.state Wc B) := by
  refine ⟨al0 A, fun p hp => ?_, fun _ hk => (A.stackPerm _ (frame_byte A (by omega))).1⟩
  have h0 : Within (S0 e.state + BitVec.ofNat 64 0) 96 p := by rw [BitVec.add_zero, S0_eq']; exact hp
  have hs : stack e p := frame_within A (by omega) h0
  have hn := (within_S0 A (by omega) p).mp h0
  rintro (h | h | h)
  · exact hWc p h hs
  · omega
  · have := (within_S0 A (c := 96) (n := 48) (by omega) p).mp (by
      have e96 : S0 e.state + 96#64 = S0 e.state + BitVec.ofNat 64 96 := rfl
      rw [← e96]; exact h)
    omega

/-- Readable bytes of the descriptor and the serialized ByteList are not writable. -/
theorem rd_nw (he : entry m a) {p : BitVec 64}
    (hp : Ssz.Layout.Within a.type (descriptorAt m a.type).size p ∨ Ssz.Layout.Within a.serialized 24 p ∨
      Ssz.Layout.Within (startN m a) (byteListCount m a.serialized) p) :
    ¬writable m a p := by
  obtain ⟨_, ⟨_, h24, _, hle, _⟩, _, _, _, _, hZT, hZS, hST, hSS, _⟩ := id he
  unfold Ssz.Layout.Apart at hZT hZS hST hSS; unfold D at hZT hST
  have hs : startN m a = a.serialized + byteListOffset m a.serialized := rfl
  rintro (h | h) <;> (try unfold scratchBytes at h) <;> rcases hp with hp | hp | hp <;>
    unfold Ssz.Layout.Within at h hp <;> omega

/-- A readable word, not writable, is a load outside `Wall`. -/
theorem rdW (he : entry m a) (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → Ssz.Layout.Within a.type (descriptorAt m a.type).size p ∨
      Ssz.Layout.Within a.serialized 24 p ∨ Ssz.Layout.Within (startN m a) (byteListCount m a.serialized) p) :
    RdOk (s0 e.state) (Wall e m a) (BitVec.ofNat 64 N) := by
  have hr : ∀ p, Ssz.Layout.Within N 8 p → readable m a p := fun p hp => by
    rcases h p hp with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  exact rdok0 A hN hr fun p hp => notWr A (le_refl _) (rd_nw he (h p hp)) (notStack A (Or.inl (hr p hp)))

theorem rdT (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ (descriptorAt m a.type).size) :
    RdOk (s0 e.state) (Wall e m a) (rT e.state + BitVec.ofNat 64 k) := by
  have hf := (dfacts he).2.1
  rw [rT_add A]
  exact rdW he A (by omega) fun p hp => Or.inl (by unfold Ssz.Layout.Within at *; omega)

theorem rdN (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 72) :
    RdOk (s0 e.state) (Wall e m a) (nodeA e.state + BitVec.ofNat 64 k) := by
  have hn := node_in he
  have hf := (dfacts he).2.1
  rw [nodeA_val he A, ofNat_add64]
  exact rdW he A (by omega) fun p hp => Or.inl (by have hq : nodeN m a = (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root := rfl; unfold nodeN at hn; unfold Ssz.Layout.Within at *; omega)

theorem rdB (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 24) :
    RdOk (s0 e.state) (Wall e m a) (rB e.state + BitVec.ofNat 64 k) := by
  have bl := bl_facts he
  rw [reg1 A, ofNat_add64]
  exact rdW he A (by omega) fun p hp => Or.inr (Or.inl (by unfold Ssz.Layout.Within at *; omega))

/-- The first 144 scratch bytes are writable and in `Wall`. -/
theorem scr_w (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {N : Nat}
    (h1 : a.scratch ≤ N) (h2 : N < a.scratch + 144) : writable m a (BitVec.ofNat 64 N) := by
  have hf := (scr_fit he).1
  have b := big_size he big
  right; unfold scratchBytes Ssz.Layout.Within
  rw [toNat_ofNat_lt (by omega)]; omega

theorem cw_scr0 (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    ∀ k, k < 144 → (m0 e.state).canWrite (rS e.state + BitVec.ofNat 64 k) 1 = true := by
  intro k hk
  have hf := (scr_fit he).1
  show (s0 e.state).mem.canWrite _ 1 = true
  rw [m0_eq, enter_canWrite, rS_add A]
  exact (A.writePerm _ (scr_w he big (by omega) (by omega))).2

theorem scr_wall (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    ∀ p, Within (rS e.state) 144 p → Wall e m a p := by
  intro p hp
  have hf := (scr_fit he).1
  have b := big_size he big
  left; right
  rw [reg2 A, within_nat_iff (by omega)] at hp
  unfold scratchBytes Ssz.Layout.Within at *; omega

theorem frameW (A : Adm e m a) : FrameW e.state (Wall e m a) := by
  refine ⟨fun k hk => ?_, fun p hp => Or.inr (Or.inr hp)⟩
  have hs : stack e (S0 e.state + 96#64 + BitVec.ofNat 64 k) := by
    apply frame_within A (c := 96 + k) (k := 1) (by omega)
    rw [show S0 e.state + 96#64 + BitVec.ofNat 64 k = S0 e.state + BitVec.ofNat 64 (96 + k) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    unfold Within; simp
  show (s0 e.state).mem.canWrite _ 1 = true
  rw [m0_eq, enter_canWrite]
  exact (A.stackPerm _ hs).2

end

end Ssz.ARM64.ssz_deserialize_size
