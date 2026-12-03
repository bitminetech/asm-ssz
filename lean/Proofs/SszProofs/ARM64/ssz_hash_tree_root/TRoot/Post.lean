import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TRoot.Call2
import SszProofs.ARM64.MerkleRecLeave
import SszProofs.ARM64.MerkleRecGood

/-!
`ssz_level_root` after the call of `ssz_subtree_root`: the mixin test (5840,
5844), and the end without a mix-in: `mov x0, #0` (5884), LEAVE and RET (5888).
-/

namespace Ssz.ARM64.ssz_level_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args} {ret : BitVec 64}

/-- The `Level` bytes 0 to 64 are read, never written. -/
theorem level_notW (he : LevelRoot.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 64) :
    ∀ p, Ssz.Layout.Within (a.level + k) 8 p → ¬Wall e m a p := by
  obtain ⟨_, _, _, hLF, _, _, h1, h2, h3, h4, h5, h6, _, _, _, _, _, _, _⟩ := id he
  intro p hp hw
  have hl : Ssz.Layout.Within a.level levelSize p := by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega
  have ns : ¬stack e p := notStack A (Or.inl (Or.inr (Or.inl hl)))
  rcases hw with hw | ⟨h1', h2'⟩ | hw
  · unfold Ssz.Layout.Within at hp hl
    unfold levelSize at h2 h3 h6
    rcases hw with hw | hw | hw | hw
    · unfold Ssz.Layout.Within at hw; unfold Ssz.Layout.Apart at h3; omega
    · unfold Ssz.Layout.Within at hw; unfold Ssz.Layout.Apart at h2; omega
    · unfold walkBytes Ssz.Layout.Within at hw; omega
    · obtain ⟨_, _, hs, _⟩ := h6
      unfold shaInput Ssz.Layout.Within at hw; unfold Ssz.Layout.Apart at hs; omega
  · exact ns (by rw [stack_iff A]; have := S0_toNat (room he A).1; omega)
  · exact ns (frame_within he A (c := 96) (k := 48) (by omega) hw)

/-- `RdOk` of a `Level` doubleword `k` (k = 40, 48, 56). -/
theorem level_rd (he : LevelRoot.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 64) :
    RdOk (s0 e.state) (Wall e m a) (BitVec.ofNat 64 (a.level + k)) := by
  have hF : a.level + 96 ≤ 2 ^ 64 := by have := he.2.2.2.1; unfold Fits levelSize at this; exact this
  exact rdok0 A (by omega) (fun p hp => Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))) (level_notW he A hk)

theorem level_val (he : LevelRoot.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 64) :
    (s0 e.state).mem.read64 (BitVec.ofNat 64 (a.level + k)) = BitVec.ofNat 64 (u64At m (a.level + k)) := by
  have hF : a.level + 96 ≤ 2 ^ 64 := by have := he.2.2.2.1; unfold Fits levelSize at this; exact this
  exact rd0 he A (by omega) (fun p hp => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))))

theorem rL_add (A : Adm e m a) (k : Nat) :
    rL e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.level + k) := by
  rw [reg1 A, ← BitVec.ofNat_add]

/-- The frame record is not in `Wall`. -/
theorem frame_notW (he : LevelRoot.entry m a) (A : Adm e m a) :
    ∀ p, Within (e.state.sp + (0 - BitVec.ofNat 64 144)) 96 p → ¬Wall e m a p := by
  intro p hp hw
  have r := room he A
  have e1 : e.state.sp + (0 - BitVec.ofNat 64 144) = S0 e.state + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero, S0_eq]; bv_omega
  rw [e1] at hp
  have hs := frame_within he A (c := 0) (k := 96) (by omega) hp
  have hsN : (S0 e.state).toNat ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat + 96 := by
    unfold Within at hp
    rw [BitVec.add_zero] at hp
    have := S0_toNat r.1
    have := p.isLt
    rw [BitVec.toNat_sub] at hp
    by_cases h : (S0 e.state).toNat ≤ p.toNat
    · rw [show 2 ^ 64 - (S0 e.state).toNat + p.toNat = (p.toNat - (S0 e.state).toNat) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hp
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hp; omega
  rcases hw with hw | ⟨_, h2⟩ | hw
  · exact (A.stackApart p hs).2.2 hw
  · omega
  · unfold Within at hw
    have hS := S0_toNat r.1
    have h96 : (S0 e.state + 96#64).toNat = (S0 e.state).toNat + 96 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub, h96] at hw
    rw [Nat.mod_eq_of_lt (by omega)] at hw
    omega

/-- The end: `mov x0, #0`, LEAVE and RET from 5884. -/
theorem tail (he : LevelRoot.entry m a) (A : Adm e m a) {f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f) (pc : f.pc = e.base + BitVec.ofNat 64 5884) :
    ∃ fin, Walk e.base e.sha (e.state.readReg64 (x 30)) f fin
        (pev e.base 5884 (S0 e.state) :: leaveTrace e.base 5888 (S0 e.state) 144) ∧
      fin.mem = f.mem ∧ Returned e fin ∧ fin.readReg64 (x 0) = 0#64 := by
  have r := room he A
  obtain ⟨f1, s1, c1, r1⟩ := step_movz (ret := e.state.readReg64 (x 30)) c pc (by decide) i5884 (by decide)
    (by decide)
  obtain ⟨w, spF, regsF, r18, r0, memF⟩ := leave_ctx leave_code c1 r1.pc (S0_aligned A.spAligned r.1)
    (frame_notW he A) (fun k hk => (A.stackPerm _ (by
      rw [stack_iff A]
      have hk' : (e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 k).toNat = e.state.sp.toNat - 144 + k := by
        have e1 : e.state.sp + (0 - BitVec.ofNat 64 144) = e.state.sp - BitVec.ofNat 64 144 := by bv_omega
        rw [e1, BitVec.toNat_add, sp_sub_toNat r.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by have := e.state.sp.isLt; omega)]
      rw [hk']; have := (bound he).2; omega)).1) rfl
  refine ⟨_, s1.walk w, by rw [memF, r1.mem], ⟨?_, spF, fun k h1 h2 => regsF k h1 (by omega), r18⟩, ?_⟩
  · rw [w.back]; rfl
  · rw [r0]; show f1.readReg64 (.gpr 0#5) = _; rw [r1.val]; rfl

end

end Ssz.ARM64.ssz_level_root.T
