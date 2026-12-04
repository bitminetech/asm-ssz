import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TRoot.Facts

/-!
`ssz_level_root` at the BL to `ssz_subtree_root` (5836): the call memory meets
`CallSite.RangeSetup` (`range_setup`), so the reference call-site lemma gives the
callee's entry, result and footprints.
-/

namespace Ssz.ARM64.ssz_level_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base sha : BitVec 64} {e : Env} {m : Bytes} {a : LevelRoot.Args}

/-- The range's address. -/
abbrev rA (s : State) : Nat := (S0 s + 96#64).toNat

theorem rA_toNat {s : State} (h : 144 ≤ s.sp.toNat) : rA s = s.sp.toNat - 144 + 96 :=
  frame_toNat h (c := 96) (by omega)

/-- After the prologue, every byte outside the stack is the contract's. -/
theorem pre_byte (he : LevelRoot.entry m a) (A : Adm e m a) {u : State}
    (c : Ctx base sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u) {p : BitVec 64} (h : ¬stack e p) :
    u.mem.read8 p = m p := by
  rw [c.same p, m0_byte he A h]
  rintro (hf | ⟨h1, h2⟩ | hl)
  · exact hf
  · have := S0_toNat (room he A).1; omega
  · exact h (frame_within he A (c := 96) (k := 48) (by omega) hl)

theorem stack_of_frameNat (he : LevelRoot.entry m a) (A : Adm e m a) {p : BitVec 64}
    (h1 : e.state.sp.toNat - 144 ≤ p.toNat) (h2 : p.toNat < e.state.sp.toNat) : stack e p := by
  rw [stack_iff A]; have := (bound he).2; omega

theorem work_pos (he : LevelRoot.entry m a) : 0 < workSize m a.work := by
  obtain ⟨⟨hv, _⟩, hL, _, _, ⟨_, hneed, _⟩, _⟩ := he
  have := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.desc a.node hv hL.1.1
  unfold Ssz.Reference.subtreeOwnBytes at this
  exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans this hneed)

theorem work_ge (he : LevelRoot.entry m a) : 72 ≤ workSize m a.work := by
  obtain ⟨⟨hv, _⟩, hL, _, _, ⟨_, hneed, _⟩, _⟩ := he
  have := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.desc a.node hv hL.1.1
  unfold Ssz.Reference.subtreeOwnBytes at this
  have e' : L0.workNeed (LevelRoot.D m a) a.node = L0.workNeed (descriptorAt m a.desc) a.node := rfl
  omega

theorem range_setup (he : LevelRoot.entry m a) (A : Adm e m a) {u : State}
    (c : Ctx base sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u) (po : PreOut base e.state u) :
    LevelRootCall.RangeSetup m (fun p => u.mem.read8 p) a (rA e.state) := by
  have r := room he A
  have hr := rA_toNat r.1
  have al := A.spAligned
  have fw := (fit A).2.2.1
  have fo := (fit A).2.2.2
  obtain ⟨_, _, _, _, ⟨_, _, hwF⟩, ⟨_, hoF⟩, _⟩ := id he
  have notR : ∀ p, Ssz.Layout.Within (rA e.state) 16 p → stack e p := fun p hp => by
    unfold Ssz.Layout.Within at hp; exact stack_of_frameNat he A (by omega) (by omega)
  have wW : ∀ p, Ssz.Layout.Within a.work (workSize m a.work) p → ¬stack e p := fun p hp =>
    notStack A (Or.inr (Or.inr (Or.inl hp)))
  have oW : ∀ p, Ssz.Layout.Within a.out 32 p → ¬stack e p := fun p hp => notStack A (Or.inr (Or.inl hp))
  have mem96 : u.mem.read64 (S0 e.state + 96#64) = 0#64 := by
    rw [po.mem, memBl, read64_write64_sep _ _ _ _ (sep8_offsets _ 104 96 (by omega) (by omega) (by omega)),
      read64_write64_same]
  have mem104 : u.mem.read64 (S0 e.state + 104#64) = dep e.state := by
    rw [po.mem, memBl, read64_write64_same]
  have depN : dep e.state = BitVec.ofNat 64 (u64At m (a.level + 40)) := by
    rw [dep, reg1 A, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add]
    exact rd0 he A (by have := id he.2.2.2.1; unfold Fits levelSize at this; omega) (fun p hp => Or.inl (Or.inr (Or.inl
      (by unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))))
  have wg := work_ge he
  refine ⟨fun p hp => pre_byte he A c (notStack A (Or.inl hp)), fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pre_byte he A c (wW _ (by
      unfold Ssz.Layout.Within; unfold Fits at hwF
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  · rw [hr]; omega
  · unfold Fits; rw [hr]; have := e.state.sp.isLt; omega
  · apply MerkleRec.apart_of_disjoint hwF (by rw [hr]; have := e.state.sp.isLt; omega) (work_pos he) (by omega)
    intro p h1 h2; exact wW p h1 (notR p h2)
  · apply MerkleRec.apart_of_disjoint hoF (by rw [hr]; have := e.state.sp.isLt; omega) (by omega) (by omega)
    intro p h1 h2; exact oW p h1 (notR p h2)
  · refine ⟨by decide, ?_⟩
    rw [u64At_read64 _ u.mem (fun _ => rfl), BitVec.ofNat_toNat, BitVec.setWidth_eq, mem96]; rfl
  · have lt := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.level + 40)
    refine ⟨lt, ?_⟩
    have ea : BitVec.ofNat 64 (rA e.state + 8) = S0 e.state + 104#64 := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]; rfl
    rw [u64At_read64 _ u.mem (fun _ => rfl), ea, mem104, depN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    rfl

end

end Ssz.ARM64.ssz_level_root.T
