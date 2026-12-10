import SszProofs.ARM64.ssz_level_root.Facts
import SszProofs.Reference.MerkleWalkBounds

/-!
`ssz_level_root` at the BL to `ssz_subtree_root` (1300) or `ssz_progressive_root` (1312): the call
memory meets `CallSite.RangeSetup` (`range_setup`) or `CallSite.ProgSetup` (`prog_setup`), so the
reference call-site lemmas give the callee's entry, result and footprints.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem readLE_bytes' : ∀ (w a : Nat) (m m' : Bytes), readLE m a w = readLE m' a w →
    ∀ i, i < w → m (addr (a + i)) = m' (addr (a + i))
  | 0, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, a, m, m', h, i, hi => by
    simp only [readLE] at h
    have h1 := UInt8.toNat_lt (byteAt m a)
    have h2 := UInt8.toNat_lt (byteAt m' a)
    have e1 : (byteAt m a).toNat = (byteAt m' a).toNat := by omega
    have e2 : readLE m (a + 1) w = readLE m' (a + 1) w := by omega
    cases i with
    | zero =>
      have := UInt8.toNat_inj.mp e1
      simp only [byteAt] at this
      simpa using congrArg UInt8.toBitVec this
    | succ i =>
      have := readLE_bytes' w (a + 1) m m' e2 i (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem sameBytes_of_u64' {m m' : Bytes} {a : Nat} (h : u64At m a = u64At m' a) : SameBytes m' m a 8 := by
  intro i hi
  exact readLE_bytes' 8 a m m' h i hi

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
  rw [stack_iff A]; have := (bound he).2.1; omega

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

/-- The call memory at a BL with the range `(0, v)`: the fields both setups share. -/
structure RCommon (m mc : Bytes) (a : LevelRoot.Args) (r : Nat) : Prop where
  agree : AgreeOn (LevelRoot.readable m a) m mc
  work : SameBytes m mc a.work 8
  r8 : r % 8 = 0
  rFits : Fits r 16
  rWork : Ssz.Layout.Apart a.work (workSize m a.work) r 16
  rOut : Ssz.Layout.Apart a.out 32 r 16
  lo : HoldsU64 mc r 0

theorem range_common (he : LevelRoot.entry m a) (A : Adm e m a) {u : State} {o : Nat} {v : BitVec 64}
    (c : Ctx base sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u) (po : BlOut base o e.state u v) :
    RCommon m (fun p => u.mem.read8 p) a (rA e.state) := by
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
    rw [po.mem, memBl, memP, read64_write64_sep _ _ _ _ (sep8_offsets _ 104 96 (by omega) (by omega) (by omega)),
      read64_write64_same]
  have wg := work_ge he
  refine ⟨fun p hp => pre_byte he A c (notStack A (Or.inl hp)), fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- The word at the range's `depth` field. -/
theorem range_depth (he : LevelRoot.entry m a) (A : Adm e m a) {u : State} {o : Nat} {v : BitVec 64}
    (po : BlOut base o e.state u v) :
    u64At (fun p => u.mem.read8 p) (rA e.state + 8) = v.toNat := by
  have ea : BitVec.ofNat 64 (rA e.state + 8) = S0 e.state + 104#64 := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]; rfl
  rw [u64At_read64 _ u.mem (fun _ => rfl), ea, po.mem, memBl, read64_write64_same]

theorem dep_eq (he : LevelRoot.entry m a) (A : Adm e m a) :
    dep e.state = BitVec.ofNat 64 (u64At m (a.level + 40)) := by
  rw [dep, reg1 A, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add]
  exact rd0 he A (by have := id he.2.2.2.1; unfold Fits levelSize at this; omega) (fun p hp => Or.inl (Or.inr (Or.inl
    (by unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))))

theorem range_setup (he : LevelRoot.entry m a) (A : Adm e m a) {u : State}
    (c : Ctx base sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u)
    (po : BlOut base 1300 e.state u (dep e.state)) :
    LevelRootCall.RangeSetup m (fun p => u.mem.read8 p) a (rA e.state) := by
  have rc := range_common he A c po
  have lt := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.level + 40)
  refine ⟨rc.agree, rc.work, rc.r8, rc.rFits, rc.rWork, rc.rOut, rc.lo, ?_⟩
  refine ⟨lt, ?_⟩
  rw [range_depth he A po, dep_eq he A, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  rfl

theorem prog_setup (he : LevelRoot.entry m a) (A : Adm e m a) {u : State}
    (c : Ctx base sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u)
    (po : BlOut base 1312 e.state u 0#64) :
    LevelRootCall.ProgSetup m (fun p => u.mem.read8 p) a (rA e.state) := by
  have rc := range_common he A c po
  refine ⟨rc.agree, rc.work, rc.r8, rc.rFits, rc.rWork, rc.rOut, rc.lo, ?_⟩
  refine ⟨by decide, ?_⟩
  rw [range_depth he A po]
  rfl

end

end Ssz.ARM64.ssz_level_root
