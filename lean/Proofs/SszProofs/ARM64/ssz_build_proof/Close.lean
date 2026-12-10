import SszProofs.ARM64.ssz_build_proof.Run

/-!
`ssz_build_proof`: facts for the close of a run. The frame record lies outside `Wr`; a
byte that is neither writable nor a stack byte is outside `Wr`; the `OwnOk` of each kind
of own access; `Good` of ENTER, LEAVE, the head and the checks.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A range above the frame base, as natural numbers. -/
theorem within_S0 (A : Adm e m a) {c n : Nat} (h : c + n ≤ 208) (p : BitVec 64) :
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

/-- The frame record is outside `Wr` when the caller's set has no stack byte. -/
theorem frame_out (A : Adm e m a) {Wc : BitVec 64 → Prop} {B : Nat} (hWc : ∀ p, Wc p → ¬stack e p) :
    ∀ p, Within (e.state.sp + (0 - BitVec.ofNat 64 208)) 96 p → ¬Wr e.state Wc B p := by
  intro p hp
  have h0 : Within (S0 e.state + BitVec.ofNat 64 0) 96 p := by rw [BitVec.add_zero, S0_eq']; exact hp
  have hs : stack e p := frame_within A (by omega) h0
  have hn := (within_S0 A (by omega) p).mp h0
  rintro (h | h | h)
  · exact hWc p h hs
  · omega
  · have := (within_S0 A (c := 96) (n := 112) (by omega) p).mp h
    omega

theorem frame_perm (A : Adm e m a) :
    ∀ k, k < 96 → e.state.mem.canRead (e.state.sp + (0 - BitVec.ofNat 64 208) + BitVec.ofNat 64 k) 1 = true :=
  fun _ hk => (A.stackPerm _ (frame_byte A (by omega))).1

theorem al0 (A : Adm e m a) : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned (room A).1

/-- A byte neither writable nor on the stack is outside `Wr`. -/
theorem notWr (A : Adm e m a) {Wc : BitVec 64 → Prop} {B : Nat} (hB : B ≤ 6624) {p : BitVec 64}
    (hw : ¬Wc p) (hs : ¬stack e p) : ¬Wr e.state Wc B p := by
  have r := room A
  have S := S0_toNat r.1
  rintro (h | h | h)
  · exact hw h
  · exact hs ((stack_iff A p).mpr ⟨by omega, by omega⟩)
  · exact hs (frame_within A (c := 96) (k := 112) (by omega) h)

/-! ## `OwnOk` of the own accesses -/

abbrev OK (e : Env) (m : Bytes) (a : Args) : Event → Prop := OwnOk e (readable m a) (writable m a) 6624

theorem ok_pev (A : Adm e m a) {base : BitVec 64} {o : Nat} : OK e m a (pev base o (S0 e.state)) :=
  ownOk_pev (S0_dist A)

theorem ok_rd (A : Adm e m a) {base : BitVec 64} {o : Nat} {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → readable m a p) :
    OK e m a (aev base o (S0 e.state) false (BitVec.ofNat 64 N)) :=
  ownOk_aev (S0_dist A) fun p hp =>
    Or.inr (Or.inr ⟨fun h => absurd h (by decide), fun _ => Or.inl (h p ((within_nat_iff hN p).mp hp))⟩)

theorem ok_wr (A : Adm e m a) {base : BitVec 64} {o : Nat} {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → writable m a p) :
    OK e m a (aev base o (S0 e.state) true (BitVec.ofNat 64 N)) :=
  ownOk_aev (S0_dist A) fun p hp =>
    Or.inr (Or.inr ⟨fun _ => h p ((within_nat_iff hN p).mp hp), fun h => absurd h (by decide)⟩)

theorem ok_frame (A : Adm e m a) {base : BitVec 64} {o : Nat} {c : Nat} (hc : c + 8 ≤ 208) {w : Bool} :
    OK e m a (aev base o (S0 e.state) w (S0 e.state + BitVec.ofNat 64 c)) :=
  ownOk_aev (S0_dist A) fun p hp => Or.inl (frame_within A hc hp)

theorem ok_desc (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ (descriptorAt m a.type).size)
    {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) false (rT e.state + BitVec.ofNat 64 k)) := by
  rw [rT_add A]; exact ok_rd A (desc_fit he hk) (desc_rd he hk)

theorem ok_node (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 72) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) false (nodeA e.state + BitVec.ofNat 64 k)) := by
  have hn := node_in he
  have hf := (dfacts he).2.1
  rw [nodeA_val he A, ofNat_add64]
  exact ok_rd A (by omega) (fun p hp => Or.inl (by unfold descriptorBytes Ssz.Layout.Within at *; omega))

theorem ok_size (he : entry m a) (A : Adm e m a) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) false (rS e.state + BitVec.ofNat 64 0)) := by
  have hf := scr_fit he
  rw [BitVec.add_zero, reg3 A]
  exact ok_rd A (by omega) (fun p hp => Or.inr (Or.inr (Or.inr (Or.inl hp))))

theorem ok_gix (he : entry m a) (A : Adm e m a) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) false (rG e.state + BitVec.ofNat 64 0)) := by
  have hf := gix_fit he
  rw [BitVec.add_zero, reg2 A]
  exact ok_rd A (by omega) (fun p hp => Or.inr (Or.inr (Or.inl hp)))

/-! ## `Good` of the own event lists -/

abbrev GoodB (e : Env) (m : Bytes) (a : Args) (L : List Event) : Prop :=
  Good e (readable m a) (writable m a) spec.callees 6624 L

theorem pr_frame (A : Adm e m a) {w : Bool} (c : Nat) (hc : c + 16 ≤ 96) :
    ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨ Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p →
      stack e p ∨ image e p ∨ ((w = true → writable m a p) ∧ (w = false → readable m a p ∨ writable m a p)) := by
  intro p hp
  left
  rcases hp with hp | hp
  · exact frame_within A (by omega : c + 8 ≤ 208) hp
  · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e1] at hp
    exact frame_within A (by omega : c + 8 + 8 ≤ 208) hp

/-- The ENTER events. -/
theorem good_enter (A : Adm e m a) : GoodB e m a (enterTrace e.base 3376 e.state.sp 208) := by
  have d := S0_dist A
  have fp : e.state.sp + (0 - BitVec.ofNat 64 208) = S0 e.state := (S0_eq' _).symm
  have pr0 := pr_frame (w := true) A 0 (by omega)
  rw [BitVec.add_zero] at pr0
  apply good_of_own
  intro ev hev
  simp only [enterTrace, fp, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pairEvent (by simp) pr0
  · exact ownOk_plainEvent d
  · exact ownOk_pairEvent d (pr_frame A 16 (by omega))
  · exact ownOk_pairEvent d (pr_frame A 32 (by omega))
  · exact ownOk_pairEvent d (pr_frame A 48 (by omega))
  · exact ownOk_pairEvent d (pr_frame A 64 (by omega))
  · exact ownOk_pairEvent d (pr_frame A 80 (by omega))

/-- The LEAVE events. -/
theorem good_leave (A : Adm e m a) : GoodB e m a (leaveTrace e.base 4476 (S0 e.state) 208) := by
  have d := S0_dist A
  have pr0 := pr_frame (w := false) A 0 (by omega)
  rw [BitVec.add_zero] at pr0
  have hl : (e.state.sp - (S0 e.state + BitVec.ofNat 64 208)).toNat ≤ 6624 := by
    rw [S0_eq]; have : e.state.sp - BitVec.ofNat 64 208 + BitVec.ofNat 64 208 = e.state.sp := by bv_omega
    rw [this]; simp
  apply good_of_own
  intro ev hev
  simp only [leaveTrace, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pairEvent d (pr_frame A 80 (by omega))
  · exact ownOk_pairEvent d (pr_frame A 64 (by omega))
  · exact ownOk_pairEvent d (pr_frame A 48 (by omega))
  · exact ownOk_pairEvent d (pr_frame A 32 (by omega))
  · exact ownOk_pairEvent d (pr_frame A 16 (by omega))
  · exact ownOk_pairEvent d pr0
  · exact ownOk_plainEvent hl

theorem good_pev2 (A : Adm e m a) (o o' : Nat) :
    GoodB e m a [pev e.base o (S0 e.state), pev e.base o' (S0 e.state)] := by
  apply good_of_own
  intro ev hev
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl <;> exact ok_pev A

theorem good_head (he : entry m a) (A : Adm e m a) : GoodB e m a (headTr e.base e.state) := by
  have df := dfacts he
  apply good_of_own
  intro ev hev
  simp only [headTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_gix he A
  · exact ok_desc he A (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_desc he A (k := 40) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A

theorem good_chk (he : entry m a) (A : Adm e m a) {L : List Event} (h : ∀ ev ∈ L, ChkEv e.base e.state ev) :
    GoodB e m a L := by
  apply good_of_own
  intro ev hev
  rcases h ev hev with ⟨o, rfl⟩ | rfl | rfl
  · exact ok_pev A
  · exact ok_size he A
  · exact ok_node he A (k := 64) (by omega)

end

end Ssz.ARM64.ssz_build_proof
