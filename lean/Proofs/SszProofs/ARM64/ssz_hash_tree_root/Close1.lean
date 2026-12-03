import SszProofs.ARM64.ssz_hash_tree_root.Run

/-!
`ssz_hash_tree_root`: facts for the close of the run. The frame lies outside the
writable sets `W0` and `Wall`; a byte that is neither writable nor a stack byte is
outside them; the readable descriptor words and the scratch words the setup and the
middle part touch; the `OwnOk` of each kind of own access.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A range above the frame base, as natural numbers. -/
theorem within_S0 (A : Adm e m a) {c n : Nat} (h : c + n ≤ 128) (p : BitVec 64) :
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
    ∀ p, Within (e.state.sp + (0 - BitVec.ofNat 64 128)) 96 p → ¬Wr e.state Wc B p := by
  intro p hp
  have h0 : Within (S0 e.state + BitVec.ofNat 64 0) 96 p := by rw [BitVec.add_zero, S0_eq']; exact hp
  have hs : stack e p := frame_within A (by omega) h0
  have hn := (within_S0 A (by omega) p).mp h0
  rintro (h | h | h)
  · exact hWc p h hs
  · omega
  · have := (within_S0 A (c := 96) (n := 32) (by omega) p).mp h
    omega

theorem frame_perm (A : Adm e m a) :
    ∀ k, k < 96 → e.state.mem.canRead (e.state.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 k) 1 = true :=
  fun _ hk => (A.stackPerm _ (frame_byte A (by omega))).1

theorem al0 (A : Adm e m a) : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned (room A).1

/-- A byte neither writable nor on the stack is outside `Wr`. -/
theorem notWr (A : Adm e m a) {Wc : BitVec 64 → Prop} {B : Nat} (hB : B ≤ 4960) {p : BitVec 64}
    (hw : ¬Wc p) (hs : ¬stack e p) : ¬Wr e.state Wc B p := by
  have r := room A
  have S := S0_toNat r.1
  rintro (h | h | h)
  · exact hw h
  · exact hs ((stack_iff A p).mpr ⟨by omega, by omega⟩)
  · exact hs (frame_within A (c := 96) (k := 32) (by omega) h)

/-- Descriptor bytes are not writable. -/
theorem desc_nw (he : entry m a) {p : BitVec 64} (hp : Ssz.Layout.Within a.type (descriptorAt m a.type).size p) :
    ¬writable m a p := by
  obtain ⟨_, _, _, _, ⟨hR, _⟩, ⟨hS, _⟩, _⟩ := id he
  unfold Ssz.Layout.Apart at hR hS
  rintro (h | h)
  · unfold Ssz.Layout.Within at h hp; omega
  · unfold scratchBytes Ssz.Layout.Within at h; unfold Ssz.Layout.Within at hp; omega

/-- A descriptor word is readable after ENTER and outside `Wall`. -/
theorem rdDesc (he : entry m a) (A : Adm e m a) {N : Nat} (h1 : a.type ≤ N)
    (h2 : N + 8 ≤ a.type + (descriptorAt m a.type).size) :
    RdOk (s0 e.state) (Wall e m a) (BitVec.ofNat 64 N) := by
  have hf := (dfacts he).2.1
  have hd : ∀ p, Ssz.Layout.Within N 8 p → Ssz.Layout.Within a.type (descriptorAt m a.type).size p := by
    intro p hp; unfold Ssz.Layout.Within at *; omega
  refine rdok0 A (by omega) (fun p hp => Or.inl (hd p hp)) (fun p hp => ?_)
  have hr : readable m a p := Or.inl (hd p hp)
  exact notWr A (le_refl _) (desc_nw he (hd p hp)) (notStack A (Or.inl hr))

theorem rdT (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ (descriptorAt m a.type).size) :
    RdOk (s0 e.state) (Wall e m a) (rT e.state + BitVec.ofNat 64 k) := by
  rw [rT_add A]; exact rdDesc he A (by omega) (by omega)

theorem rdN (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 72) :
    RdOk (s0 e.state) (Wall e m a) (nodeA e.state + BitVec.ofNat 64 k) := by
  have hn := node_in he
  rw [nodeA_val he A, ofNat_add64]; exact rdDesc he A (by omega) (by omega)

/-- A byte of the first 328 scratch bytes is writable. -/
theorem scr_byte (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {N : Nat}
    (h1 : a.scratch ≤ N) (h2 : N < a.scratch + 328) : writable m a (BitVec.ofNat 64 N) := by
  have hf := (scr_fit he).1
  have b := big328 he big
  right; unfold scratchBytes Ssz.Layout.Within
  rw [toNat_ofNat_lt (by omega)]; omega

/-- Writable after ENTER: a scratch byte. -/
theorem cw_scr0 (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : k < 328) : (m0 e.state).canWrite (rS e.state + BitVec.ofNat 64 k) 1 = true := by
  unfold m0; rw [m0_eq, enter_canWrite, reg2 A, ofNat_add64]
  exact (A.writePerm _ (scr_byte he big (by omega) (by omega))).2

/-- Readable after ENTER: a byte of the scratch size field. -/
theorem cr_scr0 (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k < 8) :
    (m0 e.state).canRead (rS e.state + BitVec.ofNat 64 k) 1 = true := by
  have hf := scr_fit he
  unfold m0; rw [m0_eq, reg2 A, ofNat_add64]
  refine enter_canRead _ _ _ _ 1 (A.readPerm _ (Or.inr (Or.inr ?_)))
  unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega

/-- Writable after ENTER: a slot byte. -/
theorem cw_slot0 (A : Adm e m a) {k : Nat} (hk : k < 32) :
    (m0 e.state).canWrite (S0 e.state + 96#64 + BitVec.ofNat 64 k) 1 = true := by
  have e1 : S0 e.state + 96#64 + BitVec.ofNat 64 k =
      e.state.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 (96 + k) := by
    rw [S0_eq', BitVec.ofNat_add, ← BitVec.add_assoc]
  unfold m0; rw [m0_eq, enter_canWrite, e1]
  exact (A.stackPerm _ (frame_byte A (by omega))).2

/-- `scratch[0, 144)` lies in `Wall`. -/
theorem scr_wall (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {c n : Nat} (hc : c + n ≤ 328) : ∀ p, Within (BitVec.ofNat 64 (a.scratch + c)) n p → Wall e m a p := by
  have hf := (scr_fit he).1
  have b := big328 he big
  intro p hp
  rw [within_nat_iff (by omega)] at hp
  left; right; unfold scratchBytes Ssz.Layout.Within at *; omega

/-! ## `OwnOk` of the own accesses -/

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
  rw [BitVec.add_zero, reg2 A]
  exact ok_rd A (by omega) (fun p hp => Or.inr (Or.inr hp))

theorem ok_scrW (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : k + 8 ≤ 328) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) true (BitVec.ofNat 64 (a.scratch + k))) := by
  have hf := (scr_fit he).1
  have b := big328 he big
  exact ok_wr A (by omega) (scr_w he big hk)

theorem ok_cA (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : 96 + k + 8 ≤ 328) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) true (cA e.state + BitVec.ofNat 64 k)) := by
  rw [cA_add, reg2 A, ofNat_add64]; exact ok_scrW he A big hk

theorem ok_hA (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : 8 + k + 8 ≤ 328) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) true (hA e.state + BitVec.ofNat 64 k)) := by
  rw [hA_add, reg2 A, ofNat_add64]; exact ok_scrW he A big hk

theorem ok_wA (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) true (wA e.state + BitVec.ofNat 64 0)) := by
  rw [BitVec.add_zero, wA, reg2 A, show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl,
    ofNat_add64]
  exact ok_scrW he A big (by omega)

end

end Ssz.ARM64.ssz_hash_tree_root
