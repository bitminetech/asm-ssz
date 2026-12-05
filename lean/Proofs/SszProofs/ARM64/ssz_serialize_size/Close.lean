import SszProofs.ARM64.ssz_serialize_size.Call1

/-!
`ssz_serialize_size` and `ssz_serialize`: the guarantees of their own events (`OwnOk` of
each access): loads of readable bytes, stores into `scratch`, the frame, the slot and the
cursor on the stack; `good_enter`, `good_leave`, `good_head`, `good_set`.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes} {base : BitVec 64} {o : Nat}

abbrev OK (e : Env) (R W : Address → Prop) : Event → Prop := OwnOk e R W 1872

abbrev GoodH (e : Env) (R W : Address → Prop) (L : List Event) : Prop :=
  Good e R W ["ssz_encode_value"] 1872 L

theorem ok_pev (A : Adm o0 t v sc x3 R W e m) : OK e R W (pev base o (S0 e.state)) := ownOk_pev (S0_dist A)

theorem ok_rd (A : Adm o0 t v sc x3 R W e m) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) (h : ∀ p, Ssz.Layout.Within N 8 p → R p) :
    OK e R W (aev base o (S0 e.state) false (BitVec.ofNat 64 N)) :=
  ownOk_aev (S0_dist A) fun p hp =>
    Or.inr (Or.inr ⟨fun h => absurd h (by decide), fun _ => Or.inl (h p ((within_nat_iff hN p).mp hp))⟩)

theorem ok_wr (A : Adm o0 t v sc x3 R W e m) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) (h : ∀ p, Ssz.Layout.Within N 8 p → W p) :
    OK e R W (aev base o (S0 e.state) true (BitVec.ofNat 64 N)) :=
  ownOk_aev (S0_dist A) fun p hp =>
    Or.inr (Or.inr ⟨fun _ => h p ((within_nat_iff hN p).mp hp), fun h => absurd h (by decide)⟩)

theorem ok_frame (A : Adm o0 t v sc x3 R W e m) {c : Nat} (hc : c + 8 ≤ 144) {w : Bool} :
    OK e R W (aev base o (S0 e.state) w (S0 e.state + BitVec.ofNat 64 c)) :=
  ownOk_aev (S0_dist A) fun p hp => Or.inl (frame_within A hc hp)

/-- The ENTER events. -/
theorem good_enter (A : Adm o0 t v sc x3 R W e m) :
    Good e (R) (W) ["ssz_encode_value"] 1872 (enterTrace e.base o0 e.state.sp 144) := by
  have d := S0_dist A
  have fp : e.state.sp + (0 - BitVec.ofNat 64 144) = S0 e.state := (S0_eq' _).symm
  have pr : ∀ c, c + 16 ≤ 96 → ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨
      Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p → stack e p ∨ image e p ∨
      ((true = true → W p) ∧ (true = false → R p ∨ W p)) := by
    intro c hc p hp
    left
    rcases hp with hp | hp
    · exact frame_within A (by omega : c + 8 ≤ 144) hp
    · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [e1] at hp
      exact frame_within A (by omega : c + 8 + 8 ≤ 144) hp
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
theorem good_leave (A : Adm o0 t v sc x3 R W e m) :
    Good e (R) (W) ["ssz_encode_value"] 1872 (leaveTrace e.base (o0 + lvO o0) (S0 e.state) 144) := by
  have d := S0_dist A
  have pr : ∀ c, c + 16 ≤ 96 → ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨
      Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p → stack e p ∨ image e p ∨
      ((false = true → W p) ∧ (false = false → R p ∨ W p)) := by
    intro c hc p hp
    left
    rcases hp with hp | hp
    · exact frame_within A (by omega : c + 8 ≤ 144) hp
    · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [e1] at hp
      exact frame_within A (by omega : c + 8 + 8 ≤ 144) hp
  have pr0 := pr 0 (by omega)
  rw [BitVec.add_zero] at pr0
  have hl : (e.state.sp - (S0 e.state + BitVec.ofNat 64 144)).toNat ≤ 1872 := by
    rw [S0_eq]; have : e.state.sp - BitVec.ofNat 64 144 + BitVec.ofNat 64 144 = e.state.sp := by bv_omega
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

/-- A descriptor word is readable after ENTER and outside `Wall`. -/
theorem rdDesc (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {N : Nat} (h1 : t ≤ N)
    (h2 : N + 8 ≤ t + (descriptorAt m t).size) :
    RdOk (s0 e.state) (Wall e W) (BitVec.ofNat 64 N) := by
  have hf := (dfacts L).2.1
  have hd : ∀ p, Ssz.Layout.Within N 8 p → Ssz.Layout.Within t (descriptorAt m t).size p := by
    intro p hp; unfold Ssz.Layout.Within at *; omega
  refine rdok0 A (by omega) (fun p hp => L.rD p (hd p hp)) (fun p hp => ?_)
  have hr : R p := L.rD p (hd p hp)
  exact notWr A (le_refl _) (L.dW p (hd p hp)) (notStack A (Or.inl hr))

theorem rdT (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k + 8 ≤ (descriptorAt m t).size) :
    RdOk (s0 e.state) (Wall e W) (rT e.state + BitVec.ofNat 64 k) := by
  rw [rT_add A]; exact rdDesc L A (by omega) (by omega)

theorem rdN (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k + 8 ≤ 72) :
    RdOk (s0 e.state) (Wall e W) (nodeA e.state + BitVec.ofNat 64 k) := by
  have hn := node_in L
  rw [nodeA_val L A, ofNat_add64]; exact rdDesc L A (by omega) (by omega)

/-- A byte of the first 256 scratch bytes is writable. -/
theorem scr_byte (L : L2In m t v sc R W) (big : ¬scratchSize m sc < (rootNode m t).scratch) {N : Nat}
    (h1 : sc ≤ N) (h2 : N < sc + 256) : W (BitVec.ofNat 64 N) := by
  have hf := (scr_fit L).1
  have b := big_size L big
  apply L.wS; unfold scratchBytes Ssz.Layout.Within
  rw [toNat_ofNat_lt (by omega)]; omega

/-- Writable after ENTER: a scratch byte. -/
theorem cw_scr0 (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {k : Nat} (hk : k < 256) : (m0 e.state).canWrite (rS e.state + BitVec.ofNat 64 k) 1 = true := by
  unfold m0; rw [m0_eq, enter_canWrite, reg2 A, ofNat_add64]
  exact (A.writePerm _ (scr_byte L big (by omega) (by omega))).2

/-- Readable after ENTER: a byte of the scratch size field. -/
theorem cr_scr0 (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k < 8) :
    (m0 e.state).canRead (rS e.state + BitVec.ofNat 64 k) 1 = true := by
  have hf := scr_fit L
  unfold m0; rw [m0_eq, reg2 A, ofNat_add64]
  refine enter_canRead _ _ _ _ 1 (A.readPerm _ (L.rS _ ?_))
  unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega

/-- Writable after ENTER: a slot byte. -/
theorem cw_slot0 (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k < 48) :
    (m0 e.state).canWrite (S0 e.state + 96#64 + BitVec.ofNat 64 k) 1 = true := by
  have e1 : S0 e.state + 96#64 + BitVec.ofNat 64 k =
      e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 (96 + k) := by
    rw [S0_eq', BitVec.ofNat_add, ← BitVec.add_assoc]
  unfold m0; rw [m0_eq, enter_canWrite, e1]
  exact (A.stackPerm _ (frame_byte A (by omega))).2

/-- `scratch[0, 144)` lies in `Wall`. -/
theorem scr_wall (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {c n : Nat} (hc : c + n ≤ 256) : ∀ p, Within (BitVec.ofNat 64 (sc + c)) n p → Wall e W p := by
  have hf := (scr_fit L).1
  have b := big_size L big
  intro p hp
  rw [within_nat_iff (by omega)] at hp
  left; apply L.wS; unfold scratchBytes Ssz.Layout.Within at *; omega

theorem ok_desc (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k + 8 ≤ (descriptorAt m t).size)
    {base : BitVec 64} {o : Nat} :
    OK e R W (aev base o (S0 e.state) false (rT e.state + BitVec.ofNat 64 k)) := by
  rw [rT_add A]; exact ok_rd A (desc_fit L hk) (desc_rd L hk)

theorem ok_node (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k + 8 ≤ 72) {base : BitVec 64} {o : Nat} :
    OK e R W (aev base o (S0 e.state) false (nodeA e.state + BitVec.ofNat 64 k)) := by
  have hn := node_in L
  have hf := (dfacts L).2.1
  rw [nodeA_val L A, ofNat_add64]
  exact ok_rd A (by omega) (fun p hp => L.rD p (by unfold descriptorBytes Ssz.Layout.Within at *; omega))

theorem ok_size (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {base : BitVec 64} {o : Nat} :
    OK e R W (aev base o (S0 e.state) false (rS e.state + BitVec.ofNat 64 0)) := by
  have hf := scr_fit L
  rw [BitVec.add_zero, reg2 A]
  exact ok_rd A (by omega) (fun p hp => L.rS p hp)

theorem ok_scrW (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {k : Nat} (hk : k + 8 ≤ 256) {base : BitVec 64} {o : Nat} :
    OK e R W (aev base o (S0 e.state) true (BitVec.ofNat 64 (sc + k))) := by
  have hf := (scr_fit L).1
  have b := big_size L big
  exact ok_wr A (by omega) (fun p hp => L.wS p (by unfold scratchBytes Ssz.Layout.Within at *; omega))

theorem ok_cA (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {k : Nat} (hk : 96 + k + 8 ≤ 256) {base : BitVec 64} {o : Nat} :
    OK e R W (aev base o (S0 e.state) true (cA e.state + BitVec.ofNat 64 k)) := by
  rw [cA_add, reg2 A, ofNat_add64]; exact ok_scrW L A big hk

theorem ok_hA (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {k : Nat} (hk : 8 + k + 8 ≤ 256) {base : BitVec 64} {o : Nat} :
    OK e R W (aev base o (S0 e.state) true (hA e.state + BitVec.ofNat 64 k)) := by
  rw [hA_add, reg2 A, ofNat_add64]; exact ok_scrW L A big hk

theorem good_pev1 (A : Adm o0 t v sc x3 R W e m) (o : Nat) : GoodH e R W [pev e.base o (S0 e.state)] := by
  apply good_of_own
  intro ev hev
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
  subst hev
  exact ok_pev A

theorem good_pev2 (A : Adm o0 t v sc x3 R W e m) (o o' : Nat) :
    GoodH e R W [pev e.base o (S0 e.state), pev e.base o' (S0 e.state)] := by
  apply good_of_own
  intro ev hev
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl <;> exact ok_pev A

theorem good_head (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) : GoodH e R W (headTr o0 e.base e.state) := by
  have df := dfacts L
  apply good_of_own
  intro ev hev
  simp only [headTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_desc L A (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_desc L A (k := 40) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_size L A
  · exact ok_node L A (k := 64) (by omega)
  · exact ok_pev A

theorem good_set (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch) :
    GoodH e R W (setTr o0 e.base e.state) := by
  have df := dfacts L
  apply good_of_own
  intro ev hev
  simp only [setTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_desc L A (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_cA L A big (k := 0) (by omega)
  · exact ok_desc L A (k := 24) (by omega)
  · exact ok_pev A
  · exact ok_cA L A big (k := 8) (by omega)
  · exact ok_cA L A big (k := 16) (by omega)
  · exact ok_cA L A big (k := 24) (by omega)
  · exact ok_pev A
  · exact ok_cA L A big (k := 32) (by omega)
  · exact ok_pev A
  · exact ok_hA L A big (k := 0) (by omega)
  · exact ok_pev A
  · exact ok_hA L A big (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_hA L A big (k := 16) (by omega)
  · exact ok_pev A
  · exact ok_cA L A big (k := 40) (by omega)
  · exact ok_frame A (c := 96) (by omega)
  · exact ok_frame A (c := 104) (by omega)
  · exact ok_node L A (k := 24) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_frame A (c := 112) (by omega)
  · exact ok_frame A (c := 128) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A

end

end Ssz.ARM64.ssz_serialize_size
