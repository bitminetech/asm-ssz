import SszProofs.ARM64.ssz_decode_value.LeafA4

/-!
Group (a), the checks of the fixed size leaf (1668 to 1720): a `Boolean` byte above 1 is
`NOT_A_BIT`; a `BitVector` whose length is not a multiple of 8 with a set bit above it in the
last byte is `PADDING_BITS`; else 1724 (`leaf_ok`).

- `lsr_val`, `w32_val`: the 32-bit shift of 1716 and the test of 1720 on natural numbers.
- `leaf_walk`: the walk of the leaf (`decLeaf` after the `SCOPE` and `TRUNCATED` checks).
- `leaf_rest`: `JLeaf2` for every bound of at least 2^70 events.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite)
open Ssz.Reference (DState DecChild decStep decFinish decLeaf nodeRec)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem lsr_val (b : BitVec 8) (L : Nat) (t : State) (h15 : t.readReg64 (.gpr 15#5) = b.zeroExtend 64)
    (h14 : t.readReg64 (.gpr 14#5) = BitVec.ofNat 64 L &&& 7#64) :
    ((((shift32 ((t.readReg .W32 (.gpr 15#5)).truncate 32) .LSR ((t.readReg .W32 (.gpr 14#5)).truncate 32).toNat).zeroExtend 64 :
      BitVec 64).truncate 32).zeroExtend 64 : BitVec 64).toNat = b.toNat >>> (L % 8) := by
  have hb := b.isLt
  have hk : ((t.readReg .W32 (.gpr 14#5)).truncate 32).toNat % 32 = L % 8 := by
    simp only [State.readReg, State.readReg32, h14, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    have h7 : ∀ x : Nat, (x &&& 7) = x % 8 := fun x => Nat.and_two_pow_sub_one_eq_mod x 3
    rw [Nat.mod_eq_of_lt (by decide : 7 < 2 ^ 64), h7]
    omega
  simp only [shift32, hk]
  simp only [State.readReg, State.readReg32, h15, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have h1 : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have h2 : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have h3 : b.toNat >>> (L % 8) ≤ b.toNat := Nat.shiftRight_le _ _
  have h64 : b.toNat >>> (L % 8) < 2 ^ 64 := by omega
  have h32 : b.toNat >>> (L % 8) < 2 ^ 32 := by omega
  simp only [h1, h2, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32]

theorem w32_val (t : State) (r : BitVec 5) {n : Nat} (hn : n < 2 ^ 32) {x : BitVec 64}
    (hx : t.readReg64 (.gpr r) = x) (hxn : x.toNat = n) : (t.readReg .W32 (.gpr r)).toNat = n := by
  simp only [State.readReg, State.readReg32, hx, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, hxn]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem toNat_ne0 {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x ≠ 0#64 ↔ n ≠ 0 := by
  constructor
  · intro hx hn; apply hx; apply BitVec.eq_of_toNat_eq; rw [h, hn]; rfl
  · intro hn hx; apply hn; rw [← h, hx]; rfl

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- The walk of the leaf after the `SCOPE` and `TRUNCATED` checks. -/
theorem leaf_walk (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector)
    (hsc : scope m a = (nd m a).sszSize) (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (
        if (nd m a).kind = Ssz.Layout.kindBoolean ∧ 1 < (Ssz.Layout.byteAt m (pos m a)).toNat then
          .error Ssz.Status.NOT_A_BIT
        else if (nd m a).kind = Ssz.Layout.kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
            (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0 then
          .error Ssz.Status.PADDING_BITS
        else .ok (leafSt m a)) := by
  rw [step_leaf hpl hz hk9 hk7]
  unfold decLeaf
  rw [if_neg (by rw [hsc]; exact fun h => h rfl), if_neg (show ¬(endAddr m a < (st0 m a).pos + (nodeRec (D m a) (nodeIndex m a)).sszSize) from Nat.not_lt.mpr hfit)]
  rfl

/-- The bit vector padding check, 1700 to 1720. -/
theorem leaf_bits (he : entry m a) (A : Adm e m a) {u : State}
    (ok : ∀ v evs', Core e m a v evs' → evs'.length ≤ 120 → v.pc = e.base + BitVec.ofNat 64 1724 →
      (∀ j, j ≠ 14#5 → j ≠ 15#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) →
      ¬((nd m a).kind = Ssz.Layout.kindBoolean ∧ 1 < (Ssz.Layout.byteAt m (pos m a)).toNat) →
      ¬((nd m a).kind = Ssz.Layout.kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
        (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0) →
      v.mem = u.mem → Done e m a stB)
    {w : State} {evs : List Event} (core : Core e m a w evs) (hl : evs.length ≤ 104)
    (pc : w.pc = e.base + BitVec.ofNat 64 1700) (hv : (nd m a).kind = Ssz.Layout.kindBitVector)
    (hb : (nd m a).kind ≠ Ssz.Layout.kindBoolean)
    (x12 : w.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + (nd m a).sszSize)) (mw : w.mem = u.mem)
    (rgs : ∀ j, w.readReg64 (.gpr j) = u.readReg64 (.gpr j)) (hz : (nd m a).sszSize ≠ 0)
    (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a) (hB : 2 ^ 70 ≤ stB m a)
    (hw : wv m a = decFinish (slotRef m a) (
        if (nd m a).kind = Ssz.Layout.kindBoolean ∧ 1 < (Ssz.Layout.byteAt m (pos m a)).toNat then
          .error Ssz.Status.NOT_A_BIT
        else if (nd m a).kind = Ssz.Layout.kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
            (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0 then
          .error Ssz.Status.PADDING_BITS
        else .ok (leafSt m a))) : Done e m a stB := by
  have e63 : endAddr m a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have nb : ¬((nd m a).kind = Ssz.Layout.kindBoolean ∧ 1 < (Ssz.Layout.byteAt m (pos m a)).toNat) :=
    fun h => hb h.1
  -- 1700: length
  obtain ⟨okL, valL, gL⟩ := node_word he A (c := 8) (by omega) 1700
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i1700 rfl (by decide) core.x20 okL
  have v1 : u1.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nd m a).length := by
    rw [r1.val, valL, nd, (node_of he).2.2]; rfl
  have core1 := core.ext s1 c1 gL (fun j hj => r1.other _ (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r1.mem])
  have Llt : (nd m a).length < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  -- 1704: ands #7
  obtain ⟨u2, s2, c2, pc2, m2, v2, o2, z2⟩ := step_ands (ret := ret e) c1 r1.pc (by decide) i1704 (by decide)
    (by decide)
  have core2 := core1.ext s2 c2 (good_pev1 A 1704) (fun j hj => o2 _ (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [m2])
  rw [v1] at v2 z2
  have hand : (BitVec.ofNat 64 (nd m a).length &&& 7#64).toNat = (nd m a).length % 8 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt Llt]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  by_cases h8 : (nd m a).length % 8 = 0
  · obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 1724) c2 pc2 (by decide) i1708 (by decide)
      (by
        have : (BitVec.ofNat 64 (nd m a).length &&& 7#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq; rw [hand, h8]; rfl
        simp only [ConditionHolds, z2, this]; rfl)
    have core3 := core2.ext s3 c3 (good_pev1 A 1708) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
    exact ok u3 _ core3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j3.pc
      (fun j h14 _ => by rw [j3.regs, o2 _ h14, r1.other _ h14, rgs]) nb (fun h => h.2.1 h8)
      (by rw [j3.mem, m2, r1.mem, mw])
  · obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next (ret := ret e) c2 pc2 (by decide) i1708
      (by
        have : (BitVec.ofNat 64 (nd m a).length &&& 7#64) ≠ 0#64 := (toNat_ne0 hand).mpr h8
        simp only [ConditionHolds, z2]; simpa using this)
    have core3 := core2.ext s3 c3 (good_pev1 A 1708) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
    -- 1712: the last byte
    have x12' : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + (nd m a).sszSize) := by
      rw [j3.regs, o2 _ (by decide), r1.other _ (by decide), x12]
    have eA : BitVec.ofNat 64 (pos m a + (nd m a).sszSize) + 0xffffffffffffffff#64 =
        BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
      omega
    have rq := enc_rdv (m := m) (a := a) (x := pos m a + (nd m a).sszSize - 1) (by omega) (by omega) (by omega)
    obtain ⟨vq, cq⟩ := enc_byte he A c3 rq
    obtain ⟨u4, s4, c4, r4⟩ := step_ldurb (ret := ret e) c3 j3.pc (by decide) i1712 (by decide) (by decide)
      (by rw [x12', eA]; exact (c3.keep _).1 cq)
    rw [x12', eA] at s4 r4
    have g4 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [bev e.base 1712 (T0 e).sp false (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1)) 1] := by
      apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact own_bev (by rw [sp_T0]; exact low0 A) fun i hi => ⟨fun c => absurd c (by decide), fun _ => by
        have : i = 0 := by omega
        subst this; left; simpa using rdv_readable rq⟩
    have core4 := core3.ext s4 c4 g4 (fun j hj => r4.other _ (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r4.mem])
    -- 1716: lsrv
    obtain ⟨u5, s5, c5, r5⟩ := step_lsrv32 (ret := ret e) c4 r4.pc (by decide) i1716 (by decide) (by decide)
    have core5 := core4.ext s5 c5 (good_pev1 A 1716)
      (fun j hj => r5.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
    have lv := lsr_val (m (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1))) (nd m a).length u4
      (by rw [r4.val, vq]) (by rw [r4.other _ (by decide), j3.regs, v2])
    have bq : (m (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1))).toNat =
        (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat := rfl
    rw [bq] at lv
    have blt : (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat < 256 :=
      (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat_lt
    have rlt : (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) < 2 ^ 32 := by
      have := Nat.shiftRight_le (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat ((nd m a).length % 8)
      omega
    have w15 := w32_val u5 15#5 rlt r5.val lv
    by_cases hbit : (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0
    · obtain ⟨u6, s6, c6, j6⟩ := step_cbnz_taken (ret := ret e) (d := 3412) c5 r5.pc (by decide) i1720 (by decide)
        ((toNat_ne0 w15).mpr hbit)
      have core6 := core5.ext s6 c6 (good_pev1 A 1720) (fun j _ => j6.regs j) (fun p _ => by rw [j6.mem])
      refine done_err A core6 j6.pc (c := 15) (by simp [refusals]) ?_
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [hw, if_neg nb, if_pos ⟨hv, h8, hbit⟩]; rfl
    · obtain ⟨u6, s6, c6, j6⟩ := step_cbnz_next (ret := ret e) c5 r5.pc (by decide) i1720
        (by apply BitVec.eq_of_toNat_eq; rw [w15]; simpa using hbit)
      have core6 := core5.ext s6 c6 (good_pev1 A 1720) (fun j _ => j6.regs j) (fun p _ => by rw [j6.mem])
      exact ok u6 _ core6 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j6.pc
        (fun j h14 h15 => by
          rw [j6.regs, r5.other _ h15, r4.other _ h15, j3.regs, o2 _ h14, r1.other _ h14, rgs])
        nb (fun h => hbit h.2.2) (by rw [j6.mem, r5.mem, r4.mem, j3.mem, m2, r1.mem, mw])

theorem leaf_rest (hB : ∀ m a, 2 ^ 70 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j288 : J288 stB e m a) :
    JLeaf2 stB e m a := by
  intro u evs core hl pc hpl hz hk9 hk7 hsc hfit pr r10 r11 r12 cur
  have hw := leaf_walk hpl hz hk9 hk7 hsc hfit
  have klt := kind_lt he
  have sslt := ssz_lt he
  have hB' := hB m a
  have e63 : endAddr m a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have wvq := wv_eq m a
  -- the leaf passes to 1724
  have ok : ∀ v evs', Core e m a v evs' → evs'.length ≤ 120 → v.pc = e.base + BitVec.ofNat 64 1724 →
      (∀ j, j ≠ 14#5 → j ≠ 15#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) →
      ¬((nd m a).kind = Ssz.Layout.kindBoolean ∧ 1 < (Ssz.Layout.byteAt m (pos m a)).toNat) →
      ¬((nd m a).kind = Ssz.Layout.kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
        (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0) →
      v.mem = u.mem → Done e m a stB := by
    intro v evs' cv hl' pcv rv n1 n2 mv
    refine leaf_ok hB he A j288 cv (by omega) pcv hpl hz hk9 hk7 hfit
      (by rw [rv _ (by decide) (by decide)]; exact pr.x22) (by rw [rv _ (by decide) (by decide)]; exact r10)
      (by rw [rv _ (by decide) (by decide)]; exact r11) (by rw [rv _ (by decide) (by decide)]; exact r12)
      (cur.mem_eq mv) ?_
    rw [hw, if_neg n1, if_neg n2]
  -- 1668
  obtain ⟨u1, s1, c1, f1⟩ := step_cmpi (ret := ret e) core.ctx pc (by decide) i1668
  have core1 := core.ext s1 c1 (good_pev1 A 1668) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  by_cases hb : (nd m a).kind = Ssz.Layout.kindBoolean
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i1672
      (by rw [f1.pstate, ne_iff', pr.x24, hb]; rfl)
    have core2 := core1.ext s2 c2 (good_pev1 A 1672) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have x11 : u2.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by rw [j2.regs, f1.regs]; exact r11
    have rq := enc_rdv (m := m) (a := a) (x := pos m a) (by omega) (Nat.le_refl _) (by omega)
    obtain ⟨vq, cq⟩ := enc_byte he A c2 rq
    obtain ⟨u3, s3, c3, r3⟩ := step_ldrb_off (ret := ret e) c2 j2.pc (by decide) i1676 (by decide) (by decide)
      (by rw [x11, BitVec.add_zero]; exact (c2.keep _).1 cq)
    rw [x11, BitVec.add_zero] at s3 r3
    have g3 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [bev e.base 1676 (T0 e).sp false (BitVec.ofNat 64 (pos m a)) 1] := by
      apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact own_bev (by rw [sp_T0]; exact low0 A) fun i hi => ⟨fun c => absurd c (by decide), fun _ => by
        have : i = 0 := by omega
        subst this; left; simpa using rdv_readable rq⟩
    have core3 := core2.ext s3 c3 g3 (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r3.mem])
    have v14 : (u3.readReg64 (.gpr 14#5)).toNat = (Ssz.Layout.byteAt m (pos m a)).toNat := by
      rw [r3.val, vq]
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (m (BitVec.ofNat 64 (pos m a))).isLt; omega)
    have blt : (Ssz.Layout.byteAt m (pos m a)).toNat < 256 := (Ssz.Layout.byteAt m (pos m a)).toNat_lt
    obtain ⟨u4, s4, c4, f4⟩ := step_cmpi32 (ret := ret e) c3 r3.pc (by decide) i1680
    have core4 := core3.ext s4 c4 (good_pev1 A 1680) (fun j _ => f4.regs j) (fun p _ => by rw [f4.mem])
    have hi : ConditionHolds .HI u4.pstate = decide (1 < (Ssz.Layout.byteAt m (pos m a)).toNat) := by
      rw [f4.pstate, hi32_iff _ _ (by omega), v14]; rfl
    by_cases hnb : 1 < (Ssz.Layout.byteAt m (pos m a)).toNat
    · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret e) (d := 3404) c4 f4.pc (by decide) i1684
        (by decide) (by rw [hi]; simp [hnb])
      have core5 := core4.ext s5 c5 (good_pev1 A 1684) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      refine done_err A core5 j5.pc (c := 16) (by simp [refusals]) ?_
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [wvq, hw, if_pos ⟨hb, hnb⟩]; rfl
    · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next (ret := ret e) c4 f4.pc (by decide) i1684
        (by rw [hi]; simp [hnb])
      have core5 := core4.ext s5 c5 (good_pev1 A 1684) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      obtain ⟨u6, s6, c6, j6⟩ := step_b (ret := ret e) (d := 1724) c5 j5.pc (by decide) i1688 (by decide)
      have core6 := core5.ext s6 c6 (good_pev1 A 1688) (fun j _ => j6.regs j) (fun p _ => by rw [j6.mem])
      refine ok u6 _ core6
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j6.pc
        (fun j h14 _ => by rw [j6.regs, j5.regs, f4.regs, r3.other _ h14, j2.regs, f1.regs])
        (fun h => hnb h.2) (fun h => by rw [hb] at h; exact absurd h.1 (by decide))
        (by rw [j6.mem, j5.mem, f4.mem, r3.mem, j2.mem, f1.mem])
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 1692) c1 f1.pc (by decide) i1672 (by decide)
      (by rw [f1.pstate, ne_iff', pr.x24]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h; exact hb ((ofNat_eq_iff klt (by decide)).mp h))
    have core2 := core1.ext s2 c2 (good_pev1 A 1672) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    obtain ⟨u3, s3, c3, f3⟩ := step_cmpi (ret := ret e) c2 j2.pc (by decide) i1692
    have core3 := core2.ext s3 c3 (good_pev1 A 1692) (fun j _ => f3.regs j) (fun p _ => by rw [f3.mem])
    have x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [j2.regs, f1.regs]; exact pr.x24
    by_cases hv : (nd m a).kind = Ssz.Layout.kindBitVector
    · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := ret e) c3 f3.pc (by decide) i1696
        (by rw [f3.pstate, ne_iff', x24, hv]; rfl)
      have core4 := core3.ext s4 c4 (good_pev1 A 1696) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      exact leaf_bits he A ok core4
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j4.pc hv hb
        (by rw [j4.regs, f3.regs, j2.regs, f1.regs]; exact r12)
        (by rw [j4.mem, f3.mem, j2.mem, f1.mem])
        (fun j => by rw [j4.regs, f3.regs, j2.regs, f1.regs]) hz hfit hB' (by rw [wvq, hw])
    · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := ret e) (d := 1724) c3 f3.pc (by decide) i1696 (by decide)
        (by rw [f3.pstate, ne_iff', x24]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            intro h; exact hv ((ofNat_eq_iff klt (by decide)).mp h))
      have core4 := core3.ext s4 c4 (good_pev1 A 1696) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      refine ok u4 _ core4
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j4.pc
        (fun j _ _ => by rw [j4.regs, f3.regs, j2.regs, f1.regs])
        (fun h => hb h.1) (fun h => hv h.1)
        (by rw [j4.mem, f3.mem, j2.mem, f1.mem])

end

end Ssz.ARM64.ssz_decode_value
