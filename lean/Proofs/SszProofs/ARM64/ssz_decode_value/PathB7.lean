import SszProofs.ARM64.ssz_decode_value.PathB6

/-!
Group (b), the zero scan of a `BitList` (label 34, 2132 to 2148) and the head of the part
(2096 to 2128).

- `zscan`: from the loop head 2132 with `i` bytes scanned (all 0), `Done` by a refusal.
- `bits_head`: `JDelim → JBits`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags flags_z flags_c)
open Ssz.Layout (u64At byteAt)
open Ssz.Reference (DState DecChild decStep decFinish decPart decBitList nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt step_part)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem all_zero_iff (P S : Nat) :
    (List.range S).all (fun k => (byteAt m (P + k)).toNat = 0) = true ↔ ∀ k, k < S → (byteAt m (P + k)).toNat = 0 := by
  simp [List.all_eq_true, List.mem_range]

/-- The zero scan, from the loop head 2132 with `i` bytes scanned. -/
theorem zscan (he : entry m a) (A : Adm e m a) (hB : 2 ^ 70 ≤ stB m a) {P S : Nat} (hP : pos m a ≤ P)
    (hPS : P + S ≤ endAddr m a)
    (hw : wv m a = .error (if (List.range S).all (fun k => (byteAt m (P + k)).toNat = 0) then
      Ssz.Status.NO_DELIMITER else Ssz.Status.TRAILING_ZEROS)) :
    ∀ n (u : State) (evs : List Event) (i : Nat), n = S - i → Core e m a u evs →
      evs.length + 4 * (S - i) ≤ 2 ^ 69 → u.pc = e.base + BitVec.ofNat 64 2132 →
      u.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (P + i) → u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (P + S) →
      i ≤ S → (∀ k, k < i → (byteAt m (P + k)).toNat = 0) → Done e m a stB := by
  have e63 : endAddr m a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  intro n
  induction n with
  | zero =>
    intro u evs i hn core hl pc x15 x12 hi hz
    have hiS : i = S := by omega
    subst hiS
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i2132
    have core1 := core.ext s1 c1 (good_pev1 A 2132) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 3436) c1 f1.pc (by decide) i2136 (by decide)
      (by rw [f1.pstate, hs_iff', x15, x12]; simp)
    have core2 := core1.ext s2 c2 (good_pev1 A 2136) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    refine done_err A core2 j2.pc (c := 13) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [hw, if_pos ((all_zero_iff P i).mpr hz)]; rfl
  | succ n ih =>
    intro u evs i hn core hl pc x15 x12 hi hz
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i2132
    have core1 := core.ext s1 c1 (good_pev1 A 2132) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i2136
      (by rw [f1.pstate, hs_iff', x15, x12, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; simp; omega)
    have core2 := core1.ext s2 c2 (good_pev1 A 2136) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have x15' : u2.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (P + i) := by rw [j2.regs, f1.regs]; exact x15
    obtain ⟨rd, vq, gq⟩ := byte_rd he A c2 (x := P + i) (by omega) (by omega) 2140
    obtain ⟨u3, s3, c3, m3, r3⟩ := step_ldrb_post (ret := ret e) c2 j2.pc (by decide) i2140 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by rw [x15']; exact rd)
    rw [x15'] at s3 r3
    have core3 := core2.ext s3 c3 gq (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [m3])
    have bv : (u3.readReg .W32 (.gpr 16#5)).toNat = (byteAt m (P + i)).toNat := by
      apply w32_val u3 16#5 (by have := (byteAt m (P + i)).toNat_lt; omega) r3.val1
      rw [vq]
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (m (BitVec.ofNat 64 (P + i))).isLt; omega)
    by_cases hb0 : (byteAt m (P + i)).toNat = 0
    · obtain ⟨u4, s4, c4, j4⟩ := step_cbzw_taken (ret := ret e) (d := 2132) c3 r3.pc (by decide) i2144 (by decide)
        (by apply BitVec.eq_of_toNat_eq; rw [bv, hb0]; rfl)
      have core4 := core3.ext s4 c4 (good_pev1 A 2144) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      refine ih u4 _ (i + 1) (by omega) core4
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j4.pc
        (by rw [j4.regs, r3.val2]; exact (ofNat_add (P + i) 1).trans (by rw [Nat.add_assoc]))
        (by rw [j4.regs, r3.other _ (by decide) (by decide), j2.regs, f1.regs]; exact x12) (by omega)
        (fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
          · exact hz k h
          · rw [h]; exact hb0)
    · obtain ⟨u4, s4, c4, j4⟩ := step_cbzw_next (ret := ret e) c3 r3.pc (by decide) i2144
        ((toNat_ne0 bv).mpr hb0)
      have core4 := core3.ext s4 c4 (good_pev1 A 2144) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      obtain ⟨u5, s5, c5, j5⟩ := step_b (ret := ret e) (d := 3444) c4 j4.pc (by decide) i2148 (by decide)
      have core5 := core4.ext s5 c5 (good_pev1 A 2148) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      refine done_err A core5 j5.pc (c := 14) (by simp [refusals]) ?_
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [hw, if_neg (fun h => hb0 ((all_zero_iff P S).mp h i (by omega)))]; rfl

/-- The `BitList` part from 2096 to the delimiter (2152) or a refusal. -/
theorem bits_head (he : entry m a) (A : Adm e m a) (bl : BaseLe) (hB : 2 ^ 70 ≤ stB m a)
    (jd : JDelim stB e m a) : JBits stB e m a := by
  intro u evs r b stp core hl pc hp hk pr cur
  obtain ⟨hsw, hsp, hs0, _⟩ := part_facts he bl hp
  have sclt := scope_lt he hs0
  have e63 : endAddr m a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have hw0 := bits_part hp hk
  have wvq := wv_eq m a
  -- 2096: cursor.pos
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret e) core.ctx pc (by decide) i2096 (by decide) (by decide)
    (by rw [core.x21]; exact cur_rd he A core.ctx)
  rw [core.x21] at s1 r1
  have v11 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos := by rw [r1.val]; exact cur_pos_val cur
  have core1 := core.ext s1 c1 (good_cur he A (c := 0) (by omega) 2096 false)
    (fun j hj => r1.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r1.mem])
  -- 2100: pos + scope
  obtain ⟨u2, s2, c2, r2⟩ := step_addr (ret := ret e) c1 r1.pc (by decide) i2100 (by decide) (by decide)
  have v12 : u2.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) := by
    rw [r2.val, v11, r1.other _ (by decide), pr.x25, ofNat_add]
  have core2 := core1.ext s2 c2 (good_pev1 A 2100)
    (fun j hj => r2.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
  -- 2104: ctx.end
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have hE : ∀ q, Ssz.Layout.Within (a.ctx + 24) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have okE := rdok he A (x := a.ctx + 24) (by omega) hE
  have vE := rd_val0 A (x := a.ctx + 24) (by omega) hE
  have gE := good_rd A (x := a.ctx + 24) (by omega) hE 2104
  rw [← ofNat_add] at okE vE gE
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret e) c2 r2.pc (by decide) i2104 rfl (by decide)
    (by rw [r2.other _ (by decide), r1.other _ (by decide)]; exact core.x19) okE
  have v13 : u3.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (endAddr m a) := by rw [r3.val, vE]; rfl
  have core3 := core2.ext s3 c3 gE
    (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r3.mem])
  -- 2108: TRUNCATED
  obtain ⟨u4, s4, c4, f4⟩ := step_cmp (ret := ret e) c3 r3.pc (by decide) i2108
  have core4 := core3.ext s4 c4 (good_pev1 A 2108) (fun j _ => f4.regs j) (fun p _ => by rw [f4.mem])
  have hi4 : ConditionHolds .HI u4.pstate = decide (endAddr m a < stp.pos + scope m a) := by
    rw [f4.pstate, hi_iff', r3.other 12#5 (by decide), v12, v13, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases htr : endAddr m a < stp.pos + scope m a
  · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret e) (d := 3396) c4 f4.pc (by decide) i2112 (by decide)
      (by rw [hi4]; simp [htr])
    have core5 := core4.ext s5 c5 (good_pev1 A 2112) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
    refine done_err A core5 j5.pc (c := 5) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [wvq, hw0]; unfold decBitList; rw [if_pos htr]; rfl
  obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next (ret := ret e) c4 f4.pc (by decide) i2112 (by rw [hi4]; simp [htr])
  have core5 := core4.ext s5 c5 (good_pev1 A 2112) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
  have k5 : ∀ j, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h11 h12 h13 => by rw [j5.regs, f4.regs, r3.other _ h13, r2.other _ h12, r1.other _ h11]
  have m5 : u5.mem = u.mem := by rw [j5.mem, f4.mem, r3.mem, r2.mem, r1.mem]
  -- 2116: EMPTY_ENCODING
  by_cases h0 : scope m a = 0
  · obtain ⟨u6, s6, c6, j6⟩ := step_cbz_taken (ret := ret e) (d := 3428) c5 j5.pc (by decide) i2116 (by decide)
      (by rw [k5 _ (by decide) (by decide) (by decide), pr.x25, h0])
    have core6 := core5.ext s6 c6 (good_pev1 A 2116) (fun j _ => j6.regs j) (fun p _ => by rw [j6.mem])
    refine done_err A core6 j6.pc (c := 12) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [wvq, hw0]; unfold decBitList; rw [if_neg htr, if_pos h0]; rfl
  obtain ⟨u6, s6, c6, j6⟩ := step_cbz_next (ret := ret e) c5 j5.pc (by decide) i2116
    (by rw [k5 _ (by decide) (by decide) (by decide), pr.x25]; exact (toNat_ne0 (BitVec.toNat_ofNat _ _)).mpr
          (by rw [Nat.mod_eq_of_lt (by omega)]; exact h0))
  have core6 := core5.ext s6 c6 (good_pev1 A 2116) (fun j _ => j6.regs j) (fun p _ => by rw [j6.mem])
  -- 2120: the last byte
  have x12 : u6.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) := by
    rw [j6.regs, j5.regs, f4.regs, r3.other _ (by decide)]; exact v12
  have eA : BitVec.ofNat 64 (stp.pos + scope m a) + 0xffffffffffffffff#64 =
      BitVec.ofNat 64 (stp.pos + scope m a - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
    omega
  obtain ⟨rdq, vq, gq⟩ := byte_rd he A c6 (x := stp.pos + scope m a - 1) (by omega) (by omega) 2120
  obtain ⟨u7, s7, c7, r7⟩ := step_ldurb (ret := ret e) c6 j6.pc (by decide) i2120 (by decide) (by decide)
    (by rw [x12, eA]; exact rdq)
  rw [x12, eA] at s7 r7
  have core7 := core6.ext s7 c7 gq (fun j hj => r7.other _ (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r7.mem])
  have v14 : u7.readReg64 (.gpr 14#5) =
      BitVec.ofNat 64 (byteAt m (stp.pos + scope m a - 1)).toNat := by
    rw [r7.val, vq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl
  have blt := (byteAt m (stp.pos + scope m a - 1)).toNat_lt
  have bv : (u7.readReg .W32 (.gpr 14#5)).toNat = (byteAt m (stp.pos + scope m a - 1)).toNat :=
    w32_val u7 14#5 (by omega) v14 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have k7 : ∀ j, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h11 h12 h13 h14 => by rw [r7.other _ h14, j6.regs, k5 _ h11 h12 h13]
  have x11 : u7.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos := by
    rw [r7.other _ (by decide), j6.regs, j5.regs, f4.regs, r3.other _ (by decide), r2.other _ (by decide)]; exact v11
  have x12' : u7.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) := by
    rw [r7.other _ (by decide)]; exact x12
  have m7 : u7.mem = u.mem := by rw [r7.mem, j6.mem, m5]
  -- 2124: the delimiter byte
  by_cases hl0 : (byteAt m (stp.pos + scope m a - 1)).toNat = 0
  · obtain ⟨u8, s8, c8, j8⟩ := step_cbnz_next (ret := ret e) c7 r7.pc (by decide) i2124
      (by apply BitVec.eq_of_toNat_eq; rw [bv, hl0]; rfl)
    have core8 := core7.ext s8 c8 (good_pev1 A 2124) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    obtain ⟨u9, s9, c9, r9⟩ := step_mov (ret := ret e) c8 j8.pc (by decide) i2128 (by decide) (by decide)
    have core9 := core8.ext s9 c9 (good_pev1 A 2128)
      (fun j hj => r9.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r9.mem])
    refine zscan he A hB (P := stp.pos) (S := scope m a) (Nat.le_of_eq hsp.symm) (by omega) ?_ (scope m a) u9 _ 0 (by omega) core9
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) r9.pc
      (by rw [r9.val, j8.regs, x11, Nat.add_zero]) (by rw [r9.other _ (by decide), j8.regs, x12']) (by omega)
      (fun k hk => absurd hk (by omega))
    rw [wvq, hw0]; unfold decBitList; rw [if_neg htr, if_neg h0]; dsimp only; rw [if_pos hl0]
    cases (List.range (scope m a)).all (fun k => (byteAt m (stp.pos + k)).toNat = 0) <;> rfl
  · obtain ⟨u8, s8, c8, j8⟩ := step_cbnz_taken (ret := ret e) (d := 2152) c7 r7.pc (by decide) i2124 (by decide)
      ((toNat_ne0 bv).mpr hl0)
    have core8 := core7.ext s8 c8 (good_pev1 A 2124) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    exact jd u8 _ r b stp core8 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j8.pc hp hk
      ⟨by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x22,
        by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x23,
        by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x24,
        by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x25⟩
      (cur.mem_eq (by rw [j8.mem, m7])) (by omega) h0 hl0
      (by rw [j8.regs]; exact x11) (by rw [j8.regs]; exact x12') (by rw [j8.regs]; exact v14)

end

end Ssz.ARM64.ssz_decode_value
