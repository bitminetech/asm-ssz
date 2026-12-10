import SszProofs.ARM64.ssz_decode_value.PathB7
import SszProofs.ARM64.ssz_decode_value.KeepBitDelim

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

theorem bits_head_keeping (he : entry m a) (A : Adm e m a) (bl : BaseLe) (hB : 2 ^ 70 ≤ stB m a)
    (jd : JDelimK stB e m a) : JBitsK stB e m a := by
  intro u evs r b stp core hl pc hp hk pr cur kept
  obtain ⟨hsw, hsp, hs0, _⟩ := part_facts he bl hp
  have sclt := scope_lt he hs0
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have hw0 := bits_part hp hk
  have wvq := wv_eq m a
  -- 7048: cursor.pos
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret e) core.ctx pc (by decide) i7048 (by decide) (by decide)
    (by rw [core.x21]; exact cur_rd he A core.ctx)
  rw [core.x21] at s1 r1
  have v11 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos := by rw [r1.val]; exact cur_pos_val cur
  have core1 := core.ext s1 c1 (good_cur he A (c := 0) (by omega) 7048 false)
    (fun j hj => r1.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r1.mem])
  -- 7052: ctx.end
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have hE : ∀ q, Ssz.Layout.Within (a.ctx + 24) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have okE := rdok he A (x := a.ctx + 24) (by omega) hE
  have vE := rd_val0 A (x := a.ctx + 24) (by omega) hE
  have gE := good_rd A (x := a.ctx + 24) (by omega) hE 7052
  rw [← ofNat_add] at okE vE gE
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 r1.pc (by decide) i7052 rfl (by decide)
    (by rw [r1.other _ (by decide)]; exact core.x19) okE
  have v13 : u2.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (endAddr m a) := by rw [r2.val, vE]; rfl
  have core2 := core1.ext s2 c2 gE
    (fun j hj => r2.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
  -- 7056: bytes left, ctx.end - pos
  obtain ⟨u3, s3, c3, r3⟩ := step_subr (ret := ret e) c2 r2.pc (by decide) i7056 rfl (by decide)
  have v12' : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (endAddr m a - stp.pos) := by
    rw [r3.val, v13, r2.other 11#5 (by decide), v11, ofNat_sub64 (by omega) (by omega)]
  have core3 := core2.ext s3 c3 (good_pev1 A 7056)
    (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r3.mem])
  -- 7060, 7064: TRUNCATED
  obtain ⟨u4, s4, c4, f4⟩ := step_cmp (ret := ret e) c3 r3.pc (by decide) i7060
  have core4 := core3.ext s4 c4 (good_pev1 A 7060) (fun j _ => f4.regs j) (fun p _ => by rw [f4.mem])
  have x25_3 : u3.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) := by
    rw [r3.other 25#5 (by decide), r2.other 25#5 (by decide), r1.other 25#5 (by decide)]; exact pr.x25
  have lo4 : ConditionHolds .CC u4.pstate = decide (endAddr m a - stp.pos < scope m a) := by
    rw [f4.pstate, cc_iff', v12', x25_3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show endAddr m a - stp.pos < 2 ^ 64 by omega), Nat.mod_eq_of_lt sclt]
  have hsp' : stp.pos = pos m a := hsp
  by_cases htr : endAddr m a - stp.pos < scope m a
  · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret e) (d := 8352) c4 f4.pc (by decide) i7064 (by decide)
      (by rw [lo4]; simp [htr])
    have core5 := core4.ext s5 c5 (good_pev1 A 7064) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
    refine done_err_keeping A core5 j5.pc (c := 5) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [wvq, hw0]; unfold decBitList
    rw [if_pos ((Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ (by omega)).mpr htr)]; rfl
  have htr' : ¬ endAddr m a < stp.pos + scope m a :=
    (Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ (by omega)).not.mpr htr
  obtain ⟨ub, sb, cb, jb⟩ := step_bcond_next (ret := ret e) c4 f4.pc (by decide) i7064 (by rw [lo4]; simp [htr])
  have coreb := core4.ext sb cb (good_pev1 A 7064) (fun j _ => jb.regs j) (fun p _ => by rw [jb.mem])
  -- 7068: pos + scope
  obtain ⟨u5, s5, c5, r5⟩ := step_addr (ret := ret e) cb jb.pc (by decide) i7068 (by decide) (by decide)
  have x11_b : ub.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos := by
    rw [jb.regs, f4.regs, r3.other 11#5 (by decide), r2.other 11#5 (by decide)]; exact v11
  have x25_b : ub.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) := by
    rw [jb.regs, f4.regs]; exact x25_3
  have v12 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) := by
    rw [r5.val, x11_b, x25_b, ofNat_add]
  have core5 := coreb.ext s5 c5 (good_pev1 A 7068)
    (fun j hj => r5.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
  have k5 : ∀ j, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h11 h12 h13 => by
      rw [r5.other j h12, jb.regs, f4.regs, r3.other j h12, r2.other j h13, r1.other j h11]
  have m5 : u5.mem = u.mem := by rw [r5.mem, jb.mem, f4.mem, r3.mem, r2.mem, r1.mem]
  -- 7072: EMPTY_ENCODING
  by_cases h0 : scope m a = 0
  · obtain ⟨u6, s6, c6, j6⟩ := step_cbz_taken (ret := ret e) (d := 8384) c5 r5.pc (by decide) i7072 (by decide)
      (by rw [k5 _ (by decide) (by decide) (by decide), pr.x25, h0])
    have core6 := core5.ext s6 c6 (good_pev1 A 7072) (fun j _ => j6.regs j) (fun p _ => by rw [j6.mem])
    refine done_err_keeping A core6 j6.pc (c := 12) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [wvq, hw0]; unfold decBitList; rw [if_neg htr', if_pos h0]; rfl
  obtain ⟨u6, s6, c6, j6⟩ := step_cbz_next (ret := ret e) c5 r5.pc (by decide) i7072
    (by rw [k5 _ (by decide) (by decide) (by decide), pr.x25]; exact (toNat_ne0 (BitVec.toNat_ofNat _ _)).mpr
          (by rw [Nat.mod_eq_of_lt (by omega)]; exact h0))
  have core6 := core5.ext s6 c6 (good_pev1 A 7072) (fun j _ => j6.regs j) (fun p _ => by rw [j6.mem])
  -- 7076: the last byte
  have x12 : u6.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) := by
    rw [j6.regs]; exact v12
  have eA : BitVec.ofNat 64 (stp.pos + scope m a) + 0xffffffffffffffff#64 =
      BitVec.ofNat 64 (stp.pos + scope m a - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
    omega
  obtain ⟨rdq, vq, gq⟩ := byte_rd he A c6 (x := stp.pos + scope m a - 1) (by omega) (by omega) 7076
  obtain ⟨u7, s7, c7, r7⟩ := step_ldurb (ret := ret e) c6 j6.pc (by decide) i7076 (by decide) (by decide)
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
    rw [r7.other _ (by decide), j6.regs, r5.other 11#5 (by decide)]; exact x11_b
  have x12' : u7.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) := by
    rw [r7.other _ (by decide)]; exact x12
  have m7 : u7.mem = u.mem := by rw [r7.mem, j6.mem, m5]
  -- 7080: the delimiter byte
  by_cases hl0 : (byteAt m (stp.pos + scope m a - 1)).toNat = 0
  · obtain ⟨u8, s8, c8, j8⟩ := step_cbnz_next (ret := ret e) c7 r7.pc (by decide) i7080
      (by apply BitVec.eq_of_toNat_eq; rw [bv, hl0]; rfl)
    have core8 := core7.ext s8 c8 (good_pev1 A 7080) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    obtain ⟨u9, s9, c9, r9⟩ := step_mov (ret := ret e) c8 j8.pc (by decide) i7084 (by decide) (by decide)
    have core9 := core8.ext s9 c9 (good_pev1 A 7084)
      (fun j hj => r9.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r9.mem])
    have hw : wv m a = .error (if (List.range (scope m a)).all (fun k => (byteAt m (stp.pos + k)).toNat = 0)
        then Ssz.Status.NO_DELIMITER else Ssz.Status.TRAILING_ZEROS) := by
      rw [wvq, hw0]; unfold decBitList; rw [if_neg htr', if_neg h0]; dsimp only; rw [if_pos hl0]
      cases (List.range (scope m a)).all (fun k => (byteAt m (stp.pos + k)).toNat = 0) <;> rfl
    apply keep_of_error hw
    refine zscan he A hB (P := stp.pos) (S := scope m a) (Nat.le_of_eq hsp.symm) (by omega) hw (scope m a) u9 _ 0 (by omega) core9
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) r9.pc
      (by rw [r9.val, j8.regs, x11, Nat.add_zero]) (by rw [r9.other _ (by decide), j8.regs, x12']) (by omega)
      (fun k hk => absurd hk (by omega))
  · obtain ⟨u8, s8, c8, j8⟩ := step_cbnz_taken (ret := ret e) (d := 7108) c7 r7.pc (by decide) i7080 (by decide)
      ((toNat_ne0 bv).mpr hl0)
    have core8 := core7.ext s8 c8 (good_pev1 A 7080) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    exact jd u8 _ r b stp core8 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j8.pc hp hk
      ⟨by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x22,
        by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x23,
        by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x24,
        by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x25⟩
      (cur.mem_eq (by rw [j8.mem, m7])) (kept.mem_eq (by rw [j8.mem, m7])) (by omega) h0 hl0
      (by rw [j8.regs]; exact x11) (by rw [j8.regs]; exact x12') (by rw [j8.regs]; exact v14)

end
end Ssz.ARM64.ssz_decode_value
